SHELL=/bin/bash -o pipefail
.PHONY: local remote deploy

remote: url.bs
	@ (HTTP_STATUS=$$(curl https://www.w3.org/publications/spec-generator/ \
	                       --output url.html \
	                       --write-out "%{http_code}" \
	                       --header "Accept: text/plain, text/html" \
	                       -F die-on=warning \
	                       -F md-Text-Macro="COMMIT-SHA LOCAL COPY" \
	                       -F file=@url.bs \
	                       -F type=bikeshed-spec \
	                       -F output=html) && \
	[[ "$$HTTP_STATUS" -eq "200" ]]) || ( \
		echo ""; cat url.html; echo ""; \
		rm -f url.html; \
		exit 22 \
	);

local: url.bs
	bikeshed spec url.bs url.html --md-Text-Macro="COMMIT-SHA LOCAL-COPY"

deploy: url.bs
	curl --remote-name --fail https://resources.whatwg.org/build/deploy.sh
	bash ./deploy.sh

LAKE ?= lake
BIKESHED ?= bikeshed
BIKESHED2LEAN ?= bikeshed2lean
PYTHON ?= python3
UTS46_MANIFEST ?= $(abspath lean/manifests/uts46.lean-manifest.json)
WEBIDL_MANIFEST ?= $(abspath lean/manifests/webidl.lean-manifest.json)
URL_GENERATED ?= lean/URL/Generated.lean
URL_MANIFEST ?= lean/url.lean-manifest.json
URL_CHALLENGE ?= lean/URL/Challenge.lean
URL_COMPARATOR ?= lean/comparator.json
COMPARATOR_FLAGS ?=
WPT_SCRIPT ?= $(abspath ../../scripts/run_wpt_diff.py)

.PHONY: generate check-generated html wpt verify-proof check
generate:
	$(LAKE) --dir lean env $(BIKESHED2LEAN) \
		--input url.bs \
		--output $(URL_GENERATED) \
		--manifest-out $(URL_MANIFEST) \
		--challenge-out $(URL_CHALLENGE) \
		--comparator-out $(URL_COMPARATOR) \
		--import-manifest $(UTS46_MANIFEST) \
		--import-manifest $(WEBIDL_MANIFEST) \
		--text-macro "COMMIT-SHA LOCAL-COPY"

check-generated:
	$(LAKE) --dir lean env $(BIKESHED2LEAN) \
		--input url.bs \
		--output $(URL_GENERATED) \
		--manifest-out $(URL_MANIFEST) \
		--challenge-out $(URL_CHALLENGE) \
		--comparator-out $(URL_COMPARATOR) \
		--import-manifest $(UTS46_MANIFEST) \
		--import-manifest $(WEBIDL_MANIFEST) \
		--text-macro "COMMIT-SHA LOCAL-COPY" \
		--check

html:
	$(BIKESHED) --no-update --die-on warning --print plain spec \
		url.bs /tmp/url-verify-proof.html \
		--md-Text-Macro="COMMIT-SHA LOCAL-COPY"
	$(PYTHON) -c 'import json; from html.parser import HTMLParser; m=json.load(open("$(URL_MANIFEST)")); PUB={"data-lean-name","data-lean-module","data-lean-kind","data-lean-params","data-lean-context-params","data-lean-ret","data-lean-effect","data-lean-type","data-lean-value-type","data-lean-refined-type","data-lean-member-of","data-lean-field","data-lean-ctor","data-lean-elem-fn","data-lean-list-helper"}; P=type("P",(HTMLParser,),{"__init__":lambda s:(HTMLParser.__init__(s),setattr(s,"dfns",{}),setattr(s,"anon_divs",{}),setattr(s,"bad_attrs",[]),setattr(s,"bad_tags",[]))[0],"handle_starttag":lambda s,t,a:(lambda d:(s.dfns.__setitem__(d["id"],d) if t=="dfn" and "id" in d else None,[s.bad_attrs.append((t,d.get("id"),k)) for k in d if k in ("lean","bs-lean") or k.startswith(("lean-","bs-lean-"))],(lambda la:(None if not la else ([s.bad_attrs.append((t,d.get("id"),k)) for k in la if k not in PUB],s.anon_divs.__setitem__(la.get("data-lean-name",""),la) if t=="div" and "data-algorithm" in d else (None if t=="dfn" else s.bad_tags.append((t,d.get("id"),la))))))({ak:("" if av is None else av) for ak,av in d.items() if ak=="data-lean" or ak.startswith("data-lean-")}))) (dict(a))}); p=P(); p.feed(open("/tmp/url-verify-proof.html").read()); assert len(p.dfns)==233, f"expected 233 dfn ids, got {len(p.dfns)}"; assert not p.bad_attrs, f"internal/non-public lean attrs leaked: {p.bad_attrs[:5]}"; assert not p.bad_tags, f"non-dfn/non-anon-algo data-lean tags leaked: {p.bad_tags[:5]}"; lean_dfns={k:{ak:("" if av is None else av) for ak,av in v.items() if ak=="data-lean" or ak.startswith("data-lean-")} for k,v in p.dfns.items() if any(ak=="data-lean" or ak.startswith("data-lean-") for ak in v)}; assert len(lean_dfns)>0, "no data-lean attrs emitted"; mismatches=[(sid,m["symbols"][sid]["data_lean_attrs"],lean_dfns[sid]) for sid in lean_dfns if sid not in m["symbols"] or lean_dfns[sid]!=m["symbols"][sid].get("data_lean_attrs")]; missing=[sid for sid,sym in m["symbols"].items() if sym.get("data_lean_attrs") and sid in p.dfns and sid not in lean_dfns]; by_name={sym["lean_name"]:sym.get("data_lean_attrs",{}) for sym in m["symbols"].values() if sym.get("data_lean_attrs")}; anon_mis=[(nm,by_name.get(nm),attrs) for nm,attrs in p.anon_divs.items() if by_name.get(nm)!=attrs]; assert not mismatches, f"data-lean mismatches: {mismatches[:5]}"; assert not missing, f"manifest dfns missing data-lean: {missing[:5]}"; assert not anon_mis, f"anon div data-lean mismatches: {anon_mis[:5]}"; print(f"HTML OK: {len(p.dfns)}/233 dfn ids, {len(lean_dfns)} data-lean dfns + {len(p.anon_divs)} anon algo divs verified against manifest (0 mismatches, 0 leaks)")'
	rm -f /tmp/url-verify-proof.html

wpt:
	$(LAKE) --dir lean build url_cli
	$(PYTHON) $(WPT_SCRIPT) --cli lean/.lake/build/bin/url_cli --name bikeshed2lean-url

verify-proof: check-generated
	$(LAKE) --dir lean build 2>&1 | tee /tmp/url-lake-build.log && ! grep -E '^warning: (UTS46/|UTS46\.lean|UTS46Tests\.lean|URL/|URL\.lean|Main\.lean)' /tmp/url-lake-build.log && rm -f /tmp/url-lake-build.log
	cd lean && $(LAKE) comparator $(COMPARATOR_FLAGS)
	cd lean && $(LAKE) comparator --config uts46-comparator.json $(COMPARATOR_FLAGS)
	$(LAKE) --dir lean env lean lean/URL/Proofs/Examples.lean 2>&1 | tee /tmp/url-examples.log && ! grep -E 'URL/Proofs/Examples\.lean:[0-9]+:[0-9]+: warning:' /tmp/url-examples.log && rm -f /tmp/url-examples.log
	! grep -rnE '\b(sorry|admit|native_decide|partial)\b' lean/UTS46/Tables.lean lean/UTS46/Spec.lean lean/UTS46/Proofs/ lean/UTS46/Solution.lean lean/UTS46.lean lean/UTS46Tests.lean lean/URL/Prelude.lean lean/URL/Generated.lean lean/URL/Spec.lean lean/URL/Proofs/ lean/URL/Solution.lean lean/URL.lean lean/Main.lean
	$(MAKE) html
	$(MAKE) wpt

check: verify-proof
