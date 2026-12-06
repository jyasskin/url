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
BIKESHED2LEAN ?= bikeshed2lean
UTS46_MANIFEST ?= $(abspath lean/manifests/uts46.lean-manifest.json)
WEBIDL_MANIFEST ?= $(abspath lean/manifests/webidl.lean-manifest.json)
URL_GENERATED ?= lean/URL/Generated.lean
URL_MANIFEST ?= lean/url.lean-manifest.json
URL_CHALLENGE ?= lean/URL/Challenge.lean
URL_COMPARATOR ?= lean/comparator.json
COMPARATOR_FLAGS ?=

.PHONY: generate check-generated lean-build comparator examples wpt uts46 verify-proof check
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

lean-build: check-generated
	$(LAKE) --dir lean build

comparator: lean-build
	cd lean && $(LAKE) comparator $(COMPARATOR_FLAGS)
	cd lean && $(LAKE) comparator --config uts46-comparator.json $(COMPARATOR_FLAGS)

examples: lean-build
	$(LAKE) --dir lean env lean -DwarningAsError=true lean/URL/Proofs/Examples.lean

wpt: lean-build
	./lean/scripts/run_wpt.py

uts46: lean-build
	./lean/scripts/run_uts46_tests.py

verify-proof: local comparator examples wpt uts46

check: verify-proof
