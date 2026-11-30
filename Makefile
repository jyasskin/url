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


LAKE ?= $(shell command -v lake 2>/dev/null || echo $(HOME)/.elan/bin/lake)
BIKESHED ?= bikeshed

.PHONY: verify-proof check
verify-proof:
	python3 tools/prose_to_lean.py --input url.bs --output proofs/URL/Spec/Generated.lean
	$(LAKE) --dir proofs build
	$(LAKE) --dir proofs env lean proofs/VerifyAxioms.lean > /tmp/url-verify-axioms.out && cat /tmp/url-verify-axioms.out && ! grep -qE 'sorryAx|Lean\.ofReduceBool' /tmp/url-verify-axioms.out && rm -f /tmp/url-verify-axioms.out
	$(LAKE) --dir proofs env lean proofs/URL/Proofs/Examples.lean
	! grep -rnE '\b(sorry|admit|native_decide)\b' proofs/URL/ proofs/Main.lean proofs/VerifyAxioms.lean
	$(BIKESHED) -f --no-update --print plain spec url.bs /tmp/url-verify-proof.html --md-Text-Macro="COMMIT-SHA LOCAL-COPY" && rm -f /tmp/url-verify-proof.html

check: verify-proof
