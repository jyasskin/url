SHELL=/bin/bash -o pipefail
LAKE ?= $(shell command -v lake 2>/dev/null || echo $(HOME)/.elan/bin/lake)
.PHONY: local remote deploy verify-proof check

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

verify-proof:
	$(LAKE) --dir lean build
	lean/.lake/build/bin/gen_prose --check url.bs
	$(LAKE) --dir lean env lean lean/VerifyAxioms.lean
	$(LAKE) --dir lean env lean lean/URL/Proofs/Examples.lean
	bikeshed -f --no-update --print plain spec url.bs /tmp/url-proof-check.html --md-Text-Macro="COMMIT-SHA LOCAL-COPY" && rm -f /tmp/url-proof-check.html

check: verify-proof
