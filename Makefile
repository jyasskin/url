SHELL=/bin/bash -o pipefail
LAKE ?= $(or $(shell command -v lake 2>/dev/null),$(HOME)/.elan/bin/lake)
.PHONY: remote local deploy check verify-proof gen-includes

gen-includes:
	python3 tools/check_regions.py --write

verify-proof:
	python3 tools/check_regions.py
	$(LAKE) --dir lean build
	$(LAKE) --dir lean env lean lean/VerifyAxioms.lean
	$(LAKE) --dir lean env lean lean/URL/Proofs/Examples.lean
	bikeshed --no-update --print plain spec url.bs /tmp/url-normative-lean-check.html --md-Text-Macro="COMMIT-SHA LOCAL-COPY"
	rm -f /tmp/url-normative-lean-check.html

check: verify-proof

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
