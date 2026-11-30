SHELL=/bin/bash -o pipefail
.PHONY: local remote deploy verify-proof gen-prose check

LAKE ?= lake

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
	$(LAKE) --dir lean env lean lean/VerifyAxioms.lean
	$(LAKE) --dir lean env lean lean/URL/Proofs/Examples.lean
	lean/.lake/build/bin/gen_prose --check url.bs

gen-prose:
	$(LAKE) --dir lean build gen_prose
	lean/.lake/build/bin/gen_prose --write url.bs

check: verify-proof local
