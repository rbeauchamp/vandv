.PHONY: build build-tests lint audit smoke install uninstall bench-nfr test-ffi test-core-smoke test-admit test-agent test-git test-forge test-store test-locks test-driver test-cli test-e2e test-migrate test-supervisor test-install check-sqlite-pin check-specification check-comments check-shell-boundaries check-skill-drift check-release-contract check-spec check-hygiene check

build:
	lake build --wfail

build-tests:
	lake build --wfail vandv-audit vandv-core-smoke vandv-posix-test vandv-admit-test vandv-agent-test vandv-git-test vandv-forge-test vandv-store-test vandv-locks-test vandv-driver-test vandv-cli-test vandv-e2e-test vandv-migrate-test

lint:
	env -u REGULA_FULL lake lint

audit:
	lake build --wfail VandVCore VandVShell VandVCLI vandv vandv-audit
	lake env ./.lake/build/bin/vandv-audit --self-test
	lake env ./.lake/build/bin/vandv-audit

smoke:
	@set -eu; \
	bin="./.lake/build/bin/vandv"; \
	test ! -L "$$bin" && test -f "$$bin" && test -x "$$bin"; \
	"$$bin" --version; \
	"$$bin" --help >/dev/null; \
	caps_json="$$("$$bin" capabilities --json)"; \
	printf '%s\n' "$$caps_json"; \
	[ -n "$$caps_json" ] && printf '%s\n' "$$caps_json" | jq empty; \
	size_bytes="$$(wc -c < "$$bin" | tr -d '[:space:]')"; \
	max_bytes=10485760; \
	headroom_bytes=$$((max_bytes - size_bytes)); \
	headroom_pct="$$(awk -v h="$$headroom_bytes" -v m="$$max_bytes" 'BEGIN { printf "%.2f", (h * 100.0) / m }')"; \
	echo "vandv binary size: $${size_bytes} bytes (limit: $${max_bytes} bytes, headroom: $${headroom_bytes} bytes / $${headroom_pct}%)"; \
	if [ "$$size_bytes" -gt "$$max_bytes" ]; then \
		echo "vandv binary exceeds 10 MiB limit: $${size_bytes} > $${max_bytes}" >&2; \
		exit 1; \
	fi

test-ffi:
	./tests/ffi/run-posix-tests.sh

test-core-smoke:
	lake build --wfail vandv-core-smoke
	./.lake/build/bin/vandv-core-smoke

test-admit:
	./tests/admit/run-admit-tests.sh

test-agent:
	./tests/agent/run-agent-tests.sh

test-git:
	./tests/git/run-git-tests.sh

test-forge:
	./tests/forge/run-forge-tests.sh

test-store:
	./tests/store/run-store-tests.sh

test-locks:
	./tests/locks/run-locks-tests.sh

test-driver:
	./tests/driver/run-driver-tests.sh

test-cli:
	./tests/cli/run-cli-tests.sh

test-e2e:
	./tests/e2e/run-e2e-tests.sh

test-migrate:
	./tests/migrate/run-migrate-tests.sh

test-supervisor:
	./tests/supervisor/run-supervisor-tests.sh

install:
	@./scripts/install.sh preflight --prefix "$${PREFIX:-}" --destdir "$${DESTDIR:-}"
	lake build --wfail vandv
	@./scripts/install.sh install --src ./.lake/build/bin/vandv --prefix "$${PREFIX:-}" --destdir "$${DESTDIR:-}"

uninstall:
	@./scripts/install.sh uninstall --prefix "$${PREFIX:-}" --destdir "$${DESTDIR:-}"

test-install:
	./scripts/test-install.sh

bench-nfr:
	lake build --wfail vandv vandv-audit
	./scripts/bench-nfr.sh --require-audit

check-sqlite-pin:
	./scripts/check-hygiene.sh --check-sqlite-pin

check-specification:
	@set -eu; \
	( cd specification && lake build --wfail VandVSpecification spec-check && env -u REGULA_FULL lake lint && lake exe spec-check --self-test && lake exe spec-check )

check-shell-boundaries:
	./scripts/check-shell-boundaries.sh --self-test
	./scripts/check-shell-boundaries.sh

check-skill-drift:
	./scripts/check-skill-drift.sh --self-test
	./scripts/check-skill-drift.sh

check-release-contract:
	./scripts/check-release-contract.sh --self-test
	./scripts/check-release-contract.sh --binary ./.lake/build/bin/vandv

check-comments:
	@set -eu; \
	test -f no-comments.pin && test ! -L no-comments.pin; \
	nc_ver=""; \
	nc_darwin_sha=""; \
	nc_linux_sha=""; \
	while IFS= read -r line || [ -n "$$line" ]; do \
		case "$$line" in \
			VERSION=*) \
				[ -z "$$nc_ver" ] || { echo "duplicate VERSION in no-comments.pin" >&2; exit 1; }; \
				nc_ver="$${line#VERSION=}" ;; \
			DARWIN_ARM64_SHA256=*) \
				[ -z "$$nc_darwin_sha" ] || { echo "duplicate DARWIN_ARM64_SHA256 in no-comments.pin" >&2; exit 1; }; \
				nc_darwin_sha="$${line#DARWIN_ARM64_SHA256=}" ;; \
			LINUX_X86_64_SHA256=*) \
				[ -z "$$nc_linux_sha" ] || { echo "duplicate LINUX_X86_64_SHA256 in no-comments.pin" >&2; exit 1; }; \
				nc_linux_sha="$${line#LINUX_X86_64_SHA256=}" ;; \
			*) \
				echo "unexpected line in no-comments.pin: $$line" >&2; \
				exit 1 ;; \
		esac; \
	done < no-comments.pin; \
	printf '%s\n' "$$nc_ver" | grep -Eq '^v(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)$$'; \
	printf '%s\n' "$$nc_darwin_sha" | grep -Eq '^[0-9a-f]{64}$$'; \
	printf '%s\n' "$$nc_linux_sha" | grep -Eq '^[0-9a-f]{64}$$'; \
	os="$$(uname -s)"; \
	arch="$$(uname -m)"; \
	if [ "$$os" = "Linux" ] && [ "$$arch" = "x86_64" ]; then \
		nc_asset="no-comments-linux-x86_64"; \
		nc_sha="$$nc_linux_sha"; \
	elif [ "$$os" = "Darwin" ] && [ "$$arch" = "arm64" ]; then \
		nc_asset="no-comments-darwin-arm64"; \
		nc_sha="$$nc_darwin_sha"; \
	else \
		echo "unsupported platform for no-comments: $${os}/$${arch}" >&2; \
		exit 1; \
	fi; \
	verify_sha256() { \
		[ -f "$$2" ] && [ ! -L "$$2" ] || return 1; \
		if [ "$$os" = "Linux" ]; then \
			printf '%s  %s\n' "$$1" "$$2" | sha256sum --check --strict >/dev/null 2>&1; \
		else \
			printf '%s  %s\n' "$$1" "$$2" | shasum -a 256 -c - >/dev/null 2>&1; \
		fi; \
	}; \
	nc_bin=".lake/bin/no-comments"; \
	if [ -L .lake ] || { [ -e .lake ] && [ ! -d .lake ]; }; then \
		echo "refusing non-directory .lake" >&2; \
		exit 1; \
	fi; \
	if [ -L .lake/bin ] || { [ -e .lake/bin ] && [ ! -d .lake/bin ]; }; then \
		echo "refusing non-directory .lake/bin" >&2; \
		exit 1; \
	fi; \
	if [ -L "$$nc_bin" ] || { [ -e "$$nc_bin" ] && [ ! -f "$$nc_bin" ]; }; then \
		echo "refusing non-regular $$nc_bin" >&2; \
		exit 1; \
	fi; \
	if ! verify_sha256 "$$nc_sha" "$$nc_bin"; then \
		tmp_dir="$${TMPDIR:-/tmp}"; \
		tmp_dir="$${tmp_dir%/}"; \
		nc_tmp="$$(mktemp "$${tmp_dir}/no-comments.XXXXXX")"; \
		nc_stage=""; \
		trap 'rm -f -- "$$nc_tmp" $${nc_stage:+"$$nc_stage"}' EXIT HUP INT TERM; \
		curl --disable -sSfL --proto '=https' --tlsv1.2 --connect-timeout 15 --max-time 120 --retry 2 --retry-delay 2 \
			-o "$$nc_tmp" \
			"https://github.com/rbeauchamp/lean-no-comments/releases/download/$${nc_ver}/$${nc_asset}"; \
		verify_sha256 "$$nc_sha" "$$nc_tmp" || { echo "SHA-256 verification failed for $${nc_asset} ($${nc_ver})" >&2; exit 1; }; \
		mkdir -p .lake/bin; \
		nc_stage=".lake/bin/.no-comments.tmp.$$$$"; \
		cp "$$nc_tmp" "$$nc_stage"; \
		chmod 0755 "$$nc_stage"; \
		mv -f "$$nc_stage" "$$nc_bin"; \
		rm -f -- "$$nc_tmp"; \
		trap - EXIT HUP INT TERM; \
	elif [ ! -x "$$nc_bin" ]; then \
		chmod 0755 "$$nc_bin"; \
	fi; \
	if git rev-parse --verify --quiet 'refs/remotes/origin/main^{commit}' >/dev/null 2>&1; then \
		nc_base_ref="$$(git rev-parse --verify 'refs/remotes/origin/main^{commit}')"; \
	elif git rev-parse --verify --quiet 'refs/heads/main^{commit}' >/dev/null 2>&1; then \
		nc_base_ref="$$(git rev-parse --verify 'refs/heads/main^{commit}')"; \
	else \
		nc_base_ref="$$(git rev-parse --verify 'HEAD^{commit}')"; \
	fi; \
	if git cat-file -e "$${nc_base_ref}:comment-ratchet.json" 2>/dev/null; then \
		"$$nc_bin" check --base-ref "$$nc_base_ref"; \
	else \
		"$$nc_bin" check --base-ref "$$nc_base_ref" --bootstrap; \
	fi; \
	inv_out="$$("$$nc_bin" inventory)"; \
	printf '%s\n' "$$inv_out"; \
	printf '%s\n' "$$inv_out" | grep -Eq '^0/[1-9][0-9]* files with comments, 0 comment\(s\), 0 line\(s\)$$'

check-spec:
	@set -eu; \
	if [ -f spec/check.sh ]; then \
		bash spec/check.sh; \
	fi

check-hygiene:
	./scripts/check-hygiene.sh --self-test
	./scripts/ci-hostile-tmpdir --self-test
	./scripts/bench-nfr.sh --self-test
	./scripts/check-hygiene.sh

check: build lint build-tests audit smoke test-supervisor test-install
	@set -eu; \
	tmp_dir="$${TMPDIR:-/tmp}"; \
	tmp_dir="$${tmp_dir%/}"; \
	static_log="$$(mktemp "$${tmp_dir}/vandv-check-static.XXXXXX")"; \
	static_pid=""; \
	cleanup_check() { \
		cleanup_pid="$$static_pid"; \
		static_pid=""; \
		if [ -n "$$cleanup_pid" ]; then \
			kill "$$cleanup_pid" 2>/dev/null || true; \
			wait "$$cleanup_pid" 2>/dev/null || true; \
		fi; \
		rm -f -- "$$static_log"; \
	}; \
	trap cleanup_check EXIT; \
	trap 'exit 129' HUP; \
	trap 'exit 130' INT; \
	trap 'exit 143' TERM; \
	$(MAKE) --no-print-directory check-sqlite-pin check-shell-boundaries check-skill-drift check-release-contract check-spec check-hygiene >"$$static_log" 2>&1 & \
	static_pid=$$!; \
	tests_rc=0; \
	$(MAKE) --no-print-directory test-ffi test-core-smoke test-admit test-agent test-git test-forge test-store test-locks test-driver test-cli test-e2e test-migrate || tests_rc=$$?; \
	static_rc=0; \
	wait "$$static_pid" || static_rc=$$?; \
	static_pid=""; \
	cat "$$static_log"; \
	rm -f -- "$$static_log"; \
	trap - EXIT HUP INT TERM; \
	if [ "$$tests_rc" -ne 0 ]; then exit "$$tests_rc"; fi; \
	if [ "$$static_rc" -ne 0 ]; then exit "$$static_rc"; fi
	@$(MAKE) --no-print-directory check-specification check-comments
