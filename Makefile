PYTHON ?= python3
LEAN ?= lean
JOBS ?= 1
-include .local/settings.mk
export LEAN YM_DIR

.PHONY: inventory snapshot build check refresh replay core-tests test
inventory snapshot:
	$(PYTHON) -I tools/build.py $@
build check replay:
	$(PYTHON) -I tools/build.py $@ --jobs $(JOBS)
refresh:
	$(PYTHON) -I tools/build.py check --refresh --jobs $(JOBS)
core-tests:
	$(PYTHON) -I tools/build.py build --core-tests --jobs $(JOBS)
test:
	$(PYTHON) -I -B -m unittest discover -s Tests/Finite -p 'check_loop_step*.py'
	$(PYTHON) -I -B Tests/Finite/geometry.py
	$(PYTHON) -I -B Tests/Finite/check_gaussian_tail.py

.PHONY: audit kernel
audit kernel:
	$(PYTHON) -I tools/library.py $@

.PHONY: docs
docs:
	$(PYTHON) -I tools/doclinks.py

.PHONY: matching-example
# Compatibility with the original standalone verification command.
matching-example: check

.PHONY: parity-coefficient
parity-coefficient:
	@mkdir -p .build
	$(CXX) -std=c++17 -O3 -Wall -Wextra -Werror Tests/Finite/check_parity_coefficient.cpp -o .build/parity-coefficient
	.build/parity-coefficient
