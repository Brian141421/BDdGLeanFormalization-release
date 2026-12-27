CXX ?= g++
CXXFLAGS ?= -std=c++17 -Wall -Wextra -O3 -fopenmp
LDLIBS ?= -lgmpxx -lgmp
OMP_NUM_THREADS ?= 4
export OMP_NUM_THREADS

.PHONY: all unpack check check-prebuilt check-all
all: bddg-verify

bddg-verify: verify.cpp exact.cpp
	$(CXX) $(CXXFLAGS) $^ $(LDLIBS) -o $@

unpack:
	sha256sum -c SHA256SUMS
	mkdir -p data
	unzip -qn BDdG_completion.zip -d data
	cd data && sha256sum --quiet -c SHA256SUMS

check: bddg-verify unpack
	cd data && ../bddg-verify

check-prebuilt: unpack
	cd data && ../bddg-verify-linux-x86_64

check-all: check
	cd data && sh verify-required.sh
