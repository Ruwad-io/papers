#!/bin/bash
# Rebuild the archived CAPD verifiers of the paper (unchanged sources) against CAPD 6.1.
set -euo pipefail
cd "$(dirname "$0")"
CP=${CAPD_PREFIX:?set CAPD_PREFIX to the CAPD 6.1 install prefix}
FL="-arch x86_64 -std=c++17 -O2 -frounding-math -D__USE_FILIB__ -DFILIB_EXTENDED -DFILIB_HAVE_SSE -I$CP/include"
g++ $FL ../black-hole/capd/wald_seg.cpp -o wald_seg -L$CP/lib -lcapd -lfilib
g++ $FL ../mixmaster/code/couvre.cpp -o couvre -L$CP/lib -lcapd -lfilib
