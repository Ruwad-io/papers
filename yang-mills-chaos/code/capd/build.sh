#!/bin/bash
# Build the CAPD checker. CAPD 6.1 static library (x86_64 build, run under Rosetta on Apple silicon).
set -euo pipefail
cd "$(dirname "$0")"
CAPD_PREFIX=${CAPD_PREFIX:?set CAPD_PREFIX to the CAPD 6.1 install prefix}
g++ -arch x86_64 -std=c++17 -O2 -frounding-math -D__USE_FILIB__ -DFILIB_EXTENDED -DFILIB_HAVE_SSE \
  -I"$CAPD_PREFIX/include" ym_cover.cpp -o ym_cover -L"$CAPD_PREFIX/lib" -lcapd -lfilib
