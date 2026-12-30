#!/usr/bin/env bash
# Builds the three CAPD programs in the folder BIN (default: ./bin).
#
#   CAPD_PREFIX=/path/to/capd ./build.sh
#
# CAPD_PREFIX is the installation prefix of CAPD 6.1.0 (https://github.com/CAPDGroup/CAPD), with include/capd/capdlib.h,
# lib/libcapd.a and lib/libfilib.a. It was built as a static library with the default options (no multiprecision). The interval
# arithmetic is filib, which needs an x86_64 processor. On Apple silicon CAPD and these programs are built with -arch x86_64 and
# run under Rosetta 2. The flags below are those of CAPD's own pkg-config file (capd.pc). -frounding-math is necessary.
set -euo pipefail
CAPD_PREFIX=${CAPD_PREFIX:?set CAPD_PREFIX to the CAPD 6.1 install prefix}
[ -f "$CAPD_PREFIX/include/capd/capdlib.h" ] || { echo "no CAPD in CAPD_PREFIX" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
BIN=${BIN:-$here/bin}
CXX=${CXX:-g++}
arch=()
[ "$(uname -s)-$(uname -m)" = Darwin-arm64 ] && arch=(-arch x86_64)
mkdir -p "$BIN"
pids=()
for f in cells det sep; do
  # -isystem: no warnings from the headers of CAPD
  "$CXX" ${arch[@]+"${arch[@]}"} -std=c++17 -O2 -Wall -frounding-math -D__USE_FILIB__ -DFILIB_EXTENDED -DFILIB_HAVE_SSE \
    -isystem "$CAPD_PREFIX/include" "$here/$f.cpp" -o "$BIN/$f" -L"$CAPD_PREFIX/lib" -lcapd -lfilib &
  pids+=($!)
done
for p in "${pids[@]}"; do wait "$p"; done
