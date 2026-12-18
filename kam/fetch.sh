#!/bin/sh
# Run from repository root. Only unmodified LeanPool sources; no other
# projects in the pool or upstream build plugins are needed here.
set -eu
rev=44167a341e1a72c107bf50790045832b41a12247
mkdir -p .lake
archive=$(mktemp .lake/pool.XXXXXXXX)
trap 'rm -f "$archive"' EXIT
curl -fLsS "https://codeload.github.com/LeanPool/lean-pool/tar.gz/$rev" -o "$archive"
echo "fd434a6adb9ad86caa2fddcbb652510d83dfee70ca7aab024f0dee7ac5447e23  $archive" |
  shasum -a 256 -c -
tar -xzf "$archive" -C .lake "lean-pool-$rev/LeanPool/FixedSunPlanetaryKAM"
