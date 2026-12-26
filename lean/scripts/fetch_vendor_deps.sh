#!/usr/bin/env bash
# Fetches the one file of another project that the library needs and this repository does not contain:
#     bash lean/scripts/fetch_vendor_deps.sh                  downloads it, needs curl and a network
#     bash lean/scripts/fetch_vendor_deps.sh --from-cache     takes it from the directory $LEAN_VENDOR_CACHE
# If LEAN_VENDOR_CACHE is set, the network is not used in either case. The commit is fixed, and the file is put in
# place only if its SHA-256 is the recorded one. The licence is in vendor/LICENSE-ProbabilityApproximation.
set -euo pipefail
commit=a2fc5bda874d9b69186c0ba165bf79f3b9897662
sha256=041bb01a40afd45379a8dc1abf23f5a92e4d2ed0067d3e74a0cc93a934d0cfc4
file=ProbabilityApproximation/Stein/IndicatorSolution.lean
url=https://raw.githubusercontent.com/Polarnova/ProbabilityApproximation/$commit/$file

from_cache=0
case "${1:-}" in
  "") ;;
  --from-cache) from_cache=1 ;;
  *) echo "usage: fetch_vendor_deps.sh [--from-cache]" >&2; exit 2 ;;
esac
cache=${LEAN_VENDOR_CACHE:-}
if [ $from_cache -eq 1 ] && [ -z "$cache" ]; then
  echo "--from-cache needs the directory of the file in LEAN_VENDOR_CACHE" >&2; exit 2
fi

target=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)/vendor/$file
check() { # the SHA-256 of a file, with the program that the system has
  if command -v sha256sum > /dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d' ' -f1
}
if [ -f "$target" ] && [ "$(check "$target")" = "$sha256" ]; then
  echo "already in place: vendor/$file"; exit 0
fi
mkdir -p "$(dirname "$target")"
part=$(mktemp "$target.XXXXXX")
trap 'rm -f "$part"' EXIT
if [ -n "$cache" ]; then
  cp "$cache/IndicatorSolution.lean" "$part"
else
  curl --fail --silent --show-error --location --retry 3 --output "$part" "$url"
fi
found=$(check "$part")
if [ "$found" != "$sha256" ]; then
  echo "wrong SHA-256 for $file: $found instead of $sha256; nothing was changed" >&2; exit 1
fi
chmod 644 "$part"
mv "$part" "$target"
echo "vendor/$file: commit $commit, SHA-256 $sha256"
