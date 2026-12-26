#!/usr/bin/env bash
# Checks the compiled library with programs that are part of the Lean toolchain:
#     lake build && lake env bash scripts/check.sh [number of processes] [steps]
# Temporary files (about 1.8 GB in step 4) go to a new directory in /tmp, or to $CHECK_TMP if it is set.
# Steps (default: 1 2 3 4):
#   1  axioms of the main theorems                                 -> logs/headline.txt
#   2  axioms of the whole library                                 -> logs/axioms.txt
#   3  every module is checked again by Lean's kernel              -> logs/leanchecker.txt
#   4  all theorems are exported and checked by another kernel     -> logs/nanoda.txt
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
jobs=${1:-4}; steps=${2:-1 2 3 4}; bad=0
if [ -n "${CHECK_TMP:-}" ]; then tmp=$CHECK_TMP; else tmp=$(mktemp -d); trap 'rm -r "$tmp"' EXIT; fi
export tmp; mkdir -p "$tmp" logs
say() { echo "$1"; [ "$2" -eq 0 ] || bad=1; }

step1() {
  lean -DautoImplicit=false Headline.lean > logs/headline.txt 2>&1; r=$?
  n=$(grep -c '^#print axioms' Headline.lean)
  ok=$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' logs/headline.txt)
  [ $r -eq 0 ] && [ "$n" -eq "$ok" ]; r=$?
  say "main theorems: $ok of $n depend on the three standard axioms only" $r
}

step2() {
  lean Audit.lean > logs/axioms.txt 2>&1; r=$?
  say "whole library: $(grep -o 'modules .*' logs/axioms.txt)" $r
}

# "leanchecker M" also checks the modules M.*, by default as many at a time as there are cores, and needs 3 to 4 GB of
# memory for each. With one thread it checks them one after the other.
one() { s=$(date +%s); LEAN_NUM_THREADS=1 leanchecker "$1" > "$tmp/$1.out" 2>&1; echo "exit=$? seconds=$(( $(date +%s) - s )) $1"; }
export -f one
step3() {
  find . \( -path ./.lake -o -path ./scripts -o -path ./logs \) -prune -o -name '*.lean' -print |
    sed 's|^\./||; s|^vendor/||; s|\.lean$||; s|/|.|g' | grep -vxE 'Audit|Everything' | sort > "$tmp/modules"
  xargs -a "$tmp/modules" -P "$jobs" -I{} bash -c 'one {}' | sort -k3 > logs/leanchecker.txt
  n=$(wc -l < "$tmp/modules"); ok=$(grep -c '^exit=0 ' logs/leanchecker.txt)
  [ "$n" -eq "$ok" ]; r=$?
  say "leanchecker: $ok of $n modules accepted" $r
}

step4() {
  lean scripts/Names.lean > "$tmp/names" 2>&1 || { say "nanoda: the list of names could not be made" 1; return; }
  { echo Everything; echo --; cat "$tmp/names"; } > "$tmp/args"
  xargs -a "$tmp/args" -d '\n' -n 1000000 -s 1900000 leanexport > "$tmp/export.ndjson" || { say "nanoda: the export failed" 1; return; }
  cat > "$tmp/nanoda.json" <<J
{"export_file_path":"$tmp/export.ndjson","use_stdin":false,"num_threads":2,"stack_size_bytes":268435456,
"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,
"nat_extension":true,"string_extension":true,"pp_declars":["PolyPrice.headline"],"pp_to_stdout":false,
"pp_output_path":"$tmp/pp.txt","print_success_message":true}
J
  touch "$tmp/pp.txt"
  nanoda_bin "$tmp/nanoda.json" > "$tmp/nanoda.out" 2>&1; r=$?
  { echo "theorems named in the export: $(wc -l < "$tmp/names")"; sed "s|$tmp/||g" "$tmp/nanoda.out"; } > logs/nanoda.txt
  say "nanoda: $(wc -l < "$tmp/names") theorems and everything they use: $(tail -n 1 logs/nanoda.txt)" $r
}

for i in $steps; do "step$i"; done
if [ $bad -eq 0 ]; then echo "all checks passed"; else echo "SOME CHECKS FAILED"; fi
exit $bad
