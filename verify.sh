#!/bin/sh
# Local proof and dependency checks on Lean 4.35.0. Comparator is a separate check.
set -eu
cd "$(dirname "$0")"
replay=no
challenge=yes
for flag in "$@"; do
  case "$flag" in
    --replay) replay=yes ;;
    --proof-only) challenge=no ;;
    *) echo 'Usage: sh verify.sh [--replay] [--proof-only]' >&2; exit 2 ;;
  esac
done

for file in *.lean Maximal/*.lean; do
  if [ "$challenge" = no ] && [ "$file" = Challenge.lean ]; then continue; fi
  awk '
    FNR == 1 && $0 != "module" { bad = 1 }
    /^theorem / { name = $2 }
    /(^|[^[:alnum:]_])(sorry|sorryAx|admit|axiom|native_decide|unsafe|ofReduceBool)([^[:alnum:]_]|$)/ {
      if (FILENAME != "Challenge.lean" || name != "growth" || $0 !~ /^  sorry$/) bad = 1
      holes[name]++
    }
    END {
      if (bad || FNR == 0 || FNR > 10000 || (FILENAME == "Challenge.lean" && (FNR > 1000 || holes["growth"] != 1))) {
        print "Check the module header, length and placeholders in " FILENAME
        exit 1
      }
    }
  ' "$file"
done
if [ "$challenge" = yes ]; then
  test "$(wc -c <Challenge.lean)" -le 102400
fi
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  lake exe cache get
fi
lake build Maximal Solution
lake env lean Checks.lean
if [ "$replay" = yes ]; then
  LEAN_NUM_THREADS=3 lake env leanchecker -v Maximal Solution
fi
if [ "$challenge" = yes ]; then
  lake build Challenge
fi
echo 'Local checks passed for the growth theorem. Run Comparator separately.'
