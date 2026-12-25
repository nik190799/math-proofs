#!/bin/sh
# lemma34_second.sh [WORK]: Lemma 34 (|N| <= 7 for a set N with a far point), second program.  Needs Python with python-flint, python-sat, numpy, scipy.
# WORK = folder for the stored lemmas (default: a scratch folder, removed at the end).  Exit status 0 iff every step ends as it must.
cd "$(dirname "$0")" || exit 1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
W=$1; [ -z "$W" ] && { W=$(mktemp -d); trap 'rm -rf "$W"' EXIT; }
mkdir -p "$W"; rm -f "$W/lemmas.pkl"; bad=0
step() { echo "== $1"; python3 -u "$@" || { echo "FAILED: $1"; bad=1; }; }
step search.py "$W"                  # all six types of class sizes
step last_patterns.py "$W"           # the patterns of sizes (3,3,2) that search.py leaves
step recheck.py "$W"                 # final clauses once more with Glucose, planted errors
step controls.py "$W" 3000 300       # tests on real point sets
[ $bad = 0 ] && echo "RESULT Lemma 34, second program: all six types of 8 points refuted, |N| <= 7" || echo "RESULT Lemma 34, second program: NOT CONFIRMED"
exit $bad
