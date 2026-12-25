#!/bin/sh
# Second route and checks for Lemma 34, in the directory WORK of lemma34.sh, after it. usage: sh lemma34_checks.sh WORK
set -e
cd "$1"; p="python3 -u"
echo "== second route (SAT, exact decision on demand)"; for v in 3221 2222 3311; do $p ceg.py $v 600; done; $p sat332.py
echo "== lists of the search against all solutions of the SAT rules"; $p allsat6.py
echo "== control of the second route on (3,2,2)"; $p ctl322.py
echo "== five-point lemmas in a second formulation"; $p chklem.py lib5.pkl
echo "== real tame sets with a far point"; $p grow.py 1 60
echo "RESULT checks finished"
