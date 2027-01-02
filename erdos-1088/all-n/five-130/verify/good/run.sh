#!/bin/bash
# usage: run.sh OUTDIR [J [K/M]]   runs share K of M (without K/M: everything, then the count) with J processes (default 1); OUTDIR is a folder that is empty or holds results of this program (then the run is continued)
#        run.sh OUTDIR count       the final count: OUTDIR must hold the files part-K-of-M.txt of all shares (copy them into one folder)
#        run.sh OUTDIR test        the tests (tests/run_tests.sh)
# Everything takes 10 to 15 CPU hours. Needs Python 3, g++ (C++17) and an x86-64 processor with AVX2. Exit code 0 only if everything is closed (with K/M: if the share has ended).
[ -n "$1" ] || { sed -n 2,5p "$0"; exit 2; }
D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1" || exit 2; O=$(cd "$1" && pwd); J=${2:-1}; S=${3:-1/1}; K=${S%/*}; M=${S#*/}; export PYTHONDONTWRITEBYTECODE=1
W=$(mktemp -d) || exit 2; trap 'rm -rf "$W"' EXIT; trap 'exit 130' INT TERM
python3 "$D/src/units.py" "$W/charts.txt" "$W/units.txt" > "$W/units.log" || { cat "$W/units.log"; echo "NOT CLOSED: list of units"; exit 1; }
count() { cat "$W/units.log"; python3 "$D/count.py" "$O" "$W"; }
case $J in count) count; exit $? ;; test) bash "$D/tests/run_tests.sh" "$W"; exit $? ;; esac
case "$J$K$M" in *[!0-9]*) echo "J and K/M must be numbers"; exit 2 ;; esac
[ "$J" -ge 1 ] && [ "$K" -ge 1 ] && [ "$K" -le "$M" ] || { echo "J >= 1 and 1 <= K <= M"; exit 2; }
F=$(cd "$D" && python3 -c 'import common;print(common.FLAGS,"-DTAG=\\\""+common.tag()+"\\\"")')
c() { eval "g++ $F '$D/src/$1.cpp' -o '$W/$(basename $1)' $2" || { echo "NOT CLOSED: $1 does not compile"; exit 1; }; }
c chart; c corner; c box; c golden/golden; c line -lquadmath
python3 "$D/drive.py" "$O" "$W" "$J" "$K" "$M" & P=$!; trap 'kill $P; exit 130' INT TERM; wait $P || exit 1
if [ "$M" = 1 ]; then count; else echo "share $K of $M has ended: $O/part-$K-of-$M.txt"; fi
