#!/bin/bash
# run.sh OUTDIR [J] : all computer parts of Proposition L5R, J units at a time (default 2). Resumable: units with a line "closed" in OUTDIR/results.txt are not run again.
# Last line "CLOSED: ..." and exit code 0 if every unit is closed and the strips cover all c in (0,968/1000]; otherwise "NOT CLOSED" and exit code 1. env ONLY="E V" restricts the kinds of units run.
D=$(cd "$(dirname "$0")"; pwd); [ -n "$1" ] || { echo "usage: run.sh OUTDIR [J]"; exit 2; }; mkdir -p "$1"; export O=$(cd "$1"; pwd) J=${2:-2} D
export H=$( (for f in "$D"/src/*.h "$D"/src/*.cpp; do g++ -x c++ -fpreprocessed -P -E "$f"; done; cat "$D/one.sh" "$D/small.sh") 2>/dev/null | sha256sum | cut -c1-12)   # hash of the programs without their comments
export W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
F="-O2 -march=x86-64-v3 -ffp-contract=off -std=gnu++17 -w"
(cd "$D/src" && g++ $F -DBSN=10240 special.cpp -o $W/special -lquadmath && for p in kb kf sw k0sw ktsw2 vm vm2 vmp loc locp; do g++ $F $p.cpp -o $W/$p -lquadmath || exit 1; done) || { echo "build failed"; exit 1; }
cp "$D/one.sh" "$D/small.sh" $W/; touch "$O/results.txt" "$O/log.txt"; python3 "$D/units.py" > $W/units
grep " closed $H " "$O/results.txt" | sed 's/ |.*//' | sort -u > $W/done; grep -vxFf $W/done $W/units > $W/todo; [ -s $W/done ] || cp $W/units $W/todo
[ -n "$ONLY" ] && { grep -E "^(${ONLY// /|})( |$)" $W/todo > $W/t2; mv $W/t2 $W/todo; }
xargs -P "$J" -d '\n' -n 1 bash $W/one.sh < $W/todo
python3 "$D/cover.py" "$O/results.txt" $W/units $H
