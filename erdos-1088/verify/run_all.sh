#!/bin/sh
# usage: sh run_all.sh [processes] [folder for results]     everything can be interrupted and started again: finished pieces are kept
# needs: Singular (path in the variable SINGULAR if it is not in PATH), Python 3 with python-flint, g++ with C++17 and libquadmath, xz support in Python
set -e; unset FILT SKIP
P=; all() { for p in $P; do wait $p || { echo 'a process failed; look at the files *.err* and *.log, then start again'; exit 1; }; done; P=; }
N=${1:-4}; O=${2:-results}; D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$O"; O=$(cd "$O" && pwd); cd "$D"
for f in data/verdicts.txt.xz data/order.txt data/sevens.txt; do [ -s $f ] || { echo "missing $f"; exit 1; }; done
g++ -O2 -std=c++17 -o "$O/sixes" sixes.cpp
g++ -O2 -std=gnu++17 -o "$O/grow" grow.cpp -lquadmath
g++ -O3 -march=x86-64-v3 -std=c++17 -o "$O/search" search.cpp
[ -s "$O/fives.txt" ] || python3 fives.py "$O/fives.txt" > "$O/fives.log"
[ -s "$O/sixes.txt" ] || { "$O/sixes" "$O/fives.txt" "$O/sixes.tmp" > "$O/sixes.log"; mv "$O/sixes.tmp" "$O/sixes.txt"; }
# Claims C2 and C3
for i in $(seq "$N"); do python3 judge.py data/verdicts.txt.xz "$O/judge" 1500 "$O/grow" & P="$P $!"; done; all
# Claim C4, sevens
split -n r/"$N" data/sevens.txt "$O/sev."
for f in "$O"/sev.??; do python3 sevens.py data/order.txt "$O/sevens" "$O/search" "$O/grow" $(cat "$f") > "$f.log" & P="$P $!"; done; all
# Claim C4, all other positions
for i in $(seq "$N"); do SKIP=data/sevens.txt "$O/search" data/order.txt 13 run "$O/search_out" 10 7200 2> "$O/search.err$i" & P="$P $!"; done; all
python3 join.py "$O/sixes.txt" data/verdicts.txt.xz "$O/judge" data/order.txt "$O/search_out" "$O/sevens"
