#!/bin/sh
# run_jobs.sh OUTDIR [PROCESSES]: compiles, runs jobs.txt (slowest first; finished jobs are skipped, so it can be started again), then the cover check.
D=$(cd "$(dirname "$0")" && pwd); O=$1; N=${2:-4}; mkdir -p "$O" || exit 2
[ -x "$O/edge_search" ] || g++ -O3 -march=native -w -o "$O/edge_search" "$D/edge_search.cpp" || exit 2
xargs -P "$N" -L 1 sh -c 'sh "$0/run_slab.sh" "$1/edge_search" $2 $3 $4 $5 "$1/c$2_$3_$4.txt" >> "$1/log.txt" 2>&1 || echo "$2 $3 $4 $5" >> "$1/failed.txt"; exit 0' "$D" "$O" < "$D/jobs.txt"
R=0; for c in 4 1 2; do python3 "$D/cover_check.py" $c "$O"/c${c}_*_*.txt > "$O/cover_$c.txt"; tail -n 1 "$O/cover_$c.txt" | grep -q '^COVERED$' || R=1; echo "chart $c: $(tail -n 1 "$O/cover_$c.txt")"; done
exit $R
