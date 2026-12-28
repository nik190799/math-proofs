#!/bin/sh
# run_jobs.sh OUTDIR [PROCESSES]: compiles, runs jobs.txt (finished jobs are skipped, so it can be started again), then the cover check.  Files: OUTDIR/cCHART_K_PARTofPARTS.txt.
# Each job starts with a copy of OUTDIR/pool.txt (at first recorded/vectors.txt); its new vectors are merged into this file at the end of the job.
D=$(cd "$(dirname "$0")" && pwd); O=$1; N=${2:-4}; mkdir -p "$O" || exit 2; O=$(cd "$O" && pwd)
F="-O3 -march=x86-64-v3 -ffp-contract=off -w"
[ -x "$O/edge_search" ] || g++ $F -o "$O/edge_search" "$D/edge_search.cpp" || exit 2
[ -x "$O/edge_search_r" ] || g++ $F -o "$O/edge_search_r" "$D/edge_search_r.cpp" || exit 2
[ -s "$O/pool.txt" ] || cp "$D/recorded/vectors.txt" "$O/pool.txt"
grep -v '^#' "$D/jobs.txt" | xargs -P "$N" -L 1 sh "$D/run_job.sh" "$D" "$O"
R=0; for c in 4 1 2; do python3 "$D/cover_check.py" $c "$O"/c${c}_*of*.txt > "$O/cover_$c.txt"; tail -n 1 "$O/cover_$c.txt" | grep -q '^COVERED$' || R=1; echo "chart $c: $(tail -n 1 "$O/cover_$c.txt")"; done
exit $R
