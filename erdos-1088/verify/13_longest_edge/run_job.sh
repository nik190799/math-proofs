#!/bin/sh
# run_job.sh PACKAGE OUTDIR CHART K PART PARTS [r]: one line of jobs.txt, called by run_jobs.sh; r: with edge_search_r
D=$1; O=$2; n=c$3_$4_$5of$6; B=edge_search; VARIANT=; [ "$7" = r ] && { B=edge_search_r; VARIANT=1; }; export VARIANT
tail -n 1 "$O/$n.txt" 2>/dev/null | grep -q '^DONE' && exit 0
m() { while ! mkdir "$O/lock" 2>/dev/null; do sleep .2; done; "$@"; rmdir "$O/lock"; }
m cp "$O/pool.txt" "$O/pool_$n"
sh "$D/run_slab.sh" "$O/$B" $3 $4 $5 $6 "$O/$n.txt" "$O/pool_$n" >> "$O/log.txt" 2>&1 || echo "$3 $4 $5 $6" >> "$O/failed.txt"
m sh -c 'LC_ALL=C sort -u "$1" "$2" > "$1.new" && mv "$1.new" "$1" && rm -f "$2"' - "$O/pool.txt" "$O/pool_$n"
exit 0
