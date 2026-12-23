#!/bin/sh
# plantall.sh WORK TABDIR OUT CHART...: planted +1 errors.  For each chart given (after run_orders.py), the unmodified
# stored table must be ACCEPTED (check.py exit 0) and every table with one stored order raised by 1 must be REJECTED
# (exit 1).  Kinds: f (pair table, k>=1), f0 (pair table, k=0), t (third-circle table), d (disc), num, D (D4); 2 positions each.
# Charts without order tables (no runs) are skipped; at least one chart with runs is needed for exit 0.
H=$(cd "$(dirname "$0")" && pwd); W=$1; T=$2; O=$3; shift 3; : > "$O"; N=0
for k in "$@"; do
  R=$(ls $W/q[1-9]_$k 2>/dev/null); [ -z "$R" ] && { [ "$(wc -c < "$T/tab_$k")" -gt 8 ] && { echo "chart $k: table but no runs" >> "$O"; exit 1; }; echo "chart $k: no runs" >> "$O"; continue; }; N=$((N+1))
  echo "== chart $k (runs: $(echo $R|wc -w))" >> "$O"
  python3 "$H/check.py" "$T/tab_$k" "$W/A_$k" $R >> "$O" 2>&1; echo "chart $k unmodified exit $?" >> "$O"
  for kind in f f0 t d num D; do for s in 1 2; do
    rm -f "$W/pl_${k}_${kind}_$s"
    python3 "$H/plant.py" "$T/tab_$k" "$W/pl_${k}_${kind}_$s" $kind $s >> "$O" 2>&1 || { echo "chart $k: plant.py failed" >> "$O"; exit 1; }
    python3 "$H/check.py" "$W/pl_${k}_${kind}_$s" "$W/A_$k" $R >> "$O" 2>&1; echo "chart $k planted $kind seed $s exit $?" >> "$O"
  done; done
done
n0=$(grep -c 'unmodified exit 0' "$O"); n1=$(grep -c 'planted .* exit 1' "$O"); np=$(grep -c 'planted ' "$O")
echo "unmodified accepted $n0 of $N; planted rejected $n1 of $np" >> "$O"; [ "$N" -gt 0 ] && [ "$n0" = "$N" ] && [ "$n1" = "$np" ]
