#!/bin/bash
# usage: bash run_all.sh [OUTDIR]     all programs of five-122.md, about 5 minutes. Needs Python 3 with python-flint, python-sat and sympy, and g++.
# Last line "CLOSED: ..." and exit code 0 only if every step gives the expected answer; otherwise "NOT CLOSED" and exit code 1.
V=$(cd "$(dirname "$0")" && pwd); O=${1:-$(mktemp -d)}; mkdir -p "$O" && O=$(cd "$O" && pwd) || exit 2; export PYTHONDONTWRITEBYTECODE=1; cd "$V" || exit 2; open=
step(){ n=$1; want=$2; shift 2; "$@" > "$O/$n.txt" 2>&1; r=$?; l=$(tail -n 1 "$O/$n.txt"); echo "$n: $l"; [ $r = 0 ] && case $l in *"$want"*) true ;; *) false ;; esac || { echo "   expected: $want (exit code $r)"; open="$open $n"; }; }
step patterns "ALL OK" python3 -c "from order_sat import PAT,parse; import read_text; assert {z:parse(s) for z,s in PAT.items()}==read_text.PAT; print('ALL OK')"
step certificates "ALL OK" python3 check_certificates.py
step certificates_2 "ALL OK" python3 check_certificates_2.py
step hand "ALL OK" python3 hand.py
step order_A "proof lines" python3 order_sat.py A 12 cadical153 "$O/A"
grep -q "m 12 .*-> UNSAT" "$O/order_A.txt" || open="$open order_A"
step order_B "proof lines" python3 order_sat.py B 12 cadical195 "$O/B"
grep -q "m 12 .*-> UNSAT" "$O/order_B.txt" || open="$open order_B"
g++ -O2 -std=c++17 -o "$O/rup" rup.cpp || open="$open compile"
step proof_A "VERIFIED UNSAT" "$O/rup" "$O/A.cnf" "$O/A.drat"
step proof_B "VERIFIED UNSAT" "$O/rup" "$O/B.cnf" "$O/B.drat"
step order_2 " UNSAT " python3 order_sat_2.py 12 glucose4
step eleven " SAT " python3 order_sat_2.py 11 cadical195
[ -z "$open" ] && { echo "CLOSED: a 5-free chain has at most 11 points, so every 122 points of the plane contain five with ten different distances"; exit 0; }
echo "NOT CLOSED:$open"; exit 1
