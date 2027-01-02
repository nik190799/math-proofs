#!/bin/bash
# usage: bash run_all.sh OUTDIR [J]     runs all programs of five-130.md and of its chapters, J processes at a time (default 1).
# OUTDIR: a new or empty folder, or one of an interrupted run with the same programs (then the run goes on). Every part has a subfolder and a file PART.out with its output.
# Last line "CLOSED: every 130 points ..." and exit code 0 only if all six parts are closed; otherwise "NOT CLOSED" with the names of the open parts and exit code 1.
[ -n "$1" ] || { sed -n 2,4p "$0"; exit 2; }
case ${2:-1} in *[!0-9]*|0) echo "J must be a positive number"; exit 2 ;; esac
V=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1" && O=$(cd "$1" && pwd) || exit 2; J=${2:-1}; unset ONLY SETS; export PYTHONDONTWRITEBYTECODE=1; open=
python3 -c 'import sympy,mpmath,numpy,networkx' || { echo "NOT CLOSED: a Python package is missing"; exit 1; }
for p in lines certificate good sets ratio ratio-c1; do
  bash "$V/$p/run.sh" "$O/$p" $J > "$O/$p.out" 2> "$O/$p.err"; r=$?; l=$(tail -n 1 "$O/$p.out"); echo "$p: exit code $r | $l"
  [ $r = 0 ] && case $l in "CLOSED:"*) true ;; *) false ;; esac || open="$open $p"
done
[ -z "$open" ] && { echo "CLOSED: every 130 points of the plane contain five with ten different distances (six parts)"; exit 0; }
echo "NOT CLOSED:$open"; exit 1
