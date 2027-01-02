#!/bin/bash
# run.sh OUTDIR [J]: proves Proposition L5S from nothing. OUTDIR: new or empty folder on a local disk; the same command goes on after a stop.
# J: number of sets treated at the same time (default 1). Last line "CLOSED: ..." and exit 0 if all seven sets are closed, else "NOT CLOSED" and exit 1.
# SETS="02458 01247" treats only some of the sets (then the last line says so).
D=$(cd "$(dirname "$0")" && pwd) || exit 1; [ -n "$1" ] || { echo "usage: run.sh OUTDIR [J]"; exit 1; }
mkdir -p "$1" || exit 1; O=$(cd "$1" && pwd) || exit 1; J=${2:-1}; ALL="01234 02346 01245 01235 02458 01247 01236"; S=${SETS:-$ALL}
if [ -n "$(ls -A "$O")" ] && [ ! -f "$O/SOURCES" ]; then echo "$O is not empty and was not made by run.sh"; exit 1; fi
sum=$(cd "$D" && cat src/* run.sh set.sh | cksum); [ -f "$O/SOURCES" ] && [ "$(cat "$O/SOURCES")" != "$sum" ] && { echo "$O was made with other programs: use an empty folder"; exit 1; }
echo "$sum" > "$O/SOURCES"; mkdir -p "$O/bin" "$O/logs" "$O/tmp"
F="-O3 -ffp-contract=off -fno-fast-math -w"; grep -q avx2 /proc/cpuinfo 2>/dev/null && F="$F -march=x86-64-v3"
for x in plane charts special elim forbidden solve; do [ -x "$O/bin/$x" ] || ${CXX:-g++} $F "$D/src/$x.cpp" -o "$O/bin/$x" || exit 1; done
echo $S | tr ' ' '\n' | xargs -P "$J" -I{} bash "$D/set.sh" "$O" {}
export PYTHONDONTWRITEBYTECODE=1; python3 "$D/src/report.py" check "$O/logs" $S > "$O/result.txt"; r=$?; cat "$O/result.txt"
bad=0; while read -r s n; do case " $S " in *" $s "*) m=$(grep "^{$(echo $s | sed 's/./&,/g;s/,$//')}" "$O/result.txt" | sed 's/.*|S|<=//'); [ "$m" = "$n" ] || { echo "$s: count $m, expected $n"; bad=1; };; esac; done < "$D/expected.txt"
if [ $r = 0 ]; then [ $bad = 0 ] && e="counts as expected" || e="some counts differ from expected.txt"
  [ "$S" = "$ALL" ] && echo "CLOSED: no line with exactly 5 points similar to one of the seven sets if |S| >= 130 ($e)" || echo "CLOSED for the sets $S only ($e)"; exit 0; fi
echo "NOT CLOSED"; exit 1
