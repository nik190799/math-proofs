#!/bin/sh
# usage: sh run.sh OUTDIR [J]     J processes at a time (default 1)
# OUTDIR: a new or empty folder, or one of an interrupted run with the same programs: a part that has ended with exit code 0 is not run again.
# Last line "CLOSED: ..." and exit code 0 if every part is closed, else "NOT CLOSED" and exit code 1.
[ -n "$1" ] || { sed -n 2,4p "$0"; exit 2; }
V=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1" && cd "$1" || exit 2; J=${2:-1}; export PYTHONDONTWRITEBYTECODE=1; unset PYTHONOPTIMIZE
sum=$(cd "$V" && cat *.* | sha256sum | cut -c1-16); if [ -e SOURCES ]; then [ "$(cat SOURCES)" = "$sum" ] || { echo "NOT CLOSED: the folder was made with other programs"; exit 1; }; elif [ -n "$(ls -A .)" ]; then echo "NOT CLOSED: the folder is not empty"; exit 1; fi
echo "$sum" > SOURCES; ln -sfn "$V" v; : > parts
# a part closes if its program ends with exit code 0 and the last line of its output begins with CLOSED (compilers: no output)
cat > one.sh <<'X'
n=$1; shift; [ -e $n.ok ] && exit 0; s=$(date +%s); "$@" > $n.log 2> $n.err; r=$?; case $n in compile_*) ;; *) tail -n 1 $n.log | grep -q '^CLOSED' || r="$r, no line CLOSED" ;; esac
[ "$r" = 0 ] && : > $n.ok; echo "$n exit $r, $(($(date +%s)-s)) s | $(tail -n 1 $n.log)" >> run.log
X
run() { cut -d' ' -f1 jobs >> parts; xargs -r -P $J -L 1 sh one.sh < jobs; }
for p in colourings second classes evaluate; do echo "compile_$p g++ -std=c++17 -w -O3 -pthread -o $p v/$p.cpp"; done > jobs; run
{ for k in 0 1 2 3; do echo "certificate$k python3 v/certificate.py v/cert.json $k"; done; for k in 0 1; do echo "second$k python3 v/second.py v/cert.json $k"; done
  echo "classes ./classes"; echo "third python3 v/third.py v/cert.json ."; echo "facts python3 v/facts.py v/cert.json"; echo "test_sets python3 v/test_sets.py v/cert.json"; } > jobs; run
{ echo "second_sum python3 v/second.py v/cert.json sum"; echo "evaluate ./evaluate . classes.bin"; echo "invariance ./evaluate . classes.bin invariance"; echo "test_damage python3 v/test_damage.py v/cert.json ."; } > jobs; run
e=0; n=0; for p in $(cat parts); do n=$((n+1)); [ -e $p.ok ] || { echo "open: $p"; e=1; }; done
[ $e = 0 ] && [ $n = 18 ] || { echo "NOT CLOSED"; exit 1; }
echo "CLOSED: certificate, $n parts"
