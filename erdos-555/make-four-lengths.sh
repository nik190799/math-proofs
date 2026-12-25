#!/bin/sh
# Makes the certificates for the parts I4, II4 and III4 of proof-cycles-four-lengths.md.
# Usage: sh make-four-lengths.sh OUTPUT-FOLDER [PART...]     JOBS=n sets the number of processes.
# The program can be stopped and started again: finished pieces are kept.
set -e
OUT=${1:?usage: sh make-four-lengths.sh OUTPUT-FOLDER [PART...]}; shift
[ $# -gt 0 ] || set -- I4 II4 III4
HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$OUT"; cd "$OUT"
[ -x ./search ] || ${CXX:-g++} -Ofast -march=native -mprefer-vector-width=512 -std=c++17 -w -o search "$HERE/code/cycles_four_lengths_search.cpp"
: > jobs

# one PART REG THRESHOLD ROOT KIND EXCLUDED...: one line in the file jobs for every branch at the root
one() {
    part=$1; reg=$2; thr=$3; root=$4; kind=$5; shift 5
    if [ $root = hhhh ]; then echo "$part $reg $thr $root $kind 0 9999" >> jobs; return; fi
    n=$(REG=$reg LO=9999 ./search 4 $thr 60 $root $kind - "$@" | grep -c SKIPPED)
    i=0; while [ $i -lt $n ]; do echo "$part $reg $thr $root $kind $i $((i+1))${*:+ $*}" >> jobs; i=$((i+1)); done
}
for part in "$@"; do
    case $part in
    I4) reg=1; thr=40000; first="hh00 hhh0 hh0h"; hubs="1000 1h00 1hh0 100h 1h0h 0001 h001 hh01 1001 1h01"; dead="" ;;
    II4) reg=9; thr=60000; first="h00h hhh0 hh0h"; hubs="1000 1h00 1hh0 100h 1h0h 0001 h001 hh01 1100 110h 11h0"; dead="hh00" ;;
    III4) reg=8; thr=20000; first="h00h hhh0 hh0h"; hubs="1000 1h00 1hh0 100h 1h0h 0001 h001 hh01 1100 110h 11h0"; dead="hh00" ;;
    *) echo "no such part: $part"; exit 2 ;;
    esac
    for root in $first; do one $part $reg $thr $root 0 $dead; dead="$dead $root"; done
    for root in $hubs; do one $part $reg $thr $root 2 $dead; done
    one $part $reg $thr hhhh 1
done
echo "$(wc -l < jobs) pieces"

cat > piece.sh <<'P'
part=$1; reg=$2; thr=$3; root=$4; kind=$5; lo=$6; hi=$7; shift 7
name=$part-$root-$lo
[ -f $name.gz ] && exit 0
[ $root = hhhh ] && export HONLY=1 && kind=0
REG=$reg LO=$lo HI=$hi ./search 4 $thr 36000 $root $kind $name.tmp "$@" > $name.out || { echo "$name stopped"; exit 1; }
if grep -Eq 'REAL|UNFINISHED' $name.out; then echo "$name failed"; exit 1; fi
gzip -1n < $name.tmp > $name.part; mv $name.part $name.gz; rm $name.tmp $name.out
P
xargs -P "${JOBS:-4}" -L 1 sh piece.sh < jobs
missing=$(while read -r part reg thr root kind lo rest; do [ -f $part-$root-$lo.gz ] || echo x; done < jobs | wc -l)
[ "$missing" -eq 0 ] || { echo "$missing pieces are missing"; exit 1; }
echo "all $(wc -l < jobs) pieces are in $OUT"
