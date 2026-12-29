#!/bin/sh
# Makes and checks the certificates of proof-cycles-four-even-one-odd.md: 26 files, one for each root.
# Usage: sh make-four-even-one-odd.sh OUTPUT-FOLDER            everything
#        sh make-four-even-one-odd.sh OUTPUT-FOLDER ROOT...    only these roots; this proves only the statements about
#                                                              these roots, and the answer is never PROVED
#        sh make-four-even-one-odd.sh OUTPUT-FOLDER ROOT.K...  only the pieces of the branch K (0, 1, ...) of a root;
#                                                              nothing is checked. For the work on several computers:
#                                                              copy their folders "pieces" together at the end.
# Settings: JOBS=n     number of processes at the same time (default 2)
# Expected effort: about 420 hours of processor time for everything, nearly all of it for the searches. The
# small roots 00001 0000h h0000 h000h hh000 1111p 111hp 1110p 11hhp take a minute or two together.
# It can be stopped and started again with the same folder: finished pieces and checks are kept. The large roots are
# made in many pieces, and all processes share the work on them.
# Needs: g++ (C++17), Python 3, gzip, a Unix shell.
# Exit code: 0 if everything is proved (or the named roots are accepted), 1 if not, 2 for a wrong call.
set -u
ORDER="hhh0p hhhhp 1000p 00001 0000h h0000 h000h hh000 hhh00 hhhh0 hh00h 1100p 1h00p
1hh0p 10000 h0001 hhh0h hhhhh 1hh01 1h00h 1hhhp 11h0p 11hhp 1110p 111hp 1111p"
HERE=$(cd "$(dirname "$0")" && pwd) || exit 1
SELF=$HERE/$(basename "$0")
NAME=cycles_four_even_one_odd

# The script calls itself for single steps, inside the output folder.
# --join ROOT: puts the pieces together
if [ "${1:-}" = --join ]; then
    r=$2; c=certificates/$r.cert.gz
    [ -f "$c" ] && [ ! "pieces/$r.top" -nt "$c" ] && exit 0
    { python3 "$HERE/code/${NAME}_join.py" pieces "$r"; echo $? > "log/$r.join"; } |
        gzip -1 > "unfinished/$r" || exit 1
    [ "$(cat "log/$r.join")" = 0 ] || {
        echo "$r: the pieces do not fit together. Delete pieces/$r.top and the bad piece, and start again."; exit 1; }
    rm -f results/check/"$r".* results/check2/"$r".*
    mv "unfinished/$r" "$c"
    exit $?
fi
# --check PROGRAM ROOT K M D: checks part K of M of a root
if [ "${1:-}" = --check ]; then
    p=$2; r=$3; o=$r.$4.$5.$6
    case "$(cat "results/$p/$o" 2> /dev/null)" in ACCEPTED*) exit 0 ;; esac
    if [ "$p" = check ]; then gzip -dc "certificates/$r.cert.gz" 2> /dev/null | ./check - "$4" "$5" "$6"
    else gzip -dc "certificates/$r.cert.gz" 2> /dev/null | ./check2 "$4" "$5" "$6"; fi > "unfinished/$p.$o"; e=$?
    mv "unfinished/$p.$o" "results/$p/$o" || exit 1
    if [ $e -ne 0 ]; then echo "$p $o: exit code $e: $(head -c 300 "results/$p/$o")"; exit 1; fi
    exit 0
fi

usage() { echo "usage: [JOBS=n] sh make-four-even-one-odd.sh OUTPUT-FOLDER [ROOT...]"; exit 2; }
[ $# -ge 1 ] || usage
case $1 in -*) usage ;; esac
OUT=$1; shift
roots=; branches=
for x; do
    case " $(echo $ORDER) " in *" ${x%%.*} "*) ;; *) echo "no such root: $x"; usage ;; esac
    case $x in *.*) branches="$branches $x" ;; *) roots="$roots $x" ;; esac
done
[ -z "$roots" ] || [ -z "$branches" ] || { echo "either roots or branches"; usage; }
named=$roots
[ -n "$roots$branches" ] || roots=$ORDER
JOBS=${JOBS:-2}

mkdir -p "$OUT" && cd "$OUT" && mkdir -p pieces certificates results/check results/check2 unfinished log || exit 1
if command -v flock > /dev/null; then
    exec 9> lock; flock -n 9 || { echo "another run still uses the folder $OUT"; exit 1; }
fi
rm -f unfinished/*
find pieces -name '*.tmp*' -exec rm -f {} +

# Programs. They are built under another name first, so that a broken build is not used.
build() { # PROGRAM OPTIONS...
    p=$1; src=$HERE/code/${NAME}_$p.cpp; shift
    if [ ! -x "$p" ] || [ "$src" -nt "$p" ]; then
        [ "$p" = search ] || rm -rf "results/$p"/*  # they came from another program
        ${CXX:-g++} "$@" -std=c++17 -o "$p.new" "$src" && mv "$p.new" "$p" || { echo "cannot build $p"; exit 1; }
    fi
}
build search -O2 -march=native
build check -O2
build check2 -O2
echo $ORDER | tr ' ' '\n' > order
./search list | cmp -s - order || { echo "the search program has another list of roots"; exit 1; }

# The searches. The program divides the work among JOBS processes.
echo "searches:"
# shellcheck disable=SC2086
./search pieces pieces "$JOBS" $roots $branches > log/search; e=$?
[ $e -eq 0 ] || { echo "some pieces are not finished (exit code $e), see log/search; start the script again"; exit 1; }
if [ -n "$branches" ]; then echo "the pieces of$branches are made. Nothing was checked, nothing is proved."; exit 0; fi

# One file for each root
echo "joining:"
for r in $roots; do echo "$r"; done | xargs -P "$JOBS" -L 1 sh "$SELF" --join || exit 1

# Both checking programs, in parts of about 10 MB of the compressed file, but at most 60 parts for one root
echo "checking:"
for r in $roots; do
    m=$(($(wc -c < "certificates/$r.cert.gz") / 10000000 + 1)); [ $m -le 60 ] || m=60; k=0
    while [ $k -lt $m ]; do echo "check $r $k $m 3"; echo "check2 $r $k $m 2"; k=$((k + 1)); done
done > log/parts
xargs -P "$JOBS" -L 1 sh "$SELF" --check < log/parts || echo "some checks failed"

# All parts of all roots, the order of the roots, and the end step
# shellcheck disable=SC2086
python3 "$HERE/code/${NAME}_collect.py" order results/check results/check2 $named > log/collect; e=$?
cat log/collect
if [ -n "$named" ]; then exit $e; fi
if [ $e -eq 0 ] && [ "$(tail -n 1 log/collect)" = PROVED ]; then
    echo "PROVED: all 26 roots, both checking programs"
    exit 0
fi
echo "NOT PROVED"
exit 1
