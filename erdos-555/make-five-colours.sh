#!/bin/sh
# Makes and checks the certificates of proof-cycles-five-colours-2.md: six folders, one for each root.
# Usage: sh make-five-colours.sh OUTPUT-FOLDER            everything
#        sh make-five-colours.sh OUTPUT-FOLDER ROOT...    makes only the certificates of these roots; nothing is
#                                                         checked, and nothing is proved
# Settings: JOBS=n     number of processes at the same time (default 2)
# Expected effort: about 20 hours of processor time (15 for the searches, 5 for the checks) and about 1.1 GB on the
# disk. The roots hhhhh, 1hhh0 and 1hh00 together need about 10 minutes.
# It can be stopped and started again with the same folder: finished pieces are kept, and so is the result of a
# checking program that has accepted everything. The progress is printed as finished/total. The total grows during a
# search, because a large piece is divided into smaller ones.
# Needs: g++ (C++17), zlib, gzip, Linux.
# Exit code: 0 if everything is proved (or the named certificates are made), 1 if not, 2 for a wrong call.
set -u
ORDER="hhhh0 10000 1h000 1hh00 1hhh0 hhhhh"
HERE=$(cd "$(dirname "$0")" && pwd) || exit 1
NAME=cycles_five_colours

usage() { echo "usage: [JOBS=n] sh make-five-colours.sh OUTPUT-FOLDER [ROOT...]"; exit 2; }
[ $# -ge 1 ] || usage
case $1 in -* | '') usage ;; esac
OUT=$1; shift
for r; do case " $ORDER " in *" $r "*) ;; *) echo "no such root: $r"; usage ;; esac; done
named="$*"
JOBS=${JOBS:-2}
case $JOBS in '' | *[!0-9]* | 0) echo "JOBS must be a positive number"; usage ;; esac

mkdir -p "$OUT" && cd "$OUT" && mkdir -p certificates results || exit 1
if command -v flock > /dev/null; then
    exec 9> lock; flock -n 9 || { echo "another run still uses the folder $OUT"; exit 1; }
fi

# Programs. They are built under another name first, so that a broken build is not used.
build() { # PROGRAM SOURCE OPTIONS...
    p=$1; src=$HERE/code/$2; shift 2
    if [ ! -x "$p" ] || [ "$src" -nt "$p" ]; then
        rm -f "results/$p"  # it came from another program
        ${CXX:-g++} -std=c++17 -o "$p.new" "$src" "$@" && mv "$p.new" "$p" || { echo "cannot build $p"; exit 1; }
    fi
}
build search ${NAME}_search.cpp -O3 -march=native
build check ${NAME}_check.cpp -O2
build check2 ${NAME}_check2.cpp -O2 -lz

# The searches. A profile that was a root before is assumed not to occur. The root hhhhh stands for the case that all
# types have only halves and needs no list. In the root 1hhh0 the inequality O is used.
echo "searches: finished/total pieces"
for r in ${named:-$ORDER}; do
    c=certificates/$r; o=
    case $r in
        hhhh0 | hhhhh) ex= ;;
        10000) ex="hhhh0" ;;
        1h000) ex="hhhh0 10000" ;;
        1hh00) ex="hhhh0 10000 1h000" ;;
        1hhh0) ex="hhhh0 10000 1h000 1hh00"; o=O ;;
    esac
    if [ -f "$c/finished" ]; then echo "$r: ready"; continue; fi
    rm -f results/check results/check2
    echo "$r:"
    mkdir -p "$c" && ./search "$r" "$c" "$JOBS" "$ex" $o || { echo "$r: the search did not end"; exit 1; }
    : > "$c/finished"
done
if [ -n "$named" ]; then echo "The certificates of $named are made. Nothing was checked, nothing is proved."; exit 0; fi

# Both checking programs. Each of them reads all six certificates and compares the list of the roots.
e=0
for p in check check2; do
    if [ "$(tail -n 1 "results/$p" 2> /dev/null | cut -c1-7)" = "PROVED " ]; then
        echo "$p: ready"
    else
        echo "$p: finished/total files"
        rm -f "results/$p"
        # shellcheck disable=SC2086
        (cd certificates && "../$p" "$JOBS" $ORDER; echo $? > "../results/$p.exit") | tee "results/$p.new"
        if [ "$(cat "results/$p.exit")" = 0 ] && [ "$(tail -n 1 "results/$p.new" | cut -c1-7)" = "PROVED " ]; then
            mv "results/$p.new" "results/$p"
        else e=1; fi
    fi
done
if [ $e -eq 0 ]; then
    echo "summary:"
    for p in check check2; do echo "$p:"; grep -v '^  ' "results/$p"; done
    echo "PROVED: all six roots, both checking programs"
    exit 0
fi
echo "NOT PROVED"
exit 1
