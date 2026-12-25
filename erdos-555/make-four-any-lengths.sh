#!/bin/sh
# Makes and checks the certificates of proof-cycles-four-any-lengths.md: the five regions C1, C2, E, M1, M2 for
# four colours, and the small region T3 for three colours.
# Usage: sh make-four-any-lengths.sh OUTPUT-FOLDER [REGION...]
# Settings: JOBS=n     number of searches at the same time (default 4)
#           LIMIT=s    time limit for one root in seconds (default 100000)
#           ROOTS="0001 h1h0"   only these roots, as a test; then no region is proved
# It can be stopped and started again with the same folder: finished files are kept, unfinished ones are made again.
# Exit code: 0 if every region asked for is proved, 1 if not, 2 for a wrong call, 3 after a test with ROOTS.
set -u
REGIONS="T3 C1 C2 E M1 M2"
usage() { echo "usage: [JOBS=n] sh make-four-any-lengths.sh OUTPUT-FOLDER [T3|C1|C2|E|M1|M2 ...]"; exit 2; }

# The rays of a region (capacities, then the claim) and the number of its roots. The checking program has its own table.
region() {
    s=4; front=
    case $1 in
    T3) s=3; count=13; rays="0 0 1 2  0 1 1 3  1 1 1 4" ;;
    C1) count=49; rays="0 0 0 1 2  0 0 1 1 3  0 1 1 1 4  1 1 1 2 7" ;;
    C2) count=53; rays="0 0 0 1 2  0 0 1 1 3  0 1 1 1 4  1 1 1 3 9  1 1 3 3 11" ;;
    E) count=53; rays="0 1 1 1 4  1 1 1 1 6  2 2 2 3 13  2 2 3 3 14"
       front="h0h0 0hh0 h00h 0h0h 00hh 0hhh h0hh hh0h hhh0" ;;
    M1) count=49; rays="0 1 1 1 4  1 1 1 2 7  1 1 2 2 9  1 1 2 3 10  2 2 2 3 13" ;;
    M2) count=53; rays="0 1 1 1 4  1 1 2 2 9  1 1 2 3 10  1 1 3 3 11" ;;
    *) echo "no such region: $1"; exit 2 ;;
    esac
}
# The search without any other setting from outside: search SECONDS NAME=VALUE...
search() {
    sec=$1; shift
    # shellcheck disable=SC2086
    if [ -n "$front" ]; then set -- "$@" "FRONT=$front"; fi
    env -i PATH="$PATH" FIXZ=1 VB=1 "$@" ./search $s "$sec" $rays
}
complete() { [ -f "$1" ] && [ "$(tail -n 1 "$1")" = END ]; }

# One root (the script calls itself for this): --one REGION ROOT, inside the output folder
if [ "${1:-}" = --one ]; then
    c=$2; r=$3; region "$c"; f=$c.$r.cert
    complete "certificates/$f" && exit 0
    rm -f "certificates/$f"; u=unfinished/$$.$c
    search "${LIMIT:-100000}" "ONLY=$r" "CERT=$u" > "log/$c.$r" 2>&1; e=$?
    if [ $e -ne 0 ]; then echo "$c $r: the search ended with exit code $e, see log/$c.$r"; exit 1; fi
    if ! complete "$u.$r.cert"; then echo "$c $r: the certificate has no end"; exit 1; fi
    mv "$u.$r.cert" "certificates/$f" || exit 1
    echo "$c $r: $(sed -n 's/.* DONE \(nodes [0-9]*\) t \(.*\)/\1, \2 s/p' "log/$c.$r")"
    exit 0
fi

[ $# -ge 1 ] || usage
case $1 in -*) usage ;; esac
OUT=$1; shift
# shellcheck disable=SC2086
[ $# -gt 0 ] || set -- $REGIONS
for c in "$@"; do region "$c"; done
HERE=$(cd "$(dirname "$0")" && pwd) || exit 1
SELF=$HERE/$(basename "$0")
mkdir -p "$OUT" && cd "$OUT" && mkdir -p certificates unfinished log || exit 1
if command -v flock > /dev/null; then
    exec 9> lock; flock -n 9 || { echo "another run, or a search left from it, still uses the folder $OUT"; exit 1; }
fi
rm -f unfinished/*

# Programs. They are built under another name first, so that a broken build is not used.
build() { # NAME SOURCE OPTIONS...
    name=$1; src=$HERE/code/$2; shift 2
    if [ ! -x "$name" ] || [ "$src" -nt "$name" ]; then
        ${CXX:-g++} "$@" -std=c++17 -o "$name.new" "$src" && mv "$name.new" "$name" || { echo "cannot build $name"; exit 1; }
    fi
}
build search cycles_four_any_lengths_search.cpp -O2 -march=native
build check cycles_four_any_lengths_check.cpp -O2
python3 "$HERE/code/cycles_four_any_lengths_regions.py" || { echo "the table of the regions is wrong"; exit 1; }

# The list of the files we expect
: > expected
for c in "$@"; do
    region "$c"
    roots=$(search 1 LIST=1 | sed -n 's/^roots [0-9]*: *//p')
    n=$(echo "$roots" | wc -w)
    [ "$n" -eq $count ] || { echo "$c: $n roots instead of $count"; exit 1; }
    for r in $roots; do
        if [ -n "${ROOTS:-}" ]; then case " $ROOTS " in *" $r "*) ;; *) continue ;; esac; fi
        # large trees first, so that the processes end at about the same time
        case $r in 0hhh | h0hh | hh0h | hhh0 | 1010 | 1100 | 0110 | 0101 | 1001) k=0 ;; *) k=1 ;; esac
        echo "$k $c $r"
    done
done | sort -s -k 1,1 > expected.new || exit 1
if grep -v '^[01] [A-Z][0-9]* [0h1]*$' expected.new; then echo "cannot make the list of roots"; exit 1; fi
mv expected.new expected
[ -s expected ] || { echo "no roots"; exit 1; }
total=$(wc -l < expected)
echo "$((total)) certificates to make or keep"

# The searches
LIMIT=${LIMIT:-100000}; export LIMIT
cut -d ' ' -f 2- expected | xargs -P "${JOBS:-4}" -L 1 sh "$SELF" --one; e=$?
[ $e -eq 0 ] || { echo "some searches failed; start the script again after looking at the messages"; exit 1; }

# Compare what was made with what was expected, region by region, then check
bad=0
for c in "$@"; do
    awk -v c="$c" '$2 == c {print $2 "." $3 ".cert"}' expected | sort > "log/$c.expected"
    if [ -n "${ROOTS:-}" ]; then
        while read -r f; do complete "certificates/$f" || { echo "missing: $f"; bad=1; }; done < "log/$c.expected"
        [ -s "log/$c.expected" ] || continue
        # shellcheck disable=SC2046
        (cd certificates && ../check $(cat "../log/$c.expected")) > "log/$c.test"; e=$?
        cat "log/$c.test"; [ $e -eq 0 ] || bad=1
        continue
    fi
    (cd certificates && ls | grep "^$c\\.") | sort > "log/$c.made"
    if ! cmp -s "log/$c.expected" "log/$c.made"; then
        echo "$c: the files made are not the files expected:"; diff "log/$c.expected" "log/$c.made"; bad=1; continue
    fi
    # shellcheck disable=SC2046
    (cd certificates && ../check -c "$c" $(cat "../log/$c.expected")) > "log/$c.check"; e=$?
    if [ $e -eq 0 ] && [ "$(tail -n 1 "log/$c.check")" = "PROVED region $c" ]; then
        awk -v c="$c" '$1 == "OK" {n++; for (i = 2; i < NF; i++) if ($i == "nodes" || $i == "skipped") k += $(i+1)}
            END {printf "PROVED region %s: %d roots, %d nodes\n", c, n, k}' "log/$c.check"
    else
        echo "$c: NOT PROVED (exit code $e), see log/$c.check"; grep -v '^OK' "log/$c.check"; bad=1
    fi
done
[ $bad -eq 0 ] || { echo "NOT ALL PROVED"; exit 1; }
if [ -n "${ROOTS:-}" ]; then echo "test with some roots only: nothing is proved"; exit 3; fi
echo "ALL REGIONS PROVED: $*"
