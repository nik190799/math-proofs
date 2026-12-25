#!/bin/sh
# Makes and checks the certificates of proof-cycles-three-even-one-odd.md: 23 files, one for each root.
# Usage: sh make-three-even-one-odd.sh OUTPUT-FOLDER
# Settings: JOBS=n     number of searches at the same time (default 2)
#           LIMIT=s    time limit for one root in seconds (default 100000)
# It can be stopped and started again with the same folder: finished files are kept, unfinished ones are made again.
# Exit code: 0 if everything is proved, 1 if not, 2 for a wrong call.
set -u
ROOTS=23
complete() { [ -f "$1" ] && [ "$(tail -n 1 "$1")" = END ]; }

# One root (the script calls itself for this): --one ROOT, inside the output folder
if [ "${1:-}" = --one ]; then
    r=$2; f=certificates/$r.cert
    complete "$f" && exit 0
    ./search root "$r" "unfinished/$r" "${LIMIT:-100000}" > "log/$r"; e=$?
    if [ $e -ne 0 ] || ! complete "unfinished/$r"; then echo "$r: the search ended with exit code $e, see log/$r"; exit 1; fi
    mv "unfinished/$r" "$f" || exit 1
    tail -n 1 "log/$r"
    exit 0
fi

[ $# -eq 1 ] || { echo "usage: [JOBS=n] sh make-three-even-one-odd.sh OUTPUT-FOLDER"; exit 2; }
case $1 in -*) echo "usage: [JOBS=n] sh make-three-even-one-odd.sh OUTPUT-FOLDER"; exit 2 ;; esac
HERE=$(cd "$(dirname "$0")" && pwd) || exit 1
SELF=$HERE/$(basename "$0")
mkdir -p "$1" && cd "$1" && mkdir -p certificates unfinished log || exit 1
if command -v flock > /dev/null; then
    exec 9> lock; flock -n 9 || { echo "another run still uses the folder $1"; exit 1; }
fi
rm -f unfinished/*

# Programs. They are built under another name first, so that a broken build is not used.
build() { # NAME SOURCE OPTIONS...
    name=$1; src=$HERE/code/$2; shift 2
    if [ ! -x "$name" ] || [ "$src" -nt "$name" ]; then
        ${CXX:-g++} "$@" -std=c++17 -o "$name.new" "$src" && mv "$name.new" "$name" || { echo "cannot build $name"; exit 1; }
    fi
}
build search cycles_three_even_one_odd_search.cpp -O2 -march=native
build check cycles_three_even_one_odd_check.cpp -O2
build check2 cycles_three_even_one_odd_check2.cpp -O2

# The list of the files we expect
./search list > roots || exit 1
n=$(sort -u roots | wc -l)
[ "$n" -eq $ROOTS ] || { echo "$((n)) roots instead of $ROOTS"; exit 1; }
sed 's/$/.cert/' roots > expected

# The searches, large trees first, so that the processes end at about the same time
LIMIT=${LIMIT:-100000}; export LIMIT
{ grep -x -e '111p' -e '11hp' -e '1h1p' -e 'h11p' roots; grep -v -x -e '111p' -e '11hp' -e '1h1p' -e 'h11p' roots; } |
    xargs -P "${JOBS:-2}" -L 1 sh "$SELF" --one; e=$?
[ $e -eq 0 ] || { echo "some searches failed; start the script again after looking at the messages"; exit 1; }

# Compare the files made with the files expected, then check them in the order of the roots
sort expected > log/expected
(cd certificates && ls) | sort > log/made
cmp -s log/expected log/made || { echo "the files made are not the files expected:"; diff log/expected log/made; exit 1; }
for c in check check2; do
    # shellcheck disable=SC2046
    (cd certificates && ../$c $(cat ../expected)) > log/$c; e=$?
    if [ $e -ne 0 ] || [ "$(tail -n 1 log/$c)" != PROVED ]; then
        echo "NOT PROVED: $c ended with exit code $e, see log/$c"; exit 1
    fi
    echo "$c: $(tail -n 2 log/$c | head -n 1)"
done
echo "PROVED: all $ROOTS roots, both checking programs"
