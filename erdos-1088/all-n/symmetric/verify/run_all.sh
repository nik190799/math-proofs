#!/bin/bash
# usage: bash run_all.sh [OUTDIR] [J]     all programs of symmetric.md, J processes at a time (default 4), about 5 minutes on 4 cores, 3 GB of memory at most.
# Needs bash 4.3, g++ with libquadmath, and Python 3 with numpy and python-flint.  Every stage writes OUTDIR/NAME.txt (output) and OUTDIR/NAME.rc (exit code).
# Last line "CLOSED: ..." and exit code 0 only if every stage gives the expected answer, the controls with planted errors are noticed,
# and the charts that were run are exactly those of expected_charts.txt; otherwise "NOT CLOSED: ..." and exit code 1.
V=$(cd "$(dirname "$0")" && pwd); O=${1:-$(mktemp -d)}; J=${2:-4}; mkdir -p "$O" && O=$(cd "$O" && pwd) || { echo "NOT CLOSED: no output directory"; exit 1; }
cd "$V" || { echo "NOT CLOSED"; exit 1; }; case $J in ''|*[!0-9]*|0) echo "NOT CLOSED: J must be a positive number"; exit 1;; esac
[ -z "$(ls -A "$O")" ] || { echo "NOT CLOSED: the output directory must be empty"; exit 1; }; export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1; T0=$SECONDS
NAMES=(); WANT=(); CODE=()
job(){ # name, text that must occur in the output, command: started as soon as fewer than J jobs run
  local n=$1; NAMES+=("$n"); WANT+=("$2"); CODE+=("${3}"); shift 3
  while [ "$(jobs -rp | wc -l)" -ge "$J" ]; do wait -n; done
  ( t=$SECONDS; CHARTS="$O/$n.charts" "$@" >"$O/$n.txt" 2>&1; r=$?; echo "$r $((SECONDS-t))" >"$O/$n.rc" ) & }
after(){ while [ ! -e "$O/$1.rc" ]; do sleep 1; done; shift; "$@"; }      # wait for a stage that was started earlier, then run the command
# ---- compile.  "wrong" is box.cpp with a planted error: a wrong sign in the distances between different rings
sed 's/im=add(mul(Y\[s\],X\[r\]),mul(X\[s\],Y\[r\]),-1)/im=add(mul(Y[s],X[r]),mul(X[s],Y[r]),1)/' box.cpp >"$O/wrong.cpp"
cmp -s box.cpp "$O/wrong.cpp" && { echo "NOT CLOSED: planted error not made"; exit 1; }
C="g++ -O3 -march=native"
job compile_box      "" 0 $C -o "$O/box" box.cpp
job compile_check    "" 0 $C -o "$O/check" check.cpp -lquadmath
job compile_tri      "" 0 $C -o "$O/tri" tri.cpp
job compile_two_2    "" 0 $C -o "$O/two_2" two_2.cpp
job compile_wrong    "" 0 g++ -O1 -o "$O/wrong" "$O/wrong.cpp"
wait
# ---- k = 5, long stages first
job k5_D             ": CLOSED" 0 python3 k5.py "$O/box" D "$O/LIST5"
for i in 0 1 2; do job k5_zero_$i ": CLOSED" 0 python3 k5.py "$O/box" zero $i 3; done
job check_box_7      " LEFT 0 " 0 "$O/check" box 5 7 3 1e-4 3 .04
job check_k5_B       "left 0," 0 "$O/check" k5 31 2e-3 2.3 .1 3
job tri_B            ", left 0" 0 "$O/tri" 2e-5 .1 .008 .015 B
job tri_A            ", left 0" 0 "$O/tri" 2e-5 .1 .01 .015 A
job k5_B             ": CLOSED" 0 python3 k5.py "$O/box" B
job k5_A             ": CLOSED" 0 python3 k5.py "$O/box" A
job cover5           "COVER TEST PASSED" 0 python3 cover5.py k5.py 60000
job k5_cover         ": CLOSED" 0 python3 k5.py "$O/box" cover
job check_k5_A       "LEFT 0, not closed 0" 0 "$O/check" axis5
job random5          "rainbow 5-set: 0" 0 "$O/check" rnd 5 5 300000 1 5
# ---- k >= 6
for k in 21 22; do job one_$k "rainbow" 0 python3 two.py $k; done
for k in {8..20}; do job two_$k " AS STATED" 0 python3 two.py $k; job two_2_$k " AS EXPECTED" 0 "$O/two_2" $k 1e-4; done
for k in 6 7 8 9 10; do job cover_$k "NOT COVERED 0 " 0 python3 cover.py charts.py $k 2000000 $k; job charts_$k ": CHARTS OK" 0 python3 charts.py "$O/box" 5 $k; done
for k in 8 9 10; do job check_box_$k " LEFT 0 " 0 "$O/check" box 5 $k 3 1e-4 3 .04; done
job check_box_6      "clusters 24 " 0 "$O/check" box 5 6 3 1e-5 3 .15 "$O/LIST6"
job examples         "EXAMPLES OK" 0 python3 examples.py
# ---- controls with planted errors: these programs must notice the error (exit code 1)
job bad_cover_1      "NOT COVERED [1-9]" 1 python3 cover.py charts.py 7 100000 1 C~B.y
job bad_cover_2      "NOT COVERED [1-9]" 1 python3 cover.py charts.py 7 100000 1 A,B,C.C~A.xx
sed 's/-1.5\*D,1.5\*D/-D,D/' charts.py >"$O/bad_charts.py"; job bad_range "NOT COVERED [1-9]" 1 python3 cover.py "$O/bad_charts.py" 7 1000000 1
job bad_sign         "AUDIT symbol" 1 python3 charts.py "$O/wrong" 5 8 .04 8 main
sed 's/for sg in (1,-1):/for sg in ((1,) if i==1 else (1,-1)):/' k5.py >"$O/bad_blow.py"; job bad_blow "COVER TEST FAILED" 1 python3 cover5.py "$O/bad_blow.py" 10000
sed "s/for m in ('','-'): yield from/for m in ('',): yield from/" k5.py >"$O/bad_tube.py"; job bad_tube "COVER TEST FAILED" 1 python3 cover5.py "$O/bad_tube.py" 10000
job good_triples     "rainbow 5-set: [1-9]" 0 "$O/check" rnd 5 5 20000 1 3
# ---- these use the lists written by k5_D and check_box_6
job check_k5_D       "not near a listed shape 0, listed shapes 56, not seen 0" 0 after k5_D "$O/check" k5 111 5e-5 2.3 .06 1 "$O/LIST5"
job tri_D            "not in list 0; listed 56, without a good triple 0" 0 after k5_D "$O/tri" 4e-6 .1 .008 .015 "$O/LIST5" 30
short(){ after k5_D sed 1d "$O/LIST5" >"$O/LIST5short"; "$O/check" k5 111 5e-5 2.3 .06 1 "$O/LIST5short"; }
job bad_list         "not near a listed shape [1-9]" 1 short
job glue_5           ": OK" 0 after k5_D python3 glue.py 5 "$O/LIST5"
job glue_6           ": OK" 0 after check_box_6 python3 glue.py 6 "$O/LIST6"
wait
# ---- results
open=; for i in "${!NAMES[@]}"; do n=${NAMES[$i]}; r=none; s=; [ -e "$O/$n.rc" ] && read -r r s <"$O/$n.rc"
  if [ "$r" = "${CODE[$i]}" ] && grep -q -e "${WANT[$i]}" "$O/$n.txt" || { [ "$r" = 0 ] && [ -z "${WANT[$i]}" ]; }; then
    case $n in bad_*) m="error noticed: ";; *) m=;; esac; echo "ok    $n ($s s): $m$(grep -m1 -e "${WANT[$i]}" "$O/$n.txt" | cut -c1-230)"
  else echo "FAIL  $n (exit code $r, expected ${CODE[$i]})"; tail -n 5 "$O/$n.txt" 2>/dev/null; open="$open $n"; fi; done
[ ${#NAMES[@]} = 74 ] || { echo "FAIL  number of stages ${#NAMES[@]}"; open="$open stages"; }
# ---- the charts that were run: names and boxes left, one line for every chart
LC_ALL=C sort "$O"/{charts_6,charts_7,charts_8,charts_9,charts_10,k5_A,k5_B,k5_D,k5_zero_0,k5_zero_1,k5_zero_2}.charts >"$O/charts_run.txt" 2>/dev/null; c=$(wc -l <"$O/charts_run.txt")
if cmp -s "$O/charts_run.txt" expected_charts.txt; then echo "ok    the charts run are the $c expected ones"; else echo "FAIL  the charts run ($c) are not the expected ones"; diff "$O/charts_run.txt" expected_charts.txt | head -n 5; open="$open charts"; fi
echo "time: $((SECONDS-T0)) s"
[ -z "$open" ] && { echo "CLOSED: a 5-free set with a rotation symmetry of order k >= 5 has at most 25 points"; exit 0; }
echo "NOT CLOSED:$open"; exit 1
