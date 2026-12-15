# Ancillary files

These are the programs and data used for the computations in the paper. The names match the paper's
"Ancillary files" table. Every program is a single C, C++ or Python 3 file. Python needs only the standard library,
except for the few files marked "numpy" or "sympy". Where a certificate checker exists, the search programs
themselves do not need to be trusted.

`MANIFEST.txt` lists the MD5 and SHA-256 of every file. `CHECKSUMS-NOTE.txt` explains why the checksums of
`programB.cpp` and `programC.cpp` differ from the ones printed in the paper: only comment lines changed.

## Layout

| path | paper name | content |
|---|---|---|
| `programA/` | Program A | exhaustive search in the PC model. There is one engine per thin-strip cell, each with its own result checker (see below) |
| `programB.cpp` | Program B | exhaustive search in the quotient model Q on the label universe of a cell (class strings 123, 23, 236); also runs the PC model |
| `programC.cpp`, `programC64.cpp` | Program C | exhaustive search in Q with all labels free (cell C1, exceptional odd n). `programC64.cpp` is the 64-bit variant |
| `programD.cpp`, `programD_odd.cpp` | Program D | real-profile enumerator that writes certificates (cell C1; exceptional odd n) |
| `programE.cpp` | Program E | real profiles against Q, r = 23..30 (Section 6.3) |
| `programF.cpp` | Program F | TS1 certificate emitter (untrusted) |
| `ts1search.cpp` | | certificate-free TS1 search |
| `checker.py`, `checker_alt.py` | TS1 checkers | two independent checkers of the TS1 certificates |
| `cert_check.py` | the certificate checker | checks the FIN, SMALL, H3 and coset-pair certificates |
| `cert_check_real.py` | | the certificate checker for the real-profile runs (Program D) |
| `qcheck/` | Q checkers | result and certificate checkers for Programs B and C, and an independent reference for the cover routines |
| `enumerators/` | enumerators | the enumerators of FIN, SMALL, H3, coset pairs and n = 26, 28, the brute-force validators, and the cover program |
| `tables/` | tables | PX, relation tables, Proposition U, clique enumerations, and the exact tables of the hand-proved leaves |
| `certificates/` | certificates | all certificates and result lines (see below) |
| `lean/H4.lean` ... `lean/H11.lean` | Lean | the Lean 4 files |

### programA/

| file | cells |
|---|---|
| `pc_c2_c3_c13.cpp` | C2, C3, C13 (exact cover at the upper-bound vector of every no-BCP pattern) |
| `pc_c4_c8.cpp`, `pc_c4_c8_big.cpp` | C4 to C8 (label classes ±jθ). `_big` has larger arrays for large n |
| `pc_c4_c8_uncapped.cpp` | the C4 to C8 engine with the extra environment switch `LIFTUNCAP` (no cap on the arcs of lifted labels) |
| `pc_c9.c` | C9 (Q4 family A = (n+e)/4) |
| `pc_c10_c15.c`, `pc_c10_c15_h.c` | C10, C11, C12, C14, C15 (`_h`: helpers arbitrary) |
| `pc_odd_3n.cpp`, `pc_even.cpp` | reach-pattern engines for the core (odd n with 3 dividing n, and even n) |
| `pc_e3_even.c` | E3-even (6 divides n, m <= 1) |
| `pc_even_core.c` | even untwisted core |
| `chk_c2_c3_c13.py`, `chk_c4_c8.py`, `chk_c9_cert.py`, `chk_c10_c15.py`, `chk_c10_c15_h.py` | result checkers for the engine outputs. Each one reads an output file: `python3 chk_X.py engine_output.txt` |

The command-line arguments of each engine are given in its header comment. Environment switches such as
`CAP3`, `NOHELP` and `CERT` are documented there too.

### qcheck/

`chk_programB.py` checks Program B certificate lines (written when the environment variable `CERT=file` is set).
`brutedom_programB.py` (numpy) is a brute-force domination check against a Program B dump (`DUMP=file`).
`chk_programC.py` checks Program C leaf certificates (`CERT=file`). `kill_programC.py` recomputes the pair-kill list.
`run_programC.sh` is the batch driver. `ref_cover.py` (numpy) is an independent reference implementation of the cover routines.

### enumerators/

* `fin/` (`enum.cpp`, `enumA.cpp`, `brute.cpp`) and `fin_cert/` (`enum.c`, `cert.c`, `brute.c`, `graph.h`): the FIN
  enumerations r <= 18 and their certificates. The two folders are independent implementations.
* `small/` (`enumc.c`, `graph.h`) and `cover.cpp`: SMALL and H3 profiles, and the cover program that writes the witnesses.
* `coset/` (`enumx.c`, `pairkill.cpp`, `cover.cpp`, `graph.h`): coset pairs. `cover.cpp` here has wider arrays.
* `even_26_28/` (`s139.cpp`, which includes `cx_base.cpp`): n = 26, 28.
* `profiles_bruteforce.py` (it uses `ts1_rules.py`): all profiles for r <= 7, by brute force.

### tables/

`px/` holds the exact pair counts (`pairk2.c`; see also `hand_leaves_OE_E2/k2.c`). The other folders are:
`relations/` (relation tables), `propU/` (Proposition U, with its certificate files `certs.txt.gz` and `refcerts.txt`),
`classify/` (the leaf classifier), `cliques/` (compatible label sets, Section 5.3) and `appD/` (Appendix D thresholds).
`val.py` cross-checks the real-profile runs against the FIN lists. `sharpness.py` gives the lower-bound examples.
The `hand_leaves_*` folders hold the exact tables of the hand-proved leaves:
* `hand_leaves_K_S_L1_GP_R/`: K, S, L1, S2L, GP, GP2, A(ii) and Prop. R (`qpoly*.py` needs sympy)
* `hand_leaves_Hprime/`: H′
* `hand_leaves_H_TW_O/`: H, TW and Theorem O
* `hand_leaves_OE_E2/`: Theorem OE and E2
* `hand_leaves_OE_V2/`: OE leaves and the V2 helper

Some scripts in these folders import or read a sibling file, so run them from inside their folder.

## Building

The flags below were the ones used for the computations (gcc/g++ 13, x86-64 Linux):

    g++ -O2 -o programB programB.cpp                       # likewise programC, programC64, programD, programD_odd,
                                                           # programE, programF and every other .cpp file
    g++ -O2 -march=native -o ts1search ts1search.cpp
    gcc -O2 -o pc_c9 pc_c9.c -lm                           # every .c file (-lm is needed by some of them)
    cd enumerators/even_26_28 && g++ -O2 -o s139 s139.cpp  # includes cx_base.cpp from the same folder

## Running the checks (examples with expected output)

TS1 certificates (`certificates/ts1/`, with r = 6..15). Large files are gzipped, so decompress them first. Their SHA-256
values (of the uncompressed files) are listed in Appendix A.8.

    python3 checker.py 8 certificates/ts1/cert_8.txt       # last line: TS1(8) VERIFIED
    python3 checker_alt.py 8 certificates/ts1/cert_8.txt   # ... certificate verified ... ; TS1(8) HOLDS
    ./programF 8 | sha256sum                               # 2468cd54...  (the emitter reproduces the file byte for byte)
    ./ts1search 8 dfs                                      # ... run-free&1-bad: 0 ; TS1(8) HOLDS

FIN (`certificates/fin/`). `M<r>.txt.gz` is the list of minimal connected case-L profiles. `cert_*.txt.gz` has lines
of the form `margin top [EX+] status witness | profile`. Drop the leading margin and the `EX+` flag, then run the checker:

    zcat certificates/fin/M10.txt.gz > m10.txt
    zcat certificates/fin/cert_exact_r10.txt.gz | sed -E 's/^-?[0-9]+ //; s/ EX\+//' > c10.txt
    python3 cert_check.py 10 m10.txt c10.txt
    # r=10 T-1=45 profiles=1909 certified=1909 missing=0 bad=0 max_top=41 margin=4 ...

SMALL and H3 (`certificates/small/`, `certificates/h3/`). These have lines `top status witness | profile`. The profile
list is the right-hand side of the lines, or for H3 the full list `h3_list_full.txt.gz`:

    zcat certificates/small/core_cert_19.txt.gz > c19.txt; cut -d'|' -f2 c19.txt | sed 's/^ *//' > p19.txt
    python3 cert_check.py 19 p19.txt c19.txt
    # r=19 T-1=144 profiles=4026 certified=4026 missing=0 bad=0 max_top=127 margin=17 worst=7:7 8:6 14:6 15:1

Coset pairs (`certificates/coset/`). `coset_certs.tar.gz` holds `p<r>.txt` (profiles), `c<r>.txt` (witnesses) and
`ch<r>.log` (checker output). `coset_kills.tar.gz` holds the pair-kill witnesses `k<r>.txt`. Check each with
`python3 cert_check.py r p<r>.txt c<r>.txt`; the expected result is `missing=0 bad=0`.

Real-profile runs (`certificates/real/`, Program D). The archives hold `c<r>_<n>.cert/.fail/.kill` and
`run/r<r>_n<n>_c<k>.*`. Check with `python3 cert_check_real.py r file.cert`; the expected result is `bad 0`. Example:

    ./programD 19 16 1 out19_16            # r=19 n=16 kills=70/153 ... minimal_certified=941 failed=0 bad=0
    python3 cert_check_real.py 19 out19_16.cert                 # ... r 19 T 145 ok 941 bad 0

Program B and Program C (the quotient model):

    ./programB 40 1 123 1 -1 0 0
    # last line: RES n=40 m=1 r=41 TGT=614 model=Q J=123 ... FAIL=0 minMarginQuick=0 ...
    ./programC 26 23
    # r=26 n=23 m=3 TGT=257 labels=25 kills=227/300 ... FAIL=0 ...

`certificates/quotient/quotient_results.tar.gz` holds the result files of all quotient-model runs, one file per
(n, m, J), in 12 batches:

| batch | n | class string J |
|---|---|---|
| batch01 to batch04 | 22..173 | 123 |
| batch05 | 187..279 | 23 |
| batch06, batch08, batch10 | 174..197 | 123 |
| batch07, batch12 | 89..119 | 236 |
| batch09, batch11 | 121..301 | 23, 236 |

Each `RES` line reports `FAIL=0`. `programC64_exceptional_odd.txt` holds the Program C (64-bit) result lines for
the exceptional odd n.

Lean: `lean lean/H4.lean` and so on (Lean 4, no Mathlib). The expected output is the single line
`'erdos336_hR' depends on axioms: [propext, Classical.choice, Quot.sound]`.

## Sizes

No file is over 50 MB, so nothing is split. The largest are `certificates/fin/cert_r18_stop16.txt.gz` (20 MB)
and `cert_r18_stop12.txt.gz` (19 MB). Read the `.gz` files with `zcat` and unpack the `.tar.gz` archives with `tar xzf`.
