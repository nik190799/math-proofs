# Programs for "Points in the plane with all distances different: bounds for f₂(n)"

    sh run_all.sh results

needs Python 3 with the package sympy and g++ with C++17 (with `__float128`), uses at most four processes, takes about 23 minutes on four cores, with 82 minutes of computing in all, and ends with `ALL CLOSED` and exit code 0 only if every one of the 130 parts closes; otherwise it names the parts that failed and ends with exit code 1. With a second argument only one group of parts is run: `sh run_all.sh results five` (everything but the groups that follow), `seven` (Section 5.2), `six` (Section 5.3 without Lemma S9) or `gaps` (Lemma S9). Such a run ends with `closed: the K parts of the group NAME` and exit code 0. The folder for results must be new or empty. Each part writes its output to `NAME.log`, whose last line begins with `CLOSED` if it closes. Most programs read files that earlier ones have written to the current folder. They accept only the expected files, by their SHA-256 sums, or compare them with a fixed count. The parts of the long stage do not depend on each other.

| file | what it checks |
|---|---|
| `examples/ring25.py` | the 25 points for n = 5, all 53,130 five-point subsets, in ℤ[ζ₁₂] |
| `examples/lattice.cpp` | the lattice sets of 37, 61, 84, 121 points for n = 6, 7, 8, 9 |
| `every-n/every_n.py`, `every-n/rec.cpp` | Theorem 3 for 5 ≤ n ≤ 1000 and the table for 6 ≤ n ≤ 12 |
| `five/line.cpp` | Lemma 10: all 5-free sets on a line that contain a good four-point set |
| `five/line2.py` | the same by a second program; with argument 4 also Lemma 9 |
| `five/line_bruteforce.py` | brute-force test of the list for integer sets up to span 18 |
| `five/off_line.py`, `five/off_line2.py` | Lemma 11, two programs |
| `five/circle.py` | Lemma 12: at most 20 points on a circle |
| `seven/isolated.py`, `seven/seven_circ.cpp` | Lemma 13: {0,…,6} on a line |
| `seven/seven_types.py`, `seven/seven_join.py` | Lemma 14: the other sets of 7 points on a line |
| `seven/symmetric.py`, `seven/blow.py`, `seven/box.cpp`, `seven/charts.txt` | Lemma 15 (b): {0,±a,±b,±c} |
| `seven/lines.py`, `seven/lines205.txt` | Lemma 15 (a): the 254 lines of ratios |
| `seven/irrational.py` | Lemmas 14 and 15: exact number of places at the irrational ratios where the count of `seven_types.py` or `lines.py` is too large |
| `seven/sha256.h` | SHA-256 of a file, for the C++ programs |
| `seven/test_places.py` | test of the output of `symmetric.py` at 273 integer ratios (`seven/test_ratios.txt`) |
| `seven/test_charts.py` | exact test of the 24 charts that `blow.py` writes |
| `six/types_six.py` | Lemma S1: the list of six-point sets on a line |
| `six/types_second.py`, `six/test_types.py` | the same list by a second program; test for sets of integers up to span 24 |
| `six/exact.h`, `six/sets.cpp` | Lemma S3: the sets of integers, exact arithmetic |
| `six/sets_second.py` | Lemma S3 by a second program |
| `six/one_ratio.cpp` | Lemma S4: the types with one free ratio, uses `exact.h` |
| `six/two_ratios.py` | Lemma S5: places, items and polynomials for the types with two free ratios |
| `six/centres.txt`, `six/centres.py` | Lemma S5: the 507 irrational centres, their check, and their residues modulo 12 primes |
| `six/blow_up.cpp` | Lemma S5: boxes and blow-ups |
| `six/special_ratios.cpp` | Lemma S5: the ratios at the centres |
| `six/interval.h` | interval arithmetic and the bound of Lemma S6 |
| `six/curves_input.py`, `six/curves.cpp` | Lemma S7: the 18 sets with many common curves |
| `six/test_arcs.py` | test of parts (d) and (f) of the proof of Lemma S7 |
| `equal-gaps/plane.cpp` | Lemma S9, Step 1: the open places |
| `equal-gaps/linear.h`, `equal-gaps/solver.h`, `equal-gaps/near.cpp` | Lemma S9, Steps 2 and 3 |
| `equal-gaps/near_second.cpp` | Step 2 by a second program |
| `equal-gaps/vertical.cpp`, `equal-gaps/vertical_second.py` | Step 4, two programs |
| `equal-gaps/far_solver.h`, `equal-gaps/far.cpp`, `equal-gaps/horizontal.py` | Step 5 |
| `equal-gaps/sampler.h`, `equal-gaps/test_solver.cpp`, `equal-gaps/test_far.cpp`, `equal-gaps/test_planted.cpp` | tests of the two solvers on configurations found numerically; they print the numbers of cases and fail if there are too few |
| `five/models.cpp`, `five/models_count.cpp` | Lemma 21: the list of models, and a direct count |
| `five/certificate.py`, `five/cert.json` | the certificate, in integers: 4.8703·i + 4.0025·d ≥ 1 |
| `five/final_inequality.py` | the end of the proof, in fractions: Lemma 23 and 4.8703·i + 4.0025·d < 1 for N = 159 |
| `five/test_counts.py` | test of Lemmas 16 to 19 on 27 sets; prints how often each case occurred and fails if one does not occur |
| `five/test_halves.py` | test of Lemmas 19, 20, 22 and of the formulas (5) and (6), in the same way |

**Format of the certificate.** All numbers are integers; `lam`, `mu` and `L` are scaled by 2^16. `L["k,t"]` belongs to the t-th type of the first s = 2k points; its rows are the structures on s + e points and its columns the squares, both types and structures numbered in the order in which `models.cpp` meets them.

**Format of `charts.txt`.** One row for the triangle 0 < a < b < 1 and one for each chart: file, range of r, range of m (for the first row the ranges of a and b), SHA-256 of the file.
