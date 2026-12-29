# Programs for "Points in the plane with all distances different: bounds for f₂(n)"

    sh run_all.sh results

needs Python 3 with the package sympy and g++ with C++17, uses at most four processes, takes about six minutes on four cores that are partly busy, with 11 minutes of computing in all, and ends with `ALL CLOSED` only if every one of the 48 parts closes; otherwise it names the parts that failed and ends with exit code 1. Most programs read files that earlier ones have written to the current folder. The programs for n = 5 accept only the files that the earlier programs write, by their SHA-256 sums, or compare them with a second list or count.

| file | what it checks |
|---|---|
| `examples/ring25.py` | the 25 points for n = 5, all 53,130 five-point subsets, in ℤ[ζ₁₂] |
| `examples/lattice.cpp` | the lattice sets of 37, 61, 84, 121 points for n = 6, 7, 8, 9 |
| `every-n/every_n.py`, `every-n/rec.cpp` | Theorem 3 for 5 ≤ n ≤ 1000 and the table for 6 ≤ n ≤ 12 |
| `five/line.cpp` | Lemma 10: all 5-free sets on a line that contain a good four-point set |
| `five/line2.py` | the same by a second program; with argument 4 also Lemma 9 |
| `five/line_bruteforce.py` | brute-force test of the list for integer sets up to span 18 |
| `five/off_line.py`, `five/off_line2.py` | Lemma 11, two programs |
| `seven/isolated.py`, `seven/seven_circ.cpp` | Lemma 13: {0,…,6} on a line |
| `seven/seven_types.py`, `seven/seven_join.py` | Lemma 14: the other sets of 7 points on a line |
| `seven/symmetric.py`, `seven/blow.py`, `seven/box.cpp`, `seven/charts.txt` | Lemma 15 (b): {0,±a,±b,±c} |
| `seven/lines.py`, `seven/lines205.txt` | Lemma 15 (a): the 254 lines of ratios |
| `seven/irrational.py` | Lemmas 14 and 15: exact number of places at the irrational ratios where the count of `seven_types.py` or `lines.py` is too large |
| `seven/sha256.h` | SHA-256 of a file, for the two C++ programs |
| `seven/test_places.py` | test of the output of `symmetric.py` at 273 integer ratios (`seven/test_ratios.txt`) |
| `seven/test_charts.py` | exact test of the 24 charts that `blow.py` writes |
| `five/models.cpp`, `five/models_count.cpp` | Lemma 21: the list of models, and a direct count |
| `five/certificate.py`, `five/cert.json` | the certificate, in integers: 4.8703·i + 4.0025·d ≥ 1 |
| `five/final_inequality.py` | the end of the proof, in fractions: 4.8703·i + 4.0025·d < 1 for N = 167 |
| `five/test_counts.py` | test of Lemmas 16 to 19 on 27 sets; prints how often each case occurred and fails if one does not occur |
| `five/test_halves.py` | test of Lemmas 19, 20, 22 and of the formulas (5) and (6), in the same way |

**Format of the certificate.** All numbers are integers; `lam`, `mu` and `L` are scaled by 2^16. `L["k,t"]` belongs to the t-th type of the first s = 2k points; its rows are the structures on s + e points and its columns the squares, both types and structures numbered in the order in which `models.cpp` meets them.

**Format of `charts.txt`.** One row for the triangle 0 < a < b < 1 and one for each chart: file, range of r, range of m (for the first row the ranges of a and b), SHA-256 of the file.
