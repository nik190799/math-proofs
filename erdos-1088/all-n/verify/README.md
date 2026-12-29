# Programs for "Points in the plane with all distances different: bounds for f₂(n)"

    sh run_all.sh results

needs Python 3 with the package sympy and g++ with C++17, takes about four minutes with four processes and ends with `ALL CLOSED`. Most programs read files that earlier ones have written to the current folder; the programs in `seven/` check some of these only by counts, so use them on files freshly written by `run_all.sh`.

| file | what it checks |
|---|---|
| `examples/ring25.py` | the 25 points for n = 5, all 53,130 five-point subsets, in ℤ[ζ₁₂] |
| `examples/lattice.cpp` | the lattice sets of 37, 61, 84, 121 points for n = 6, 7, 8, 9 |
| `every-n/every_n.py`, `every-n/rec.cpp` | Theorem 3 for 5 ≤ n ≤ 1000 and the table for 6 ≤ n ≤ 12 |
| `five/line.cpp` | Lemma 10: all 5-free sets on a line that contain a good four-point set |
| `five/line2.py` | the same by a second program; with argument 4 also Lemma 9 |
| `five/line_bruteforce.py` | brute-force test of the list for integer sets up to span 18 |
| `five/off_line.py`, `five/off_line2.py` | Lemma 11, two programs |
| `seven/circle.py` | Lemma 12: at most 20 points on a circle |
| `seven/isolated.py`, `seven/seven_circ.cpp` | Lemma 13: {0,…,6} on a line |
| `seven/seven_types.py`, `seven/seven_join.py` | Lemma 14: the other sets of 7 points on a line |
| `seven/symmetric.py`, `seven/blow.py`, `seven/box.cpp`, `seven/lines.py`, `seven/lines205.txt` | Lemma 15: {0,±a,±b,±c} |
| `seven/test_places.py` | test of the output of `symmetric.py` at 273 integer ratios (`seven/test_ratios.txt`) |
| `five/models.cpp`, `five/models_count.cpp` | Lemma 17: the list of models, and a direct count |
| `five/lin.cpp` | the structures of kinds (B) and (C) |
| `five/verify.py`, `five/cert.json` | the certificate, in integers |

**Format of the certificate.** All numbers are integers; `lam`, `mu`, `L` and `nu` are scaled by 2^16. `L["k,t"]` belongs to the t-th type of the first
s = 2k points; its rows are the structures on s + e points and its columns the squares, both types and structures numbered in the order in which `models.cpp` meets
them. `nu` lists pairs (g, value), where g is a structure of kind (B) or (C), numbered in the order in which `lin.cpp` meets it. `t2_1000` = 272 and `t3_1000` = 359
are the two thresholds times 1000. `verify.py` and `off_line.py` accept only the lists that `models.cpp`, `lin.cpp` and `line.cpp` write, by their SHA-256 sums.
