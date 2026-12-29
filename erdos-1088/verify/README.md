# Programs for the proof that any 13 points contain four with six different distances

`sh run_all.sh [processes] [folder]` does everything and ends with the line `ALL CLOSED: no set of 13 points`. It takes about 35 hours of CPU time.
It needs Singular (set the variable `SINGULAR` if it is not in the path), Python 3 with python-flint, and g++. It can be interrupted and started again.

| program | claim | what it does |
|---|---|---|
| `fives.py` | C1, Lemma 2 | lists the 1,150 patterns of five points and decides exactly that 284 are not realised; must end with 866 |
| `sixes.cpp` | C1, Lemma 3 | lists the 561,432 patterns of six points; `join.py` checks the numbers of the four parts |
| `core.py` | C2 | the exact decision for one pattern (Section 4) |
| `judge.py`, `shapes.py`, `grow.cpp` | C2, C3 | computes every verdict of `data/verdicts.txt.xz` again, extends every real shape (Section 5), stops at the first difference |
| `sevens.py`, `stab.py` | C4 | the positions closed with patterns of seven points (Section 7) |
| `search.cpp` | C4 | the search (Section 6) |
| `join.py` | all | checks that every pattern has a verdict, every rigid pattern was extended, every allowed pattern is in the list, and every position of the list is closed |

`data/verdicts.txt.xz`: pattern, verdict (E: no solution of the exact pattern, Z: finitely many, P: undecided), number of real shapes, method and pair e₀ with which it is computed.
A line Z with 0 real shapes counts as *empty*. For P nothing is claimed, so P is not computed again.
`data/order.txt`: the list L in the order used. `data/sevens.txt`: the positions left to `sevens.py`.

A pattern is written as a word: the letters are the colours of the pairs 12, 13, 23, 14, 24, 34, 15, … in this order.

**What can go wrong and is caught.** `core.py` accepts an answer of Singular only with an end mark that carries the number of components, printed by the same command line, and without error or restart text.
Result files of the search start with the number of points and check sums of the list and its order; `join.py` refuses files made with another list or number of points, missing pieces, and counts that do not agree.
