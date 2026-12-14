# Verification package for "Jams of total at most 39: lower bounds on small and large palettes"

In this repository the note cited below as `proof.md` is the file `../proof-palettes.md`.

## How to run

    cd certificates
    python3 verify_all.py | tee verify_all.log

Requirements: Python 3.8 or later with numpy (tested with Python 3.11, numpy 2.x), and gcc (the two C programs
are compiled by the script into /tmp). No LP or SAT solver and no network access are needed.

Runtime: about 35 seconds on one core of a current x86-64 machine (class lists and one-sided laws about 5 s,
Theorem 1 4 s, Theorem 2 11–13 s, Theorems 3 and 4 about 15 s). Peak memory about 600 MB (the 2^22 paintings of
Theorem 2).

The last lines of the output are

    Theorem 1 (palette <= 11: total >= 40): CERTIFIED
    Theorem 2 (palette 22: total >= 40; palettes 20, 21: totals >= 35, 37): CERTIFIED
    Theorem 3 (palette 12: total >= 36): CERTIFIED
    Theorem 4 (palette 13: total >= 35): CERTIFIED
    ALL THEOREMS CERTIFIED  [total ...s]

`verify_all.log` is the output of a complete run.

## What is checked (labels as in proof.md, Section 9)

| label | claim | code |
|---|---|---|
| C1 | class lists of systems of t distinct triples on u = 10 (t <= 6), 11, 12 (t <= 5) points are complete and irredundant (orbit sums, non-isomorphism) | `lib.check_class_list` |
| C2 | one stored law per class; validity and exact value; level values g_u(0) | `cells.onesided_values`, `cells.level_value` |
| C3 | Theorem 1: low types at total 39 on 11 colours, branch and bound of the valid-5-set lemma, no degree profile | `part11.py` |
| C4 | Theorem 2: root orbits, exact cover enumeration of the completions of the frame, blocking sets | `part22.py`, `dlx_cover.c` |
| C5 | Theorem 3: cell (12, 35) | `cells.verify_cell`, `enum_stars.c`, `data/stars` |
| C6 | Theorem 4: cell (13, 34) | same |
| — | (remark) the two jams of total 40 are jams | `verify_all.sharpness` |

All values are exact: laws have positive integer weights, and every probability bound is the Fraction W/M with
W the total weight and M the largest weight of sets missing, or containing, a 4-set. numpy is used only on
int64 arrays, with an assertion that weights are below 2^40 and supports below 2^20 sets, so no sum overflows.

## Files

* `verify_all.py` — entry point.
* `lib.py` — class-list checks, exact evaluation of laws, type conditions (K1, level law), the enumerator wrapper.
* `cells.py` — one-sided tables and the cells (12, 35), (13, 34).
* `part11.py` — palette 11 at total 39.
* `part22.py` — palette 22 at total 39.
* `enum_stars.c` — enumerates all labelled systems B of s distinct triples of U = {0..u-1} such that A ∪ B covers
  U and bad_k(A, B) >= need_k for every k with need_k > 0 (input on stdin: `u s nA`, the nA triples of A, need_1..
  need_{u-1}, `1 0`). Output: one line of triple indices (lexicographic order of the 3-subsets) per system, then
  `COUNT n`.
* `dlx_cover.c` — exact cover (dancing links) of the 162 pairs of Section 5 by the 1769 admissible 4-sets;
  arguments `2 0 0 OUTFILE ROOTMASKS...` write every completion that contains the given root lists (hexadecimal
  20-bit masks) as one line of 39 hexadecimal 22-bit masks.
* `data/classes.json` — `{u: {t: [system, ...]}}`, a system being a list of triples (lists of 3 point indices).
* `data/os_u10.*`, `data/os_u11.*`, `data/os_u12.*` — one-sided laws, one per class.
* `data/stars.*` — laws for the 1329 labelled stars that survive the valid-k-set lemma in the cells (12, 35) and
  (13, 34).

Law files come in pairs `NAME.npz` and `NAME.json.gz`. The npz file holds three int64 arrays: `z` (the support
sets, as bit masks over U), `w` (their weights) and `off` (offsets: law i is `z[off[i]:off[i+1]]`,
`w[off[i]:off[i+1]]`). The json file is the list of descriptors, one per law: `{"u", "t", "i"}` for the law of
class i of t triples on u points (the class list of `classes.json`), plus `"B"` (the right tails, a list of
triples) for a star law, whose left tails are that class representative.

`SHA256SUMS` lists the hashes of all files of the package (`sha256sum -c SHA256SUMS` from this directory).
