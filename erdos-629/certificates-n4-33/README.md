# Certificates for n(4) >= 33 (no jam of total 32; palettes n = 13..19)

This folder holds every law (certificate) used in `../proof-n4-33.md`, Sections 6–12, the check scripts, and one driver.
Nothing outside this folder is read.

## Run

    python3 verify_all.py              # all seven palettes: about 18 minutes on 4 cores, < 4 GB RAM
    python3 verify_all.py 16           # one palette (or several: 13 14 15 19)
    python3 verify_all.py --combine A.log B.log ...    # concatenate logs of palette-group runs, certify their union

Needs Python >= 3.9 and numpy (no LP solver, no nauty). The driver runs the check scripts listed below (at most
4 cores at a time), prints their complete output in a fixed order, and requires for each script exit status 0, its
success line, and no occurrence of FAILED / DISAGREES / MISMATCH / Traceback. It ends with one line per palette and,
if all seven pass, `ALL PALETTES CERTIFIED`.

`verify_all.log` was produced when the bundle was assembled, in four runs (palettes 13, 14, 15, 19; 16; 17; 18;
files `verify_all_n*.log`, 51 + 395 + 270 + 357 s, about 18 minutes in total) joined by `--combine`; its last line is `ALL PALETTES CERTIFIED`.
`SHA256SUMS` lists every file (`sha256sum -c SHA256SUMS`).

## Layout and check scripts

| palette | script (working dir) | what it checks | success line |
|---|---|---|---|
| 13 | n13/check_n13.py | 83 x-blue laws, (32-d) P_a < 1 | PALETTE n=13: CERTIFIED |
| 14 | n14/check_n14.py | x-blue laws; x-bit laws (5,2), (6,2), (6,3); the K4 data of Lemma 7.1 | PALETTE n=14: CERTIFIED |
| 15 | n15/check_n15.py | P_0..P_6, x-bit laws, structure-free laws, extension laws (16 cells) | PALETTE n=15: CERTIFIED |
| 16 | n16/caseA/check_two5.py | two colours of degree 5 at N_out = 23 | ...: CERTIFIED |
| 16 | n16/tables/sided16.py | sided one-star tables (k <= 5), two-star fixed-bit kinds, setup coverage of cases (A), (B) | ALL CHECKS PASSED |
| 16 | n16/k1k2/check_k1k2.py | kinds K1 = 3M3N@(9,9) (36213 classes), K2 = 2M4N@(10,8) (54063) | ALL CHECKS PASSED |
| 16 | n16/cells/check_cells.py | re-check of the tables, 1039 extension cells, profile enumeration (Section 9.4) | CASE SPLIT: ... |
| 16 | n16/type954/check_type954.py | type (9;5,4) at e = 1: mixed laws on the pruned base tree | ALL CHECKS PASSED |
| 17 | n17/check_mstar.py | Lemma M* kinds | Lemma M* kinds: CERTIFIED |
| 17 | n17/check_mstar.py H | Lemma H* meet tables k = 4, 5, 6 | ... CERTIFIED |
| 17 | n17/check_gamma.py | case (gamma): K1, K2, K3, free-bit extension classes, m = 3 kinds at 23 | Case (gamma) kinds: CERTIFIED |
| 17 | n17/check_alpha.py | case (alpha): kinds and sided tables, enumeration of all cells, data of Lemma 10.4 | Case (alpha): CERTIFIED |
| 18 | n18/caseA/check_caseA.py | k_6 >= 2: 129 type I + 12 type II cell laws | ... N <= 32: CERTIFIED |
| 18 | n18/caseB/check_caseB.py M2, H | k_6 <= 1: kinds M2 (3381), H (36262) | ... N_out=19: CERTIFIED |
| 19 | n19/check_n19.py | 30 two-star class laws at N_out = 21 | PALETTE n=19: CERTIFIED |

Shared code: `lib/core32.py` (the verifier library of the companion proof of n(4) >= 32: Burnside star censuses,
enumeration of distinct-triple systems and meet matrices, the exact group-law and two-star checkers),
`lib/census18.py` (canonical census of systems of triples in several families, by column-by-column canonical
extension). Module files next to the scripts: `n15/extverify.py`, `n15/ext15.py`, `n16/cells/ext16.py`,
`n16/type954/mix16.py`, `n16/type954/tree.py`, `n17/gl15.py`, `n17/ext.py`, `n18/caseB/grouplaw.py`.

## Conventions

T = set of red colours; a left list fails iff it misses T; a right list fails iff it lies inside T. U = palette
minus the chosen colour(s), Z = T ∩ U. p_out = max over 4-sets S ⊆ U of Pr[S ∩ Z = ∅], p_in = max Pr[S ⊆ Z],
p = max(p_out, p_in); m3, c3 as in proof.md Lemma 5.4. A *type* of a point is the bit mask of the system members
(tails, triples, pairs) through it; a class is stored as the sorted tuple of the non-zero types of its points.

## Formats

- **Group law (json; n13, n14, n15).** `sizes`, `masks`: the points of U are split into consecutive groups;
  `masks[i]` is the set of tails (bit j = tail j; left tails first) through group i (0 = in none). A row `[s, w]`
  (x blue) or `[[b] + s, w]` (b = 1 iff x is red) has probability w/D and chooses an independent uniform
  s_i-subset of each group. Fields `q` (= n), `k` (x blue, k left tails) or `d`, `a` (x-bit).
  Files: `n13/laws_q13.json`, `n14/laws_q14.json`, `n15/laws1_q15.json` (k <= 4); `n15/blue_k5.json`,
  `n15/blue_k6.json` (k = 5, 6); `n14/bit_d5_a2.json`, `n14/bit_d6_a2.json`, `n14/bit_d6_a3.json`,
  `n15/bit_d5_a1.json`, `n15/bitlaws_q15_d5_a2.json`, `n15/bit_d6_a2.json`, `n15/bitlaws_q15_d6_a3.json` (x-bit).
- **Extension law (json; n15).** A group law on a base of k left tails (`base` = its types); rows with b = 0 must
  meet every base tail. Files `n15/ext_14_7.json`, `ext_16_8.json`, `ext_18_9.json` (k = 6), `ext5_20_10.json` (k = 5);
  the pool also contains the k = 6 x-blue laws. The cells and bases are listed in check_n15.py.
- **Structure-free law (json; n15/generic_laws.json).** Key `"d,a"`; `lam` = 30 rationals [num, den]: probability
  of (b, j) for b = 0, 1 and j = 0..14 (x red iff b = 1, Z a uniform j-subset of U); `E` = the exact bound.
- **Sided one-star tables (json; n16/tables/certs/star_U15_k*.json).** `splits` = list of (L_o, R_o); per class
  `types`, `masks`, `sizes` and one law per split (`rows` = [s, w], x blue).
- **Two-star fixed-bit kinds (json; n16/tables/certs/kind_aMbN_Lo_Ro.json; n16/k1k2/laws/K*/c*.json.gz).** Per
  class: `types` (bits 0..a-1 = hit triples M, bits a..a+b-1 = not-inside triples N), `masks`, `sizes`, `rows`
  = [s, w] (weight w per row: Z uniform among the sets with the occupancy vector s).
- **Extension cells (json.gz; n16/cells/certs/cell_e*_d*_l*_r*.json.gz).** `e, d, l, r, swap, kL, kR, args`
  (= (l, r, L_o, R_o) after the side exchange if `swap`), `laws` (one per base class: `types`, `masks`, `sizes`,
  rows [b, s..., w]).
- **Tree laws (json.gz; n16/type954/certs/level*.json.gz).** `k` = number of left tails; `laws`: per system
  `types` (bits 0..k-1 left tails, k..k+3 right tails), `masks`, `sizes`, rows [b, s..., w]. The key `bad` is not
  read; the verifier recomputes the uncertified systems.
- **Fixed-bit kinds (json.gz; n17/laws_*.json.gz, n18/caseB/laws_*.json.gz).** For each kind a list of classes
  `{types, law}`; `law` = list of [occupancy vector over the point groups of the class, integer mass]; the mass is
  given to EVERY set Z with that occupancy vector. n17: keys `h_nc` (M*, H*: `0_4`, `0_5`, `0_6`), `2_3_e2`,
  `2_2_e1`, `1_3_e1` and `ext` (free-bit extension classes), `B` (`t_q_Lo_Ro`), `Ms` (`1_4_9_12`), `M14_20`.
- **Two-star class laws (text; n16/caseA/tslaws/, n19/laws/).** As in the companion bundle: first line the meet
  pattern; other lines a class key and an integer weight; the class is the set of all valid Z with that key.
- **Cell laws (text; n18/caseA/laws/).** Header `CELL <I|II> <flat matrix> <cell sizes>`; each line `z mass`: every
  Z whose occupancy vector over the cells (shared pair(s), then the non-empty P_i ∩ Q_j row by row) is z gets mass.

Arithmetic: Python integers and Fractions; numpy int64 only for sums of non-negative integers with an asserted
bound below 2^62, and for bit operations and counting.
