# Certificates for n(4) >= 32 (palettes n = 13..19)

This folder holds every law (certificate) used in `../proof-n4-32.md`, sections 5–11, and one exact verifier.

## Run

    python3 verify_all.py        # 4 processes (default); about 1–2 minutes, < 2 GB RAM
    python3 verify_all.py 1      # single process, about 4 minutes

Needs Python >= 3.9 and numpy. The script reads the files next to it, prints one line per cell, one summary line
per palette (`PALETTE n=..: CERTIFIED ...`) and, if everything passes, the last line `ALL PALETTES CERTIFIED`
(exit status 0). Any failed check raises an assertion or prints `FAIL` / `NOT CERTIFIED`.
`verify_all.log` is the output of the run made when the bundle was assembled. `SHA256SUMS` lists every file
(`sha256sum -c SHA256SUMS`).

## What the verifier does

Conventions: T = set of red colours; a left list fails iff it misses T; a right list fails iff it lies inside T.

1. **Censuses are regenerated, not read.** Star classes (multisets of point types, every tail used 3 times) are
   counted by Burnside's lemma under S_a x S_(d-a); classes of k <= 4 distinct triples by direct enumeration;
   meet matrices by full enumeration and orbit marking. Each law is reduced to a canonical form; the number of
   distinct canonical forms must equal the census count (so every class has exactly one law).
2. **Every law is checked from the definition**: weights positive, total mass exact, and no protected list
   fails on any painting of positive mass.
3. **p is computed exactly** as the maximum, over all 4-subsets S of the unprotected colours, of Pr[S inside T]
   and Pr[S misses T]; the test `N_out * p < 1` is an integer comparison.
4. The worst law of each large family is recomputed by a separate pure-Python routine (sets and integers only).

Arithmetic: Python integers / Fractions. numpy int64 is used only for sums of non-negative integers whose total
is asserted to be below 2^62, and for bit operations and counting.

## Files

| palette | file(s) | format | laws |
|---|---|---|---|
| 13 | n13/laws_q13.json | group laws, x blue | 83 |
| 14 | n14/laws_q14.json; n14/laws_q14_d5_bit.json | group laws, x blue; group laws with the bit | 83; 10 |
| 15 | n15/laws1_q15.json; n15/bitlaws_q15_d5_a2.json; n15/bitlaws_q15_d6_a3.json | as above | 83; 3; 295 |
| 16 | n16/tslaws/ ; n16/laws1_q16.json; n16/bitlaws_q16_d6_a2.json; n16/bitlaws_q16_d6_a3.json; n16/laws_d7_a3.txt | two-star class laws; group laws; key laws | 12; 83; 62; 73; 6925 |
| 17 | n17/laws6.txt; n17/laws_nobit.txt; n17/laws7_2.txt; n17/laws7_3.txt | key laws | 45; 2; 1182; 1725 |
| 18 | n18/laws18/ | two-star class laws (type I: 129, type II: 12) | 141 |
| 19 | n19/laws/ | two-star class laws | 30 |

### Formats
- **Group law (json).** `sizes`, `masks`: the points of U are split into consecutive groups; `masks[i]` is the set of
  tails (bit j = tail j; left tails first) containing group i (0 = in no modelled tail). A row `[s, w]` (x blue) or
  `[[b] + s, w]` (b = 1 iff x is red) has probability w/D and chooses an independent uniform s_i-subset of each group.
- **Key law (text).** `[d a N_out |] types | rows | float`; `types` = for each point of U the set of tails through it
  (bit mask, left tails = low bits); a row `b size l_1..l_a r_1..r_(d-a) mass` gives that integer mass to every
  pair (b, Z) with |Z| = size and the stated sorted intersection sizes with the left and right tails.
  (In `laws_nobit.txt` only the a <= 1 left tails are listed and b = 0 always.) Trailing floats are ignored.
- **Two-star class law (text).** First line: the meet pattern (matrix written row by row). Other lines: a class key
  and an integer weight; the class is the set of all valid Z with that key, with probability weight/sum, uniform
  inside the class. Keys: n = 16, 19: `|Z|  |Z∩{u,v}|  sorted |Z∩A_i|  sorted |Z∩B_j|`; n = 18: `|Z|` and three
  profiles (shared pairs, x-blocks, y-blocks), each a list of two-digit items (block length, |Z ∩ block|),
  sorted, or in block order when the first line ends with `U`. The n = 19 headers end with `mode 2`, which the
  verifier ignores: their keys have the n = 16 form, with the two shared colours u, v in place of {u, v}.
- In `n17/laws_nobit.txt` the header fields are `b a N_out` for the two rows (b = 0, a = 0 and b = 1, a = 1); d = 7 there.
