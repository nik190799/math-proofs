# Deleting one element from an additive basis

Archived version: [doi:10.5281/zenodo.25819777](https://doi.org/10.5281/zenodo.25819777) (Zenodo).

This continues [Erdős problem 336](../README.md). Here an element is deleted from a basis, and the question is how many summands are then needed.

A set A has order at most h if almost every element (all but finitely many) is a sum of exactly h elements of A, repetitions allowed. Delete an element a such that the rest is still a basis of some order. How large can the new order be? For sets of integers bounded below, the largest value is the function X(h) of Erdős and Graham, studied by Plagne (2004). For an infinite abelian group G it is X_G(h), introduced by Lambert, Lê and Plagne (2015).

**Results**, for every h ≥ 2:

1. X(h) = ⌊h(h+4)/3⌋. The lower bound is Plagne's.
2. X_G(h) ≤ ⌊h(h+4)/3⌋ for every infinite abelian group G, with equality for G = ℤ.
3. X_G(h) = 2h if G is infinite and every non-zero element of G has order 2. Lambert, Lê and Plagne had 2h−2 ≤ X_G(h) ≤ 2h+1 for 𝔽₂[t].
4. X_G(h) = 2h for h ≥ 3 if G is infinite and every non-zero element of G has order 3. Lambert, Lê and Plagne had X_G(h) ≤ 3h+2 for h ≥ 3, and a lower bound of 2h−6.
5. X_G(h) ≤ (p+1)h/2 + (p−1)²/2 if G is infinite and every non-zero element has order p, an odd prime; for p = 5 this is X_G(h) ≤ 3h. The earlier bound was ph + p − 1 (Lambert, Lê and Plagne).

| File | Content |
|---|---|
| `proof.md` | Definitions, statements and full proofs |
| `proof.pdf` | The same as a PDF |
| `check.py` | Re-checks the integer examples for h ≤ 80, the exponent-2 examples for h ≤ 6, the exponent-3 examples for h = 3..7, and the finite statement TS1(h) for h = 2, 6 (and 7) |

## What this rests on

- **Results 1 and 2 rest on the [proof for every r](../all-r/) of h(r) = ⌊r(r+4)/3⌋ for h ≥ 6.** They use its finite combinatorial core, the statement TS1(h). If that proof had a gap at some h, results 1 and 2 would be open at that h.
- That earlier proof is computer-assisted and has not been peer reviewed, and no human expert has read it. Each of its finite computations was done by two separately written programs, or gave certificates checked by a separate program. Its Lean 4 files, for r = 4 to 11, cover sets of non-negative integers. They do not cover the statements here.
- The cases h = 3, 4, 5 of results 1 and 2 are proved in `proof.md` by hand, and so are results 3, 4 and 5 for every h. They do not use the earlier proof.
- The case h = 2 uses the same reduction (Section 3 of `proof.md`) and a check of 6 profiles, TS1(2), done by `check.py`.
- The lower bound in result 1 is Plagne's theorem. `check.py` confirms it for h ≤ 80.

## Status

- Not peer reviewed, and no human expert has read it. Nothing in this folder is formalised in Lean.
- The definitions were compared with the papers of Plagne and of Lambert, Lê and Plagne. The values agree with all bounds in those papers.

## Related work

- Known before: X(1) = 1, X(2) = 4, X(3) = 7 and ⌊h(h+4)/3⌋ ≤ X(h) ≤ h(h+1)/2 + ⌈(h−1)/3⌉ ([Plagne 2004](https://doi.org/10.5802/aif.2064)), who also has X(5) ≤ 16 and X(6) ≤ 22. Plagne records that a proof of X(4) = 10 was announced by Li around 1989 and not published.
- Preprints on isitsolved.com (12 to 14 December 2026, marked not yet reviewed), one for each h from 4 to 35, claim the same formula for that single h. For example [h = 5](https://isitsolved.com/journal/2612.01275/exact-order-fifteen-for-additive-five-bases-erdos-336) states X(5) = 15. They came before this page.
- C. Davis, in the repository [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/issues/1395), claims X(h) ≤ h(h+1)/2 + 1 and X_G(h) ≤ 2h² for every infinite abelian group G.
- For groups: [Lambert, Lê, Plagne](https://arxiv.org/abs/1508.02662), and [Bienvenu, Girard, Lê](https://arxiv.org/abs/2002.03919), who gave the first bound for all G, cubic in h.
- The discussion of problem 336 on erdosproblems.com was not searched for this page.

Worked out with the help of an AI assistant.
