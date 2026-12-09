# Erdős problem 677: the cases k = 3 and k = 4

[Erdős problem 677](https://www.erdosproblems.com/677) asks whether two non-overlapping blocks of k consecutive integers can have the same least common multiple. The problem is open in general. This folder contains proofs that the answer is no for k = 3 and k = 4, partial results and computed data for k = 5, and results for all k. Earlier and parallel work by others is listed under "Relation to other work".

| k | Result | Key step | Rests on |
|---|---|---|---|
| 3 | Only collision: lcm(3,4,5) = lcm(4,5,6) = 60 (overlapping) | x³ − x = 2(y³ − y) reduces to p³ − 2q³ dividing 6 | PARI/GP certified Thue solver |
| 4 | Only collision: lcm(2..5) = lcm(3..6) = 60 (overlapping) | P(b) = 3P(a) maps to integral points on two elliptic curves | Sage `integral_points()` |

- `proof-k3.md`, `proof-k4.md`: the proofs, with each step tagged as checked or assumed.
- `forum-post-677.md`: a short combined write-up (draft).
- `code/`: scripts that reproduce every computation. `pip install cypari2 matplotlib numpy`.
- `figures/`: explanatory figures.
- `k5/`: partial result for k = 5 (`k5-theorem.md`: a counterexample has more than 1000 digits) and `k5-research.md` (the seven genus-2 curves, their Mordell–Weil ranks and generators, local analysis of ratio 3, solutions of the product equation, a stronger statement checked to 10⁸). Not a proof.
- `allk/`: results for every k at once (`allk-theorem.md`): in a collision the upper block contains no prime, so there is a prime gap longer than k below 2.83(n+k); e.g. for every k ≥ 1476 any collision has n + k > 1.4·10^18. Also many further prime-free windows (Theorem 3). Hand proofs with numeric tests; not peer-reviewed.

## Relation to other work

This folder was written independently. The following work by others was found afterwards (December 2026); none of it had been seen when the proofs here were written.

- P. Danesh and R. Bianchetti, *Prime-power transport and a three-site reduction*, Int. J. Math. Trends Technol. 72(9) (2026), [doi:10.14445/22315373/IJMTT-V72I9P101](https://doi.org/10.14445/22315373/IJMTT-V72I9P101): the cases k = 3, k = 4 and adjacent blocks, and reductions of k = 5 and k = 6 to curves. **This has priority for k = 3 and k = 4**; the proofs here are independent confirmations by a different route.
- k4its1t, [erdos-677-length-five](https://github.com/k4its1t/erdos-677-length-five) (28 November 2026) and T. Julsgaard, [Erdos677](https://github.com/T-Julsgaard/Erdos677) (29 November 2026): announced complete proofs of k = 5 (and, in the second, k = 6) by lower bounds for linear forms in abelian logarithms; the second also treats ratio 3 by a 2-adic argument and ratio 4/3 by elliptic Chabauty. Not peer reviewed at the time of writing. The curves, Mordell–Weil ranks and lists of small solutions in `k5/` agree with theirs. Julsgaard's published PARI/GP and Python certificates for k = 5 were rerun here and pass (the 15-minute class-group certificate was not rerun).
- The paper of k4its1t also contains results for general k (the later block contains no prime; no collision with m ≤ k^A for fixed A and large k) that cover the asymptotic content of `allk/`. The explicit bounds and the many-windows statement in `allk/allk-theorem.md` have not been compared in detail with those papers.

## Status and caveats

- Not peer reviewed.
- The k = 4 proof rests on computing all integral points on two rank-2 curves. Sage (`integral_points()`) and Magma (`IntegralQuarticPoints`) were each run once and agree; a naive search up to x = 2·10⁷ agrees as well. Outputs are recorded in `code/k4finish.py` and `code/k4magma.py`.
- The ratio-2 analogue of the k = 4 equation is due to Cohn (1971). For published work on these cases see "Relation to other work" above.
- Worked out with the help of an AI assistant. Computations use PARI/GP and Sage.
