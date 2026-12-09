# Erdős problem 677: the cases k = 3 and k = 4

[Erdős problem 677](https://www.erdosproblems.com/677) asks whether two non-overlapping blocks of k consecutive integers can have the same least common multiple. The problem is open in general. This folder contains proofs that the answer is no for k = 3 and k = 4.

| k | Result | Key step | Rests on |
|---|---|---|---|
| 3 | Only collision: lcm(3,4,5) = lcm(4,5,6) = 60 (overlapping) | x³ − x = 2(y³ − y) reduces to p³ − 2q³ dividing 6 | PARI/GP certified Thue solver |
| 4 | Only collision: lcm(2..5) = lcm(3..6) = 60 (overlapping) | P(b) = 3P(a) maps to integral points on two elliptic curves | Sage `integral_points()` |

- `proof-k3.md`, `proof-k4.md`: the proofs, with each step tagged as checked or assumed.
- `forum-post-677.md`: a short combined write-up (draft).
- `code/`: scripts that reproduce every computation. `pip install cypari2 matplotlib numpy`.
- `figures/`: explanatory figures.
- `k5/`: partial result for k = 5 (`k5-theorem.md`: a counterexample has more than 1000 digits). Not a proof.
- `allk/`: results for every k at once (`allk-theorem.md`): in a collision the upper block contains no prime, so there is a prime gap longer than k below 2.83(n+k); e.g. for every k ≥ 1476 any collision has n + k > 1.4·10^18. Also many further prime-free windows (Theorem 3). Hand proofs with numeric tests; not peer-reviewed.

## Status and caveats

- Not peer reviewed.
- The k = 4 proof rests on computing all integral points on two rank-2 curves. Sage (`integral_points()`) and Magma (`IntegralQuarticPoints`) were each run once and agree; a naive search up to x = 2·10⁷ agrees as well. Outputs are recorded in `code/k4finish.py` and `code/k4magma.py`.
- No published proof of these cases was found in a modest literature search; the ratio-2 analogue of the k = 4 equation is due to Cohn (1971).
- Worked out with the help of an AI assistant. Computations use PARI/GP and Sage.
