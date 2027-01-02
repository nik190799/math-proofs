# Erdős problem 555: Ramsey numbers of even cycles in several colours

Let R_k(C₂ₙ) be the least N such that every colouring of the edges of the complete graph K_N with k colours has a
one-colour cycle of length 2n. [Problem 555](https://www.erdosproblems.com/555) asks for the value of R_k(C₂ₙ).

## Result

**R₄(C₆) ≤ 19.** However the 171 edges of K₁₉ are coloured with 4 colours, there is a hexagon in one colour.
With the known lower bound 18, **R₄(C₆) is 18 or 19**. The published bounds we know of are 18 ≤ R₄(C₆) ≤ 20.

**R(C₆, C₆, C₆, C₄) ≤ 19 and R(C₆, C₆, C₄, C₄) ≤ 19.** The same holds when one or two of the four colours have to avoid
quadrilaterals C₄ instead of hexagons. Both numbers are **18 or 19**; the published bounds we know of are 18 and 20.

**R(C₄, C₈, C₈) = 13.** With three colours, one avoiding C₄ and two avoiding C₈, the edges of K₁₂ can be coloured and those
of K₁₃ cannot. We know of no published value for this number.

**R(C₆, C₆, C₈) = 13 and R(C₆, C₈, C₈) = 15.** Two more exact values with three colours, again with no published value known
to us.

**General upper bounds for quadrilaterals.** For loops of length 4 and k colours:

- **For even k, R_k(C₄) ≤ k² + k + 1 − ⌊c·k^(2/3)⌋** with c = 1/8 for every even k, c = 1/2 for k ≥ 404, c = 7/10 for
  k ≥ 1068, c = 4/5 for k ≥ 5362 and c = 9/10 for k ≥ 10⁸
- **For every k, odd or even, R_k(C₄) ≤ k² + k + 1 − ⌊c·k^(3/5)⌋** with c = 0.0694 for k ≥ 6,700,000, c = 1/11 for k ≥ 10¹⁰,
  c = 1/10 for k ≥ 10¹¹, c = 3/20 for k ≥ 10¹⁶ and c = 1/5 for k ≥ 10⁴⁰. For even k the bound above is stronger
- **R_k(C₄) ≤ k² + k + 1 − ⌊√k/4⌋ for every k ≥ 25**, odd or even. More precisely, R_k(C₄) ≤ k² + k + 1 − t for t ≥ 2 and
  k ≥ 16t²; for small t this starts earlier:

  | R_k(C₄) ≤ | k² + k − 1 | k² + k − 2 | k² + k − 3 | k² + k − 4 | k² + k − 5 | k² + k − 6 | k² + k − 7 |
  |---|---|---|---|---|---|---|---|
  | for every k ≥ | 62 | 120 | 193 | 284 | 392 | 511 | 651 |

- **R_k(C₄) ≤ k² + k − 2 for every odd k ≥ 33** (stronger than the table for odd k from 33 to 119)
- **R_k(C₄) ≤ k² + k − 1 for every odd k ≥ 7**
- **R_k(C₄) ≤ k² + k + 1 − ⌊√(k/6)⌋ for every even k ≥ 54** (from k = 404 on the first bound above is stronger)
- R_k(C₄) ≤ k² + k for every odd k ≥ 5 (for k ≥ 7 the bound k² + k − 1 is stronger)
- for every t there is k₀(t) with R_k(C₄) ≤ k² + k + 1 − t for all k ≥ k₀(t), with k₀(t) not explicit. This one is not new: it
  follows from earlier and stronger bounds for a single colour, [derekblair/math-proofs, pull request 276](https://github.com/derekblair/math-proofs/pull/276)
  (merged 4 December 2026)

The upper bounds by others that we know of are k² + k + 1 for every k ≥ 2 (Chung 1974, Irving 1974) and k² + k − 1 for even
k ≥ 6 (Li and Lin 2025), and the last item above. One more is needed for a fair picture. J. Davies,
[Completing rectangle-free arrays to projective planes](https://hexagonmath.org/pdf/2612.04037) (18 December 2026, a preprint),
proves in Theorem 5 that dense arrays without a rectangle complete to a projective plane. It does not mention R_k(C₄), but
applied to the adjacency matrix of one colour, together with Baer's theorem on absolute points, it gives
R_k(C₄) ≤ k² + k + 1 − ⌊√k/3⌋ for every k ≥ 9. This is earlier than our bounds, and it covers

- our bound with √k/4 and its table,
- k² + k − 1 for odd k from 37 up, and k² + k − 2 for odd k from 81 up.

We do not claim those as new; the proofs here are different ones. What does not follow from it in this way: k² + k − 1 for odd
k from 7 to 35, k² + k − 2 for odd k from 33 to 79, the bound with k^(2/3) for even k ≥ 404, and the bound with k^(3/5) for
k ≥ 6,700,000. We found no earlier claim of these, but one restricted Zenodo record on the same topic,
[25448850](https://zenodo.org/records/25448850) (December 2026), could not be read.

**Lower bounds for hexagons and decagons, many colours.** For loops of length 6 and 10, as k grows:

- **R_k(C₆) ≥ (8/9 − o(1))·k^(3/2)** for all k, and R_k(C₆) ≥ (1.1033 − o(1))·k^(3/2) for infinitely many k
- **R_k(C₁₀) ≥ (1.2033 − o(1))·k^(5/4)** for all k, and R_k(C₁₀) ≥ (1.2349 − o(1))·k^(5/4) for infinitely many k

The orders k^(3/2) and k^(5/4) were known: Li and Lih, *Multi-color Ramsey numbers of even cycles* (2009), whose colourings
give about 0.450 and 0.688 in front by our own calculation. We found no published constant. The graphs are known ones (for 1.2349 we expect
this but did not prove it), and the proofs use a known theorem of Kahn on nearly perfect packings; see Section 7 of the first proof for the sources.

**Two groups of points.** Colour only the lines between a group of N points and a group of 2N points. Then the least N that
forces a one-colour hexagon is **(1 + o(1))·k^(3/2)**. For two groups of N points it is at least (1.1033 − o(1))·k^(3/2) and at
most (√2 + o(1))·k^(3/2). These are relatives of the problem, not cases of it.

**Long loops of even length, many colours.** For every ε in (0, 1] there is a constant C'(ε) with

- **R_k(C₂ₙ) ≤ (2 + ε)·k·n whenever n ≥ C'(ε)·log k**, and C'(ε) = 2·10¹⁶/ε⁶ works. When k and n/log k both grow, the value is
  (2 + o(1))·k·n. This comes from a theorem on one graph: more than (1 + ε)·n·N edges on N points and n ≥ (10¹¹/ε⁵)·log N force a loop
  of length exactly 2n
- **R_k(C₂ₙ) ≤ (2 + ε)·k·n for n ≥ (2 + δ)·log k / log log k and all large k**, and **R_k(C₂ₙ) ≥ (4 − ε)·k·n for
  2 ≤ n ≤ (4/3 − δ)·log k / log log k**. So the factor 2 starts to hold somewhere between 4/3 and 2 times log k / log log k. For one graph:
  ex(N, C₂ₙ) ≤ (1 + ε)·n·N for n ≥ (2 + δ)·log N / log log N. The order k·n in this range is due to Z. Liu, C. Yu and Q. Zeng,
  [arXiv 2612.43706](https://arxiv.org/abs/2612.43706) (27 December 2026), and the proof starts from their tools; the constant is what is added.
  By hand: [proof-cycles-middle.md](proof-cycles-middle.md) and [proof-cycles-middle-2.md](proof-cycles-middle-2.md), steps tested by
  [code/cycles_middle.py](code/cycles_middle.py). No human expert has read it
- **for every loop length and every number of colours: R_k(C₂ₙ) ≤ C·k·(n + √n·k^(1/(n−1)))** with one constant C for all n ≥ 2 and k ≥ 1,
  which is not computed. For one graph: ex(N, C₂ₙ) ≤ n·N + C·(n^(4/5)·(log 2n)^(1/5) + √n·N^(1/n))·N for all n ≥ 2 and N ≥ 1. Liu, Yu and Zeng have
  the lower bound c·k·max(n, √n·k^(1/(2n−2))), so the two sides differ only in the exponent, 1/(n−1) against 1/(2n−2). For fixed n
  and very large N others have bounds of this order with better constants; the page lists them. By hand:
  [proof-cycles-every-length.md](proof-cycles-every-length.md), lemmas tested by
  [code/cycles_every_length.py](code/cycles_every_length.py). No human expert has read it
- **lower bounds for short loops**, for all n ≥ 3 and k ≥ 1: with d = 2⌊n/2⌋ + ⌊n/3⌋, R_k(C₂ₙ) ≥ 0.16·k^(1+1/(d−1)), from graphs of
  [Korsky](https://hexagonmath.org/2612.02113v1); and R_k(C₂ₙ) ≥ (1/44)·k·min(k^(4/(5n−6)), n·k^(2/(5n−6))). For fixed length and large k:
  at least (1.1738 − o(1))·k^(5/4) for loops of 8 and (1.3879 − o(1))·k^(8/7) for loops of 12, where the powers of k follow from earlier work and
  only the constants are added. By hand: [proof-cycles-short-lower.md](proof-cycles-short-lower.md), small cases checked by
  [code/cycles_short_lower.py](code/cycles_short_lower.py). No human expert has read it
- **with the right constant as soon as n is a fixed power of k:** |R_k(C₂ₙ) − M(k)·n| ≤ ε·n for all n ≥ 2·10⁵⁹·(k/ε)⁴⁰, where M(k) is the solution of a finite
  weighing problem that does not depend on n. So R_k(C₂ₙ) = (2k − 7/4 + o(1))·n when k grows and n ≥ k³⁹, and for fixed k the error has an explicit size.
  By hand: [proof-cycles-polynomial-length.md](proof-cycles-polynomial-length.md), constants and lemmas tested by
  [code/cycles_polynomial_length.py](code/cycles_polynomial_length.py). No human expert has read it
- the same for two or more groups of points of any sizes, and for several separate loops
- with small constants: ex(N, C₂ₙ) ≤ (n − 1)·N^(1+1/n) + 2(n − 1)·N for all n ≥ 3 and all N. For fixed n and very large N, others have
  better leading factors; the page lists them

**Long loops of even length, four colours.** As n grows:

- **R₄(C₂ₙ) = 6n + o(n)**, and R₄(P_m) = 3m + o(m) for paths with m points. The lower bound was known (2006); the best upper bound we found
  before is 7n + o(n) (Knierim and Su, 2019). For three colours the value 4n has been known since 2007 (Figaj and Łuczak). The proof is
  partly by computer, in exact arithmetic. It gives no explicit n and not the exact value
  The same value was claimed earlier, on 6 December 2026, by [C. Qiao, Z. Lu and Q. Ying](https://github.com/Conrules/the-asymptotic-four-colour-ramsey-number-of-even-cycles); the proof here is independent of theirs.

- **The exact value for all sufficiently large n: R₄(C₂ₙ) = 6n − 1, 6n − 2 or 6n − 3**, according to whether n leaves the remainder 1, 2 or 0 when
  divided by 3. It holds for all n ≥ 10²⁴⁸ ([explicit version](proof-cycles-four-colours-explicit.md), numbers checked by
  [code/cycles_four_colours_explicit.py](code/cycles_four_colours_explicit.py)); this limit is only what the proof gives, and for small n nothing is claimed. The lower bounds are not ours: they are in
  [Ivaj1/erdos-555-even-cycles](https://github.com/Ivaj1/erdos-555-even-cycles) and [jartox11/erdos-mining](https://github.com/jartox11/erdos-mining), and
  partly classical. What is added, as far as we found, is the matching upper bound. [Proof](proof-cycles-four-colours-exact.md),
  [second part](proof-cycles-four-colours-exact-2.md), [third part](proof-cycles-four-colours-exact-3.md). One step is by computer, in exact
  arithmetic: `python3 code/four-colours-exact/run.py` checks it in about 10 minutes. No human expert has read it

**Long loops of even length, four colours, any four lengths.** For lengths 2a ≤ 2b ≤ 2c ≤ 2d and S = a + b + c + d, as d grows:

- **R(C₂ₐ, C₂ᵦ, C₂꜀, C₂ₔ) = S + max(d, a + b, min(a + c, 2a + b, 2d − b)) + o(d)**, and the same for paths with 2a, 2b, 2c and 2d points.
  Proof by hand and by computer: [proof-cycles-four-any-lengths.md](proof-cycles-four-any-lengths.md). The certificates are made and checked by
  [make-four-any-lengths.sh](make-four-any-lengths.sh) (about 3 hours of processor time)

**Long loops of even length, four colours, one loop of another length.** Three colours have to avoid a loop of length 2n and the fourth
one a loop of length 2m. The least number of points is

- **about 4n + 2m for m ≤ n**, up to an error εn for large n
- **about 5n + m for n ≤ m ≤ 2n, and about 3n + 2m for m ≥ 2n**, up to an error εm for large m

We found no earlier value for four different lengths that grow together. For three colours the formula is known (Figaj and Łuczak, 2007).
The proof is partly by computer, in exact arithmetic. It gives no explicit n or m

**Long loops of even length, a fixed number of colours.** For every fixed k ≥ 5, as n grows:

- **R_k(C₂ₙ) ≤ (2k − 1.52)·n + o(n)**, for k ≥ 24 also **(2k − 7/4 + 7.5/k)·n + o(n)**, and for k ≥ 49 also (2k − 3/2 − 1/√k)·n + o(n). The best bound we
  found before is (2k − 1)·n + o(n) (Knierim and Su, 2019). The factor 2k − 7/4 is the right limit for many colours, see the next entry
- **for five colours R₅(C₂ₙ) ≤ 8.1·n + o(n).** The conjectured factor is 8. This proof is partly by computer, in exact arithmetic

The same bounds hold for paths with 2n points. The proof for every k is by hand, with some exact arithmetic by computer. They give no
explicit n. No human expert has read them yet.

Stronger results were claimed earlier, on 22 December 2026, by [C. Qiao, Z. Lu and Q. Ying](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths): the factor 2(k − 1) for
5 ≤ k ≤ 19, a factor below 2(k − 1) + 1/4 for every k ≥ 20, and the exact five-colour values for long loops. We learned of it on
31 December 2026. The proofs of the bounds above are independent of theirs.

**Long loops of even length, very many colours.** The factor 2(k − 1) is not right for every k:

- **for every d < 1/4 there is a k₀ such that R_k(C₂ₙ) > (2k − 2 + d)·n for every k ≥ k₀ and all large n**, and R_k(P_m) > (k − 1 + d/2)·m for
  paths. With the upper bound above, the limit of R_k(C₂ₙ)/n − 2k, first for large n and then for large k, is −7/4

- **for every k ≥ 4.3·10²⁹ and all large n, R_k(C₂ₙ) > (2k − 2 + 1/2025)·n**

The proofs are by hand, with finite tables checked by computer. No example is listed. We expect that 4.3·10²⁹ is far from the
first k at which 2(k − 1) fails. No human expert has read it. Details and sources:
[proof-cycles-many-colours.md](proof-cycles-many-colours.md) with [proof-cycles-many-colours-2.md](proof-cycles-many-colours-2.md), program
[code/cycles_many_colours.py](code/cycles_many_colours.py), and for the explicit number
[proof-cycles-many-colours-explicit.md](proof-cycles-many-colours-explicit.md), program
[code/cycles_many_colours_explicit.py](code/cycles_many_colours_explicit.py).

**Long loops of even length, 20 to 24 colours.** As n grows:

- **R_k(C₂ₙ) = 2(k − 1)·n + o(n) for 20 ≤ k ≤ 24**, that is, 38n, 40n, 42n, 44n and 46n to leading order, and half the factor for
  paths. Proofs: [proof-cycles-twenty-colours.md](proof-cycles-twenty-colours.md) for 20 colours, and for 21 and 22 colours
  [proof-cycles-twenty-one-colours.md](proof-cycles-twenty-one-colours.md) with its second part
  [proof-cycles-twenty-one-colours-cases.md](proof-cycles-twenty-one-colours-cases.md), and for 23 and 24 colours
  [proof-cycles-twenty-three-colours.md](proof-cycles-twenty-three-colours.md) with
  [proof-cycles-twenty-three-colours-cases.md](proof-cycles-twenty-three-colours-cases.md).
  These are the first cases that Qiao, Lu and Ying leave open. The proofs build on their method and quote results from their text, which is
  not peer reviewed, so they depend on it. They are by hand, with finite checks in exact fractions
  ([code/cycles_twenty_colours.py](code/cycles_twenty_colours.py),
  [code/cycles_twenty_one_colours.py](code/cycles_twenty_one_colours.py) and
  [code/cycles_twenty_three_colours.py](code/cycles_twenty_three_colours.py), at most half a minute each). No human expert has read them. We found
  no earlier claim for twenty or more colours, but not every place could be searched

**Loops of odd length.** A relative of the problem, not a case of it. Bondy and Erdős conjectured in 1973 that R_k(C₂ₗ₊₁) = 2ᵏ·l + 1.
Jenssen and Skokan proved this for all sufficiently large l, without saying how large.

- **R_k(C₂ₗ₊₁) = 2ᵏ·l + 1 for every k ≥ 2 and every l ≥ 2^(12k + 182)**, an explicit range. The formula is known to fail for some
  small l when k is large
- **different odd lengths**: for loops of lengths 2l₁ + 1, …, 2l_k + 1, one per colour, the value is 2ᵏ·l + 1 with l = max lᵢ, as soon
  as l ≥ 2^(12k + 182) and every lᵢ ≥ 2^(4k + 45). Jenssen and Skokan state this for all sufficiently large lengths; the explicit range is ours
- **one even length and r odd lengths**: R(C₂ₙ, C₂ₗ₁₊₁, …, C₂ₗᵣ₊₁) = 2ʳ·(2n − 1) + 1 for n ≥ 2^(12r + 136), when every lᵢ is between
  r²·2^(3r + 36) and 1.05·n. For r = 1 and 2 the value was known (Figaj and Łuczak, Ferguson), and for
  every r also when the odd lengths are fixed and n is sufficiently large (Allen, Brightwell and Skokan, 2013). For r ≥ 3 and odd
  lengths that grow with n we found no earlier result
- **one even length and longer odd ones**: the same exact value for large n when every lᵢ is at least a constant and at most
  (3/2 − δ)·n; it fails for max lᵢ ≥ 3n/2. For odd lengths up to any fixed multiple of n the value is
  2^(r − 1)·max(4n, 2l + n) + o(n) with l = max lᵢ. The constants are not explicit
- **two even lengths 2n ≥ 2m and r odd lengths**: 2ʳ·(2n + m) + o(n), when every lᵢ is at least a constant and at most n, and m is at
  least a fixed part of n. For r = 0 and 1 this was known; for r ≥ 2 we found no earlier result
- **s even loops of the same length 2n and r odd lengths**, every lᵢ at least a constant and at most n: 4·2ʳ·n + o(n) for s = 3, and at
  most 2ʳ·(2s − 1)·n + o(n) for every s ≥ 2 (for r = 0 and s ≥ 4 see the smaller bound above). The value for s = 3 rests on a computer check in exact arithmetic. For r = 0 these were
  known; for r ≥ 1 and s ≥ 3 we found no earlier result
- **three even lengths of any size and one odd length**: for 2a ≤ 2b ≤ 2c and 2l + 1 with l at least a constant and l ≤ c, the value is
  2·(a + b + 2c) + o(c), so it does not depend on l. Partly by computer, in exact arithmetic; the certificates are made and checked by
  [make-three-even-one-odd.sh](make-three-even-one-odd.sh). We found no earlier result with three even lengths and one odd length that grow
  together. Proof: [proof-cycles-three-even-one-odd.md](proof-cycles-three-even-one-odd.md)
- **four even loops of the same length 2n and one odd loop**: 12n + o(n) for the odd length 2l + 1 with l ≤ n, when l grows with n. More
  precisely, for every ε > 0 the number is at most (12 + ε)·n when n is large and l lies between a constant C(ε) and n; it is at
  least 12n − 11 for all n ≥ 2 and l ≥ 1. The constant depends on ε, so nothing is claimed for a fixed l. The upper bound is
  partly by computer, in exact arithmetic: 26 certificates with 108 million nodes, accepted by two separately written programs.
  They are made and checked by [make-four-even-one-odd.sh](make-four-even-one-odd.sh) (about 420 hours of processor time). We found no
  earlier result for this case. Proof: [proof-cycles-four-even-one-odd.md](proof-cycles-four-even-one-odd.md)
- for shorter loops, R_k(C₂ₗ₊₁) ≤ (1 + ε)·2ᵏ·((k − 1)(2l − 1) + 1) + 1 for l ≥ 4·2^(k/2)/√ε, and
  R_k(C₂ₗ₊₁) ≤ e·k!·((k − 1)(2l − 1) + 1) + 1 for all k ≥ 2 and l ≥ 3

For two and three colours better results are known or claimed by others. We found no earlier explicit range for four or more colours,
but our search was short.

The small exact values and the bounds for R₄(C₆) are small cases, and all but R₄(C₆) are mixed relatives of the problem. The general
bounds for short loops go in one direction only: upper bounds for length 4, lower bounds for lengths 6 and 10. None of this solves problem 555.

- [proof-quadrilaterals-even-two-thirds.md](proof-quadrilaterals-even-two-thirds.md): the bound with k^(2/3) for even k, by
  hand, with explicit inequalities for k ≤ 10⁶ checked by [code/quadrilaterals_even.py](code/quadrilaterals_even.py)
- [proof-quadrilaterals-every-k.md](proof-quadrilaterals-every-k.md): the bound with k^(3/5) for every k, by hand, with numeric
  conditions proved in [a second file](proof-quadrilaterals-every-k-conditions.md) and checked exactly by
  [code/quadrilaterals_every_k.py](code/quadrilaterals_every_k.py)
- [proof-quadrilaterals-all-k.md](proof-quadrilaterals-all-k.md): the bound with √k/4 for every k ≥ 25, by hand, with numeric
  conditions checked exactly by [code/quadrilaterals.py](code/quadrilaterals.py)
- [proof-quadrilaterals-odd-33.md](proof-quadrilaterals-odd-33.md): k² + k − 2 for odd k ≥ 33, by hand, with a finite list of
  integer inequalities for k ≤ 81 checked by [code/quadrilaterals_odd_33.py](code/quadrilaterals_odd_33.py)
- [proof-quadrilaterals-odd-7.md](proof-quadrilaterals-odd-7.md): k² + k − 1 for odd k ≥ 7, by hand
- [proof-quadrilaterals-even.md](proof-quadrilaterals-even.md), [proof-quadrilaterals-odd.md](proof-quadrilaterals-odd.md),
  [proof-quadrilaterals-large.md](proof-quadrilaterals-large.md): the other three general bounds, by hand
- [proof-cycles-6-10.md](proof-cycles-6-10.md): the lower bounds for loops of length 6 and 10, by hand; small cases of the
  constructions are checked by [code/cycles_6_10.py](code/cycles_6_10.py)
- [proof-cycles-10-limsup.md](proof-cycles-10-limsup.md): the bound with 1.2349 for loops of length 10, by hand; small cases
  checked by [code/cycles_10_limsup.py](code/cycles_10_limsup.py)
- [proof-cycles-two-groups.md](proof-cycles-two-groups.md): two groups of points, loops of length 6 and 10, by hand; small
  cases checked by [code/cycles_two_groups.py](code/cycles_two_groups.py)
- [proof-cycles-long.md](proof-cycles-long.md): long even loops, the main theorem, by hand; steps tested by
  [code/cycles_long.py](code/cycles_long.py)
- [proof-cycles-hosts.md](proof-cycles-hosts.md) (groups of points), [proof-cycles-several.md](proof-cycles-several.md) (several
  loops) and [proof-cycles-explicit.md](proof-cycles-explicit.md) (small constants), by hand; tested by
  [code/cycles_hosts.py](code/cycles_hosts.py) and [code/cycles_side.py](code/cycles_side.py)
- [proof-cycles-four-colours.md](proof-cycles-four-colours.md): long even loops with four colours, by hand and by computer
  ([the first version as a PDF](paper-four-colours.pdf), without the note on the earlier claim, [DOI](https://doi.org/10.5281/zenodo.25619528)). The certificates in
  [data/four-colours/](data/four-colours/) are checked by two programs, [code/cycles_four_colours_check.py](code/cycles_four_colours_check.py) and
  [code/cycles_four_colours_check.cpp](code/cycles_four_colours_check.cpp); [code/cycles_four_colours_search.cpp](code/cycles_four_colours_search.cpp) found them
- [proof-cycles-four-lengths.md](proof-cycles-four-lengths.md): four colours, one loop of another length, by hand and by computer.
  [make-four-lengths.sh](make-four-lengths.sh) makes the certificates with
  [code/cycles_four_lengths_search.cpp](code/cycles_four_lengths_search.cpp), and
  [code/cycles_four_lengths_check.cpp](code/cycles_four_lengths_check.cpp) checks them
- [proof-cycles-five-or-more-colours-3.md](proof-cycles-five-or-more-colours-3.md): long even loops with five or more colours, the factors
  2k − 1.52 and 2k − 7/4 + 7.5/k, by hand, with exact arithmetic by
  [code/cycles_five_or_more_colours_3.py](code/cycles_five_or_more_colours_3.py)
- [proof-cycles-five-or-more-colours-2.md](proof-cycles-five-or-more-colours-2.md): an earlier step, with the factor
  2k − 3/2, by hand, with exact arithmetic by [code/cycles_five_or_more_colours_2.py](code/cycles_five_or_more_colours_2.py)
- [proof-cycles-five-colours-2.md](proof-cycles-five-colours-2.md): the factor 8.1 for five colours, by hand and by computer.
  [make-five-colours.sh](make-five-colours.sh) makes the certificates with
  [code/cycles_five_colours_search.cpp](code/cycles_five_colours_search.cpp);
  [code/cycles_five_colours_check.cpp](code/cycles_five_colours_check.cpp) and
  [code/cycles_five_colours_check2.cpp](code/cycles_five_colours_check2.cpp) check them
- [proof-cycles-five-or-more-colours.md](proof-cycles-five-or-more-colours.md): older and weaker factors for five or more colours, by hand, with
  exact arithmetic for k ≤ 37 by [code/cycles_five_or_more_colours.py](code/cycles_five_or_more_colours.py)
- [proof-cycles-five-colours.md](proof-cycles-five-colours.md): an older factor for five colours, by hand and with the four-colour value;
  numbers checked by [code/cycles_five_colours.py](code/cycles_five_colours.py)
- [proof-cycles-even-colours.md](proof-cycles-even-colours.md): an older and weaker bound for a fixed number of colours, by hand; steps
  tested by [code/cycles_even_colours.py](code/cycles_even_colours.py)
- [proof-cycles-odd-exact.md](proof-cycles-odd-exact.md): the exact value for long odd loops, by hand; small cases tested by
  [code/cycles_odd_exact.py](code/cycles_odd_exact.py)
- [proof-cycles-odd-mixed.md](proof-cycles-odd-mixed.md): different odd lengths, by hand; constants and small cases tested by
  [code/cycles_odd_mixed.py](code/cycles_odd_mixed.py)
- [proof-cycles-one-even.md](proof-cycles-one-even.md): one even length and several odd ones, by hand; steps, constants and small
  cases tested by [code/cycles_one_even.py](code/cycles_one_even.py) and [code/cycles_one_even_explicit.py](code/cycles_one_even_explicit.py)
- [proof-cycles-one-even-long.md](proof-cycles-one-even-long.md): one even length and longer odd ones, by hand; steps tested by
  [code/cycles_one_even_long.py](code/cycles_one_even_long.py)
- [proof-cycles-two-even.md](proof-cycles-two-even.md): two even lengths and several odd ones, by hand; steps tested by
  [code/cycles_two_even.py](code/cycles_two_even.py)
- [proof-cycles-several-even.md](proof-cycles-several-even.md): three or more even loops of one length and several odd ones. The value
  for three even loops uses the certificate [data/cycles-several-even-certificate.json](data/cycles-several-even-certificate.json), checked by
  [code/cycles_several_even_certificate.py](code/cycles_several_even_certificate.py); other steps tested by [code/cycles_several_even.py](code/cycles_several_even.py)
- [proof-cycles-four-even-one-odd.md](proof-cycles-four-even-one-odd.md): four even loops of one length and one odd loop, by hand and by
  computer. [make-four-even-one-odd.sh](make-four-even-one-odd.sh) makes the certificates with
  [code/cycles_four_even_one_odd_search.cpp](code/cycles_four_even_one_odd_search.cpp); two programs check them,
  [code/cycles_four_even_one_odd_check.cpp](code/cycles_four_even_one_odd_check.cpp) and
  [code/cycles_four_even_one_odd_check2.cpp](code/cycles_four_even_one_odd_check2.cpp)
- [proof-cycles-odd.md](proof-cycles-odd.md): the bounds for shorter odd loops, by hand; small cases tested by
  [code/cycles_odd.py](code/cycles_odd.py)
- [paper.pdf](paper.pdf): the six small cases in one paper, without the general bounds
- [proof-hexagons-4-colours.md](proof-hexagons-4-colours.md): statement and computer-assisted proof
- [proof-hexagons-and-quadrilaterals.md](proof-hexagons-and-quadrilaterals.md): the two mixed cases
- [proof-4-8-8.md](proof-4-8-8.md): the exact value R(C₄, C₈, C₈) = 13
- [proof-6-8.md](proof-6-8.md): the exact values R(C₆, C₆, C₈) = 13 and R(C₆, C₈, C₈) = 15
- [data/](data/): the dense graphs without a hexagon on 19 vertices, one graph per line as 19 neighbour bitmasks,
  and the lists of pairs; for the three-colour values, the colourings and the graphs used in the proofs
- [code/](code/): the programs; [results/](results/): the counts for each pair

## Check it yourself

Four of the general bounds use a program to check their numeric conditions. The first needs Python and sympy, the others only
Python. The one for even k takes about two minutes, the others under a minute:

    python3 code/quadrilaterals.py          # the bound with √k/4
    python3 code/quadrilaterals_odd_33.py   # k² + k − 2 for odd k ≥ 33, prints PASS
    python3 code/quadrilaterals_even.py     # the bound with k^(2/3) for even k, prints PASS
    python3 code/quadrilaterals_every_k.py  # the bound with k^(3/5) for every k, prints PASS

The proofs for loops of length 6 and 10 do not depend on a program. These check their constructions in small cases, in about
15 seconds each, with Python only:

    python3 code/cycles_6_10.py             # prints PASS
    python3 code/cycles_10_limsup.py        # prints PASS
    python3 code/cycles_two_groups.py       # prints PASS

The value for long even loops in four colours depends on a program. Either of these checks it (about 3 minutes, or about 6 minutes with
numpy); the last line is ALL CHECKS PASSED:

    g++ -O2 -std=c++17 -o check code/cycles_four_colours_check.cpp && ./check data/four-colours/*.gz
    python3 code/cycles_four_colours_check.py data/four-colours/*.gz

The values with one loop of another length depend on a program too. The certificates have to be made first; the times are in Section 6 of
the page. The last line is ALL CHECKS PASSED:

    sh make-four-lengths.sh certificates
    g++ -O3 -std=c++17 -o check4 code/cycles_four_lengths_check.cpp && ./check4 data/four-lengths/*.gz certificates/*.gz

The other proofs for long loops do not depend on a program, except the value for three even loops, which uses the certificate
checked by code/cycles_several_even_certificate.py. The other programs test their steps on small cases, with Python only; the first
takes about a minute, the others a few seconds each:

    python3 code/cycles_long.py             # last line starts with ALL OK
    python3 code/cycles_hosts.py            # last line starts with ALL OK
    python3 code/cycles_side.py             # last line starts with ALL OK
    python3 code/cycles_even_colours.py     # ALL CHECKS PASSED
    python3 code/cycles_odd_exact.py        # all checks passed
    python3 code/cycles_odd.py              # ALL CHECKS PASSED
    python3 code/cycles_odd_mixed.py        # exit code 0
    python3 code/cycles_one_even.py         # exit code 0
    python3 code/cycles_one_even_explicit.py  # exit code 0
    python3 code/cycles_one_even_long.py    # exit code 0
    python3 code/cycles_two_even.py         # exit code 0
    python3 code/cycles_several_even.py     # exit code 0
    python3 code/cycles_several_even_certificate.py  # exit code 0

The rest of this section is about the small cases.

Needs [nauty](https://pallini.di.uniroma1.it/) 2.8, a C and a C++ compiler, and Python 3.10 or newer.

    NAUTY=/path/to/nauty JOBS=4 sh verify.sh quick   # lists, lemmas, 200 random pairs: a few minutes
    NAUTY=/path/to/nauty JOBS=4 sh verify.sh         # everything: about 2.5 core-hours

For the mixed cases, use `verify-mixed.sh` in the same way (full run: about 2.5 core-hours). For R(C₄, C₈, C₈) = 13, use
`verify-4-8-8.sh` (about half a core-hour; also needs python-sat). For R(C₆, C₆, C₈) = 13 and
R(C₆, C₈, C₈) = 15, use `verify-6-8.sh` (about 3 core-hours; with the argument `first`, only the first of the two).

The last line should be ALL CHECKS PASSED.

Not peer reviewed; no human expert has read these proofs yet. Not formalised in Lean.
