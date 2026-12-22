# 4-colourings of K₁₉ with hexagons and quadrilaterals

Write R(H₁, H₂, H₃, H₄) for the least N such that every colouring of the edges of K_N with colours 1, 2, 3, 4 contains,
for some i, a copy of H_i in colour i.

**Theorem.**

1. R(C₆, C₆, C₆, C₄) ≤ 19.
2. R(C₆, C₆, C₄, C₄) ≤ 19.

Zhang, Sun and Wu (*On the four color Ramsey numbers for hexagons*, Ars Combin. 111 (2013) 515–522) give
18 ≤ R ≤ 20 for both numbers, and Radziszowski's survey *Small Ramsey Numbers* (DS1.18, 2026) lists the same bounds.
So each number is **18 or 19**.

The proof is computer-assisted. Steps marked **[computer]** are finite computations done by the programs in
[code/](code/); steps marked **[by hand]** are proved here. "Hexagon-free" and "quadrilateral-free" mean without a
6-cycle, or without a 4-cycle, as a (not necessarily induced) subgraph.

## 1. What is used

- **Lemma 1 [computer]** of [the hexagon proof](proof-hexagons-4-colours.md): a hexagon-free graph on 19 vertices has at
  most 44 edges. There are 8 with 44 edges, 170 with 43 and 2288 with 42, up to isomorphism.
- **Lemma 3 [computer]** of the same proof: those with 43 or 44 edges have at least 3 five-vertex sets that carry at least
  9 edges, those with 42 edges at least 2, and two such sets in one graph share at most one vertex.
- **Known values.** A quadrilateral-free graph on 1, …, 19 vertices has at most 0, 1, 3, 4, 6, 7, 9, 11, 13, 16, 18, 21, 24,
  27, 30, 33, 36, 39, 42 edges (Clapham, Flockhart and Sheehan, J. Graph Theory 13 (1989) 29–47; OEIS A006855).
  These values are quoted, not recomputed here.

## 2. The sizes of the colour classes

K₁₉ has 171 edges. Suppose there is a colouring without the forbidden cycles.

**Lemma 4 [by hand], for part 1.** Let a ≥ b ≥ c be the sizes of the three hexagon-free classes and D the
quadrilateral-free class. One of these holds:

- (i) a = b = c = 43;
- (ii) a = 44, b ≥ 43 and c ≥ 42;
- (iii) a = b = 44 and c = 41.

*Proof.* |D| ≤ 42, so a + b + c ≥ 129, and a ≤ 44. If a ≤ 43, all three are 43. If a = 44, then b + c ≥ 85, so
b ≥ 43 and c ≥ 41; and c = 41 forces b = 44. ∎

**Lemma 5 [by hand], for part 2.** One hexagon-free class has 44 edges and the other has 43 or 44.

*Proof.* The two quadrilateral-free classes have at most 84 edges together, so the other two have at least 87. ∎

In every case two of the hexagon-free classes are edge-disjoint copies G₁, G₂ of graphs from the list of 178, and the
remaining edges R = K₁₉ − G₁ − G₂ split into two classes R = A ∪ D, where D is quadrilateral-free and

| case | pair (G₁, G₂) | A |
|---|---|---|
| 1 (i) | both 43 edges | hexagon-free, at least 43 edges |
| 1 (ii) | one with 44 edges | hexagon-free, at least 42 edges |
| 1 (iii) | both 44 edges | hexagon-free, at least 41 edges |
| 2 | one with 44 edges | quadrilateral-free |

In case 1 (i) the roles of G₁, G₂ and A can be exchanged, so it is enough to treat a set of pairs of types such that any
three types, repeats allowed, contain a pair in the set. [data/pairs-43-43.txt](data/pairs-43-43.txt) is such a set, with
9,911 pairs. The other cases use all pairs: [data/pairs-44.txt](data/pairs-44.txt) (1,396) and
[data/pairs-44-44.txt](data/pairs-44-44.txt) (36). `code/pairs.py` and `code/pairs_mixed.py` check this.

## 3. All placements of two graphs

As in section 3 of [the hexagon proof](proof-hexagons-4-colours.md): `code/place.hpp` lists all edge-disjoint placements of
the two graphs up to symmetry, and an exact count, made without symmetry groups, confirms for each pair that none is
missing.

## 4. No placement can be completed

For each placement `code/mixed.cpp` decides whether R = A ∪ D is possible. It brings in the 19 vertices one at a time and
tries every way to share the edges from the new vertex to the earlier ones between A and D. A choice is dropped when

- it closes a forbidden cycle in A or in D;
- the first k vertices carry more edges of A or of D than a graph on k vertices without that cycle can have;
- D gets more than |R| − m edges, where m is the least size of A in the table; or
- in cases 1 (i) and 1 (ii), it breaks the choice of 3 or 2 five-vertex sets that must carry at least 9 edges of A
  (Lemma 3). All choices of such sets in R are tried.

**Result [computer].**

| case | pairs of types | placements up to symmetry | completed |
|---|---|---|---|
| 1 (i) | 9,911 | 11,352,605 | 0 |
| 1 (ii) | 1,396 | 208,035 | 0 |
| 1 (iii) | 36 | 1,437 | 0 |
| 2 | 1,396 | 208,035 | 0 |

The counts for each pair are in [results/mixed/](results/mixed/). No placement can be completed, so neither colouring
exists. ∎

## What the proof rests on

The programs in `code/`, nauty (canonical forms and automorphism groups), the compiler, and the known values quoted in
section 1. It is not formalised and not peer reviewed. Whether the two numbers are 18 or 19 is not decided here.
