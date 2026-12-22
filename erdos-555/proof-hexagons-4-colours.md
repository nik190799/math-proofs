# Every 4-colouring of the lines of K₁₉ contains a one-colour hexagon

**Theorem.** If the 171 edges of K₁₉ are coloured with 4 colours, some colour contains a 6-cycle C₆.
Hence R₄(C₆) = R(C₆, C₆, C₆, C₆) ≤ 19.

With the known lower bound R₄(C₆) ≥ 18 this leaves R₄(C₆) ∈ {18, 19}. The best published bounds we know are
18 ≤ R₄(C₆) ≤ 20 (Zhang, Sun and Wu, *On the four color Ramsey numbers for hexagons*, Ars Combin. 111 (2013)
515–522; listed in Radziszowski's survey *Small Ramsey Numbers*, DS1.18, 2026).

The proof is computer-assisted. Steps marked **[computer]** are finite computations done by the programs in
[code/](code/); steps marked **[by hand]** are proved here. "Hexagon-free" means without a 6-cycle as a
(not necessarily induced) subgraph.

## 1. Dense hexagon-free graphs on 19 points

**Lemma 1 [computer].** A hexagon-free graph on 19 vertices has at most 44 edges. Up to isomorphism there are
8 with 44 edges, 170 with 43 edges and 2288 with 42 edges.

The graphs are in [data/graphs-43.txt](data/graphs-43.txt) (178 graphs with 43 or 44 edges) and
[data/graphs-42.txt](data/graphs-42.txt). `code/lists.cpp` generates them as follows.

- *2-connected graphs.* Remove a vertex v of least degree d. The rest H is connected and has at most d end
  blocks. Conversely v may be joined to any d-set of H in which no two vertices are joined by a path of
  length 4.
- *Connected graphs with a cut vertex* are glued from an end block and the rest.
- *Edge thresholds.* Only graphs with enough edges to matter later are kept. The program asserts, with the
  maxima it has itself found, that each list it uses is complete down to the number of edges needed; also that
  5(n−2) ≥ 2·ex(n−1), which gives d ≤ 5.
- *Disconnected graphs.* The maxima found on 1, …, 18 vertices are
  0, 1, 3, 6, 10, 11, 13, 16, 20, 21, 23, 26, 30, 31, 33, 37, 40, 41. So a disconnected hexagon-free graph on
  19 vertices has at most max ex(a) + ex(19−a) = 41 edges, and none is missing from the lists.

## 2. The sizes of the colour classes

Suppose K₁₉ has a 4-colouring without a one-colour hexagon, with classes of a ≥ b ≥ c ≥ d edges. Then
a + b + c + d = 171 and a ≤ 44.

**Lemma 2 [by hand].** Either c ≥ 43, or c = 42, a = 44 and b ≥ 43.

*Proof.* If c ≤ 42 then a + b ≥ 171 − 84 = 87, so a = 44 and b ≥ 43. Then c + d ≥ 171 − 88 = 83, so c ≥ 42. ∎

So the colouring contains two edge-disjoint copies G₁, G₂ of graphs from the list of 178, and the remaining
edges R = K₁₉ − G₁ − G₂ split as R = A ∪ D with A, D edge-disjoint and hexagon-free, where

- (main case) |A| ≥ 43, all three of G₁, G₂, A being in the list of 178; or
- (second case) |A| = 42, and one of G₁, G₂ has 44 edges.

**Pairs to test [computer].** Number the 178 graphs 0, …, 177. In the main case it is enough to treat pairs of
types from a set P such that any three types, repeats allowed, contain a pair in P, because the roles of G₁, G₂
and A can be exchanged. [data/pairs-main.txt](data/pairs-main.txt) is such a set, with 10,819 pairs. In the second
case all 1,396 pairs with a 44-edge graph are needed; they are in [data/pairs-44.txt](data/pairs-44.txt).
`code/pairs.py` checks both statements.

## 3. All placements of two graphs

For a pair (i, j), `code/place.hpp` lists all edge-disjoint placements of graph j on the vertices of graph i, up
to Aut(i) × Aut(j).

**Completeness check [computer].** Let N be the number of bijections of the 19 vertices that carry graph j to a
graph edge-disjoint from graph i. By the orbit–stabiliser theorem

  N = Σ |Aut(i)|·|Aut(j)| / |stabiliser|,

summed over the classes. N is computed separately by dynamic programming, without using symmetry groups, and
compared with the sum over the classes that were listed, in exact integers. As the listed classes are pairwise
inequivalent, equality shows that none is missing. It holds for all 12,215 pairs.

## 4. No placement can be completed

**Lemma 3 [computer].** Every graph with 43 or 44 edges in the list has at least 3 five-vertex sets that carry at
least 9 edges, every graph with 42 edges has at least 2, and two such sets in one graph share at most one vertex.
(`code/five_sets.py`.)

So for a placement with remainder R, the class A contains 3 (main case) or 2 (second case) five-vertex sets of
this kind. `code/split.hpp` runs through all choices of such sets in R, with their at most one missing edge, puts
their edges into A, and then decides by complete case distinction whether R = A ∪ D is possible with A, D
hexagon-free and |A| ≥ 43 (main case) or |A| ≥ 42 (second case). An uncoloured edge is forced into one class when
it would close a hexagon in the other. If no edge is forced, both choices are tried.

**Result [computer].**

| case | pairs of types | placements up to symmetry | completed |
|---|---|---|---|
| main case, \|A\| ≥ 43 | 10,819 | 11,513,111 | 0 |
| second case, \|A\| = 42 | 1,396 | 208,035 | 0 |

The counts for each pair are in [results/](results/). No placement can be completed, so the colouring does not
exist. ∎

## What the proof rests on

The computation relies on the programs in `code/`, on nauty (canonical forms and automorphism groups), and on the
compiler. It is not formalised and not peer reviewed. The value of R₄(C₆) itself, 18 or 19, is not decided here.
