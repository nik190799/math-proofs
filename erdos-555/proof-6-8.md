# R(C₆, C₆, C₈) = 13 and R(C₆, C₈, C₈) = 15

Write R(H₁, H₂, H₃) for the least N such that every colouring of the edges of K_N with colours 1, 2, 3 contains, for
some i, a copy of H_i in colour i.

**Theorem.**

1. R(C₆, C₆, C₈) = 13.
2. R(C₆, C₈, C₈) = 15.

Radziszowski's survey *Small Ramsey Numbers* (DS1.18, 2026) gives no value for these numbers, and we know of no other
source for one.

The proof is computer-assisted. Steps marked **[computer]** are finite computations done by
[verify-6-8.sh](verify-6-8.sh) with the programs in [code/](code/); steps marked **[by hand]** are proved here. "C₆-free"
means without a 6-cycle as a (not necessarily induced) subgraph, and likewise for C₈. A C₆-free graph is *edge-maximal*
if adding any further edge on the same vertices creates a 6-cycle. A set of edges *splits* into two classes if it is the
disjoint union of two graphs of the stated kinds.

## 1. Lower bounds

[data/colouring-12-668.txt](data/colouring-12-668.txt) colours the 66 edges of K₁₂ with classes of 21, 19 and 26 edges; the
first two have no 6-cycle and the third has no 8-cycle. [data/colouring-14-688.txt](data/colouring-14-688.txt) colours the 91
edges of K₁₄ with classes of 25, 36 and 30 edges; the first has no 6-cycle and the other two have no 8-cycle
**[computer]**. Each file has one line per colour, with the neighbour bitmasks of the vertices 0, 1, 2, …
Hence R(C₆, C₆, C₈) ≥ 13 and R(C₆, C₈, C₈) ≥ 15.

## 2. Two general remarks

**Lemma 1 [by hand].** In a colouring of K_N without the forbidden cycles, colour 1 is contained in an edge-maximal C₆-free
graph M, and the edges outside M split into a class of colour 2 and a class of colour 3, each without its forbidden cycle.

*Proof.* Add edges to colour 1 as long as no 6-cycle appears. The edges outside the result M have colours 2 and 3, and
subgraphs of these classes have no forbidden cycle either. ∎

**Lemma 2 [by hand].** If M is a subgraph of H and the edges outside H do not split, then the edges outside M do not split.

*Proof.* Every edge outside H is outside M; restrict the two classes. ∎

Whether the edges outside H split is a satisfiability question: one true/false variable for each such edge, and for each
forbidden cycle the condition that its edges are not all in the same class. It is decided by the SAT solver CaDiCaL. The
solver Glucose was also run on these questions and gives the same answers.

## 3. R(C₆, C₆, C₈) ≤ 13

**Lemma 3 [computer].** Up to isomorphism there are 4,102,549 C₆-free graphs on 13 vertices, and 6,324 of them are
edge-maximal. Each of the 6,324 is isomorphic to a subgraph of one of the 72 graphs in
[data/covers-13-hexagon.txt](data/covers-13-hexagon.txt).

**Lemma 4 [computer].** For none of the 72 graphs H do the edges of K₁₃ outside H split into a C₆-free and a C₈-free graph.

By Lemmas 1 to 4 no colouring of K₁₃ exists, so R(C₆, C₆, C₈) ≤ 13. ∎

## 4. R(C₆, C₈, C₈) ≤ 15

**Lemma 5.** Every C₆-free graph G on 14 vertices has a vertex of degree at most 4.

*Proof.* **[computer]** A C₆-free graph on 13 vertices has at most 30 edges, and each one with 30 edges has a vertex of
degree more than 5. **[by hand]** Let d ≥ 5 be the smallest degree of G. Then G has at least 7d edges, and removing a vertex
of degree d leaves at least 6d ≥ 30 edges on 13 vertices. So d = 5 and equality holds throughout, which means that G is
regular of degree 5. Then the graph left on 13 vertices has 30 edges and no vertex of degree more than 5, a
contradiction. ∎

**Lemma 6 [computer].** Up to isomorphism there are 23,638 edge-maximal C₆-free graphs on 14 vertices.

*How they are listed.* By Lemma 5 each arises from one of the 4,102,549 graphs of Lemma 3 by adding a vertex of smallest
degree, with 1 to 4 neighbours (an edge-maximal graph has no isolated vertex). All these extensions are formed.

**Lemma 7 [computer].** All but two of the 23,638 graphs are isomorphic to subgraphs of the 78 graphs in
[data/covers-14-hexagon.txt](data/covers-14-hexagon.txt). For none of these 78 graphs H do the edges of K₁₄ outside H split
into two C₈-free graphs.

**Lemma 8 [computer].** For the two other graphs M₁ and M₂, each with 25 edges, the 66 edges outside split into two C₈-free
graphs in exactly 2 ways and exactly 1 way, up to exchanging the two classes. These three splits are in
[data/splits-14.txt](data/splits-14.txt): the number 14, then for each pair i < j in lexicographic order 1 or 2 for the class,
or 0 for an edge of M₁ or M₂.

**Lemma 9 [computer].** Take one of the three splits, give its 66 edges the colours 2 and 3 accordingly, and add a 15th
vertex. The other 25 + 14 edges cannot be coloured with colours 1, 2, 3 so that colour 1 has no 6-cycle and colours 2 and 3
have no 8-cycle.

*How it is checked.* By plain backtracking, with fewer than 100 search nodes for each split (`code/grow.cpp`).

*End of the proof [by hand].* Suppose K₁₅ has a colouring without the forbidden cycles. Remove one vertex. By Lemma 1, colour
1 on the remaining 14 vertices lies in an edge-maximal C₆-free graph M, and the edges outside M split into two C₈-free
classes given by colours 2 and 3. By Lemmas 2, 6 and 7, M is M₁ or M₂, and by Lemma 8 the colours outside M are one of the
three splits, up to exchanging colours 2 and 3. Lemma 9 excludes this. So R(C₆, C₈, C₈) ≤ 15. ∎

## What the proof rests on

The programs, nauty (`geng` for the graphs on 13 vertices, `shortg` for removing isomorphic copies), the compiler, and the
SAT solvers; no proof logs of the solvers are included. It is not formalised and not peer reviewed.
