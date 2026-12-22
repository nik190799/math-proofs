# R(C₄, C₈, C₈) = 13

Write R(H₁, H₂, H₃) for the least N such that every colouring of the edges of K_N with colours 1, 2, 3 contains, for
some i, a copy of H_i in colour i.

**Theorem.** R(C₄, C₈, C₈) = 13.

Radziszowski's survey *Small Ramsey Numbers* (DS1.18, 2026) gives no value for this number, and we know of no other
source for one.

The proof is computer-assisted. Steps marked **[computer]** are finite computations done by
[code/three_colours.py](code/three_colours.py); steps marked **[by hand]** are proved here. "C₄-free" means without a
4-cycle as a (not necessarily induced) subgraph, and likewise for C₈.

## 1. Twelve vertices are not enough

[data/colouring-12.txt](data/colouring-12.txt) is a colouring of the 66 edges of K₁₂: one line per colour, 12 neighbour
bitmasks for the vertices 0, …, 11. The classes have 19, 21 and 26 edges. The first has no 4-cycle, the other two have no
8-cycle **[computer]**. Hence R(C₄, C₈, C₈) ≥ 13.

## 2. Thirteen vertices are enough

Suppose the edges of K₁₃ are the disjoint union of a C₄-free class D and two C₈-free classes A and B.

**Lemma 1 [by hand].** We may assume that D is edge-maximal, that is, adding any further edge to D creates a 4-cycle.

*Proof.* As long as some edge outside D can be added to D without creating a 4-cycle, move it from A or B to D. Removing
edges from A or B creates no 8-cycle. ∎

**Lemma 2 [computer].** Up to isomorphism there are 1,116,403 C₄-free graphs on 13 vertices, and 3,012 of them are
edge-maximal.

**Lemma 3 [by hand].** Let D be a subgraph of H. If the edges of K₁₃ outside H are not the union of two C₈-free graphs,
then neither are the edges outside D.

*Proof.* Every edge outside H is outside D, and a subgraph of a C₈-free graph is C₈-free. ∎

**Lemma 4 [computer].** Each of the 3,012 graphs of Lemma 2 is isomorphic to a subgraph of one of the 21 graphs in
[data/covers-13.txt](data/covers-13.txt) (one graph per line, 13 neighbour bitmasks).

**Lemma 5 [computer].** For none of these 21 graphs H are the edges of K₁₃ outside H the union of two C₈-free graphs.

*How it is checked.* Take one true/false variable for each edge outside H. For each 8-cycle made of such edges, demand
that its variables are neither all true nor all false. A satisfying assignment is the same as a split into two C₈-free
classes. The SAT solver CaDiCaL reports that each of the 21 systems is unsatisfiable. The solver Glucose gives the same
answer.

By Lemmas 1 to 5 no such colouring of K₁₃ exists, so R(C₄, C₈, C₈) ≤ 13. ∎

## What the proof rests on

The program, nauty's `geng` for the list of C₄-free graphs, and the SAT solvers; no proof logs of the solvers are
included. It is not formalised and not peer reviewed.
