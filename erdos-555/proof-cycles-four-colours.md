# Long even cycles in four colours: R₄(C₂ₙ) = 6n + o(n)

## 1. Result

R_k(C_{2n}) is the least N such that every colouring of the edges of the complete graph K_N with k colours contains a cycle C_{2n} with 2n edges, all of one colour. P_m is the path with m points.

**Theorem 1.** R_4(C_{2n}) = 6n+o(n) as n → ∞. Also R_4(P_m) = 3m+o(m) as m → ∞.

The proof is partly by hand and partly by computer. The computer part is a finite search tree. Every end of a branch comes with a certificate in integers, and the checking programs use integers only.

**What was known.**

- *Three colours.* R_3(C_{2n}) = 4n+o(n) (A. Figaj and T. Łuczak, The Ramsey number for a triple of long even cycles, J. Combin. Theory Ser. B 97, 2007), and exactly 4n for all large n (F. S. Benevides and J. Skokan, The 3-colored Ramsey number of even cycles, J. Combin. Theory Ser. B 99, 2009).
- *Four colours, upper bound.* R_4(C_{2n}) ≤ 7n+o(n) (C. Knierim and P. Su, Improved bounds on the multicolor Ramsey numbers of paths and even cycles, Electron. J. Combin. 26(1), 2019, P1.26, arXiv 1801.04128; for k colours their factor is 2k-1). The page [proof-cycles-even-colours.md](proof-cycles-even-colours.md) has a slightly smaller factor.
- *The same value, claimed earlier.* C. Qiao, Z. Lu and Q. Ying, [The Asymptotic Four-Colour Ramsey Number of Even Cycles](https://github.com/Conrules/the-asymptotic-four-colour-ramsey-number-of-even-cycles), posted on 6 December 2026, before this page, state R_4(C_{2n}) = (6+o(1))n, also with the help of a computer. We learned of it only after this page was published on 25 December 2026. The proof below was found independently of it. We have not checked their proof.
- *Four colours, lower bound.* R_4(C_{2n}) ≥ 6(n-1)+2 (Sun Yongqi, Yang Yuansheng, Xu Feng and Li Bingxi, New lower bounds on the multicolor Ramsey numbers R_r(C_{2m}), Graphs Combin. 22, 2006). A construction with 6(n-1) points is in Section 1 of [proof-cycles-several-even.md](proof-cycles-several-even.md). In it every component of every colour has fewer than 2n points, or it has n-1 points that together meet all its edges. So it has no path P_{2n} of one colour either.
- *Expected value.* It is conjectured that R_k(P_m) = (k-1)m+o(m) for every k ≥ 3 (stated in arXiv 2611.15376, Section 5). (Added on 1 January 2027: this is false for every sufficiently large number of colours, see [proof-cycles-many-colours.md](proof-cycles-many-colours.md).) For even cycles the same constructions suggest R_k(C_{2n}) = 2(k-1)n+o(n). Theorem 1 is the case k = 4. For 5 ≤ k ≤ 19 the same authors claimed it on 22 December 2026 ([A Finite Model for the Multicolor Ramsey Numbers of Long Even Cycles and Paths](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths)); we have not checked that proof.

Theorem 1 is about n → ∞. It gives no explicit n, and it does not give the exact value for large n. (Added on 2 January 2027: the exact value for large n is on the page [proof-cycles-four-colours-exact.md](proof-cycles-four-colours-exact.md).)

**Fractional covers and systems.** A fractional cover of a graph gives every point a number ≥ 0 such that the two numbers at every edge add up to at least 1. Let ν∗ be the least possible sum. It is well known that a cover with sum ν∗ can be chosen with values in {0, 1/2, 1}. Let ν ≥ 1 be real. An *s-system of capacity ν* is a finite set P in which every pair of different points has exactly one of s colours, such that ν∗(K) ≤ ν for every component K of the graph of the pairs of one colour.

**Theorem 2.** Every 4-system of capacity ν has at most 6ν+1 points. Every 3-system of capacity ν has at most 4ν+1 points.

*Theorem 2 implies Theorem 1.* Lemma 1 of [proof-cycles-several-even.md](proof-cycles-several-even.md), without odd colours and with B = 6, says: if for every ε' > 0 all 4-systems of sufficiently large capacity ν have at most (6+ε')ν points, then R_4(C_{2n}) ≤ (6+ε)n for every ε > 0 and all large n. Its proof uses the regularity lemma and connected matchings, a method of Łuczak. The lower bound is the one above. For paths, P_{2n-1} and P_{2n} lie in C_{2n}, and the lower bound holds for P_{2n}. As R_4(P_m) does not decrease in m, the statement for paths follows. ∎

The rest of this page proves Theorem 2. The part on three colours is needed for four colours. (For cycles it gives the known value 4n+o(n).)

## 2. Types

Let s ≥ 1 be the number of colours. A *type* x gives every colour c a *label* and a *value* x_c in {0, 1/2, 1}. An *entry* of x is one of these s pairs. An entry with the value 1 is a *hub*, with 1/2 a *half*, with 0 a *zero*. Two types x and y are *compatible through c* if they have the same label in c and x_c+y_c ≥ 1. They are *compatible* if this holds for some c. A finite set P of types is *legal* if any two different types of P are compatible, and every type of P is compatible with itself, that is, it has a value ≥ 1/2. Labels of different colours have nothing to do with each other.

Let w give every type of a legal set P a weight w_x ≥ 0. The *load* of a label of colour c is the sum of w_x·x_c over the types with this label. We always require that all loads are at most 1. The *value* of (P, w) is T = Σ w_x. Let M(s) be the supremum of T over all legal sets and such weights.

**Lemma 1.** Every s-system of capacity ν has at most M(s)·ν+1 points.

*Proof.* Give every component of every colour a cover with values in {0, 1/2, 1} and the sum ν∗ ≤ ν. The type of a point has in colour c the component of the point as label and its number in the cover as value. If two different points have a pair of colour c, they lie in one component of colour c, and their two numbers add up to at least 1. So their types are compatible. Two points with only zeros would not be compatible, so there is at most one such point. Remove it. Give every type the weight (number of points of this type)/ν. All loads are at most 1. If a type belongs to one point only, it still has a value ≥ 1/2. So the set of types is legal, and the number of points left is ν·T. ∎

So Theorem 2 follows from

**Theorem 3.** M(3) ≤ 4 and M(4) ≤ 6.

Both are equalities: there are legal sets with these values. For s = 3 take the 4 points of the affine plane of order 2, with the 3 directions as colours, the lines as labels, all values 1/2 and all weights 1. For s = 4 one of them has 9 types, the points of the affine plane of order 3, with the 4 directions as colours, the lines as labels, all values 1/2 and all weights 2/3. Another one comes from the construction above.

Restricting a legal set to fewer colours is used below: let D be a set of d colours, and let S be a set of types of P, any two of which are compatible through a colour of D, and each of which has a value ≥ 1/2 in D. Then the types of S, restricted to D, form a legal set (types that become equal are joined and their weights are added). So

(1) w(S) ≤ M(d).

**M(1) = 2 and M(2) ≤ 3.** For s = 1 all types have the same label, and T is at most twice its load. So M(1) ≤ 2. The bound M(2) ≤ 3 is proved at the end of Section 3.

## 3. A minimal counterexample

Let s ≥ 2 and let t ≥ 2s-2 be a number with M(s) > t. Among all pairs (P, w) with value greater than t choose one such that

(number of types, number of hubs, number of halves, number of labels in use)

is smallest in the lexicographic order. Here every entry of every type counts. Replace w by an optimal vertex of the linear program for P. By minimality all weights are positive. Call such a pair *minimal*, and let T > t be its value. For a label K let H_K, Q_K and I_K be the total weights of its hubs, halves and zeros. So

(2) 2H_K+Q_K ≤ 2, H_K ≤ 1 and H_K+Q_K ≤ 2-H_K.

**Lemma 2.** If K has a hub, then H_K+Q_K+I_K > 2, and so I_K > H_K.

*Proof.* Change all values at K to 1/2. All types with the label K are now compatible through K. So the set stays legal (types that become equal are joined), and it has fewer types or fewer hubs. By minimality a load is now greater than 1, that is, (H_K+Q_K+I_K)/2 > 1. Subtract 2H_K+Q_K ≤ 2. ∎

**Lemma 3.** Two labels of the same colour have loads with a sum greater than 1.

*Proof.* Otherwise make them one label. Pairs stay compatible, all loads are at most 1, and there are fewer labels (or fewer types, if two types become equal). ∎

**Lemma 4 (witnesses).** Let s ≥ 3, let x be in P and x_c > 0. If x_c = 1/2, suppose that x has another positive value. Then P contains a type y with the same label in c, with y_c = 1-x_c, such that x and y are compatible through no colour other than c.

*Proof.* Lower x_c by 1/2. No load grows, and x still has a value ≥ 1/2. If x becomes equal to another type of P, join the two; the number of types falls. Otherwise the number of hubs falls, or it stays and the number of halves falls. By minimality the new set is not legal. So some y in P with y ≠ x was compatible with x, and it is not any more. It was compatible with x through c only, and x_c+y_c = 1. ∎

For types x and y let t(x, y) be the number of colours through which they are compatible. Put E(x) = Σ_y w_y·(t(x, y)-1), where y = x is included. Then E(x) ≥ 0. Let n_c(x) be the total weight of the types that are compatible with x through c. If K is the label of x in c, then n_c(x) is H_K+Q_K+I_K, H_K+Q_K or H_K, if x_c is 1, 1/2 or 0. And

(3) Σ_c n_c(x) = T+E(x).

**Lemma 5.** A type without a hub has at most one zero.

*Proof.* Let x have no hub and z zeros. By (2) and (3), T ≤ 2(s-z)+z = 2s-z. As T > 2s-2, we get z ≤ 1. ∎

**Lemma 6.** Let #H(x) be the number of hubs of x, and let sl(x) be the sum of 2-H_K-Q_K over the labels K at which x is a half. Then

Σ_x w_x·(2s-T-#H(x)-E(x)-sl(x)) = Σ_K [H_K·(1-H_K-Q_K)+2I_K·(1-H_K)] ≥ Σ_K H_K·(3-3H_K-Q_K).

*Proof.* Multiply (3) by w_x and add. This gives T²+Σ_x w_x·E(x) = Σ_K [(H_K+Q_K)²+2H_K·I_K]. Also s·T = Σ_K (H_K+Q_K+I_K), Σ_x w_x·#H(x) = Σ_K H_K and Σ_x w_x·sl(x) = Σ_K Q_K·(2-H_K-Q_K). Put this together to get the equation. For the inequality use I_K ≥ H_K at labels with a hub (Lemma 2). At labels without a hub the left side is 2I_K ≥ 0 and the right side is 0. ∎

**Lemma 7 (Füredi).** If no type of P has a hub or a zero, then T ≤ 2s-2.

This is the case of an s-partite intersecting hypergraph in Z. Füredi, Maximum degree and fractional matchings in uniform hypergraphs, Combinatorica 1, 1981. *Proof.* As w is a vertex with p = |P| positive weights, there are at least p labels with load 1, that is, with total weight 2. By (3), T+(s-1)w_x ≤ 2s for every x. If one of the labels with load 1 has at most s-1 types, then some w_x ≥ 2/(s-1), and T ≤ 2s-2. Otherwise each of them has at least s types. There are only sp entries in total. So there are exactly p labels with load 1, each has exactly s types, and there are no other labels. So T is twice the number of labels of a colour, an even integer. Moreover some w_x ≥ 2/s, so T < 2s. Hence T ≤ 2s-2. ∎

As T > 2s-2, Lemma 7 says that a minimal P has a hub, or a type without hubs and with exactly one zero.

**Lemma 8 (the root).** Suppose that every type of P without a hub has only halves. Then P contains a type x with exactly one hub, say at the label K, such that

Σ_y w_y·t(x, y) - Σ_L (H_L+Q_L) - 3H_K - Q_K ≤ 2s-4-2a.

Here a is the number of halves of x and L runs over the labels of these halves.

*Proof.* For a type with only halves, 2s-T-E(x)-sl(x) = 0 by (3). So such types contribute 0 to the left side in Lemma 6. By Lemma 7 there are types with hubs. The right side of Lemma 6 is the sum of w_x·(3-3H_K-Q_K) over all types x and all their hubs K. So there is a type x with hubs such that

2s-T-#H(x)-E(x)-sl(x) ≥ Σ (3-3H_K-Q_K), summed over the hubs K of x.

The right side is ≥ 0 by (2). As T > 2s-2, x has exactly one hub, and T+E(x)+sl(x)+3-3H_K-Q_K ≤ 2s-1. Now T+E(x) = Σ_y w_y·t(x, y) and sl(x) = 2a-Σ_L (H_L+Q_L). ∎

**Lemma 9.** The type x of Lemma 8 has at least one zero.

*Proof.* Write the sum of w_y·t(x, y) as in (3). Lemma 8 gives I_K+Σ H_L ≤ 2s-4-2a+2H_K, where L runs over the labels of the zeros of x. If a = s-1, the right side is 2H_K-2 ≤ 0. But I_K > H_K > 0 by Lemma 2. ∎

*Proof of M(2) ≤ 3.* Suppose M(2) > 3 and take s = 2 and t = 3. As in Lemma 5, a type without a hub and with z zeros has T ≤ 4-z, so z = 0. In Lemma 6 types with only halves contribute 0, and types with hubs contribute less than 0, because 2s-T-#H(x) < 4-3-1 = 0. The right side is ≥ 0. So there are no hubs, and Lemma 7 gives T ≤ 2. This is a contradiction. (Lemmas 2, 3, 5, 6 and 7 hold for s = 2.) ∎

## 4. The search

Let s = 3 and t = 4, or s = 4 and t = 6. We show that no minimal pair exists. For s = 4 the bound M(3) ≤ 4 is used, so s = 3 comes first.

By Lemmas 5, 8 and 9 a minimal set contains, up to the order of the colours, one of the following types, its *root*. We write a type by its values, h for 1/2.

- s = 3: hh0; or, if there is no type hh0, a type 100 or 1h0 with the inequality of Lemma 8.
- s = 4: hhh0; or, if there is no type hhh0, a type 1000, 1h00 or 1hh0 with the inequality of Lemma 8.

**Nodes.** At a node of the tree there is a list F of types that are assumed to be in P, the root first. The labels of the types in F have names. A *pattern* gives every colour a value and a label, which is either a name or the sign ∗ for "some label without a name". Every type of P has exactly one pattern. The node has a list A of patterns that are still possible for the types of P. It starts with all patterns that are compatible with the root through a named label, have a positive value, and are allowed by Lemma 5 and by the case (no type hh0 or hhh0, when these are excluded).

**Branching.** Take a pattern y in A. In the first branch P contains a type of the pattern y. This type joins F, its labels without a name get names, and the patterns in A are refined: in every colour with a new name, a pattern with the label ∗ is replaced by two patterns, one with the new name and one with ∗, where ∗ now means a label that still has no name. Of the refined patterns only those are kept that are compatible with the new type through a named label. When this branch is closed, y may be deleted from A. Also every image of y under a permutation of the colours together with a renaming of labels that fixes every type of F may be deleted.

*Why this is right.* Let D be the set of the patterns deleted so far by this rule at the node and at the nodes above it. We claim at each node: no minimal P contains F and avoids D. Suppose that a minimal P contains F, avoids D, and contains a type of the pattern σ(y), where σ fixes all types of F. Then the image of P under the inverse of σ is again minimal, it contains F and a type of the pattern y, and the inequality of Lemma 8 for the root still holds, because σ fixes the root. It also avoids D. Indeed, the sets deleted earlier at the same node are unions of orbits of the same group. Those deleted higher up are unions of orbits of a larger group, because there F was smaller. So this image was excluded in the first branch.

**Deleting patterns without a witness.** By Lemma 4 every entry with a positive value (except a half of a type whose other values are all 0) needs a witness in P. A pattern z can be a witness for the entry (label, v) of a pattern y in the colour c, if z has the same label (a name or ∗) and the value 1-v in c, and if there is no other colour in which y and z have the same named label and values with a sum of at least 1. If no pattern in A can be a witness for some entry of a pattern, this pattern is deleted. This is repeated as long as possible. If a type of F is deleted in this way, the node is closed.

**Certificates.** The other ends are closed by linear programming duality. The unknowns are the total weights w_j ≥ 0 of the patterns j in A. The following inequalities hold:

- L: the load of a named label is at most 1.
- T: H+Q+I ≥ 2 for a named label with a hub in F (Lemma 2).
- Q: H-I ≤ 0 for a named label. U: the same for the sum over all labels of one colour without a name (Lemma 2).
- R: the loads of two named labels of one colour add up to at least 1 (Lemma 3).
- M: for a set C of d colours with 0 < d < s, the types that have the value 0 in all colours of C have total weight at most M(s-d), by (1). Here the bounds 2, 3 and 4 for M(1), M(2) and M(3) are used.
- O: the inequality of Lemma 8 for the root. It is not used for the roots hh0 and hhh0.

A certificate gives some of these inequalities integer multipliers > 0. Write all of them with the sign ≤, multiply and add. If every pattern of A gets a coefficient ≥ m > 0 and the right side is r, then m·T ≤ r. The node is closed if r ≤ t·m, because T > t. It is also closed if all coefficients are ≥ 0 and r < 0.

**Result of the check.** All branches close. The numbers of nodes are

| s | t | root | branches at the root | nodes |
|---|---|---|---|---|
| 3 | 4 | hh0 | 0 | 1 |
| 3 | 4 | 100 | 3 | 4 |
| 3 | 4 | 1h0 | 6 | 19 |
| 4 | 6 | hhh0 | 20 | 25025 |
| 4 | 6 | 1000 | 15 | 6564 |
| 4 | 6 | 1h00 | 24 | 78141 |
| 4 | 6 | 1hh0 | 36 | 216707 |

So there is no minimal pair. Hence M(3) ≤ 4 and M(4) ≤ 6. This proves Theorem 3, Theorem 2 and Theorem 1. ∎

## 5. Checking

The certificates are in [data/four-colours/](data/four-colours/), one compressed text file per piece of the tree. Two programs check them. They were written separately and do not share code:

    python3 code/cycles_four_colours_check.py data/four-colours/*.gz     # needs numpy, about 6 minutes on one core
    g++ -O3 -o check code/cycles_four_colours_check.cpp && ./check data/four-colours/*.gz     # about 3 minutes

Both rebuild the lists of patterns, the refinements, the symmetries and the witness rule from the rules above. They read from the files only which pattern is branched on and the multipliers. They work with integers only. They also check that the pieces together contain every branch at every root, and that all seven roots are there. The program that found the tree is [code/cycles_four_colours_search.cpp](code/cycles_four_colours_search.cpp). The proof does not depend on it.

*Lines of a file.* The first line `H s 10000t root row excluded` names the case (row is 2 if the inequality O may be used). `B y` opens the branch in which P contains a type of the pattern y. `S y` stands for a branch that is in another piece. `P` closes a node by a certificate with entries like `L0,1:3` (inequality L, colour 0, label 1, multiplier 3). `X` closes a node by the witness rule. `W i c` is a hint: the branches that follow are possible witnesses for the entry c of the type i of F. `END` ends a piece. In a pattern, a letter is a named label, `*` is a label without a name, and 0, h, 1 are the values.

*What could be wrong.* The programs check Section 4 only. The hand part is Sections 2 and 3, Lemma 1 of the page proof-cycles-several-even.md with the statements of other pages that its proof uses, and the reasons given in Section 4.

This text has not been peer reviewed, and no human expert has read it. It is not formalised in Lean.

Worked out with the help of an AI assistant.
