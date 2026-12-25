# Four colours, four long even cycles of any lengths

Worked out with the help of an AI assistant. No human expert has read this proof yet.

## 1. Result

For integers 2 ≤ a ≤ b ≤ c ≤ d let R(C_{2a}, C_{2b}, C_{2c}, C_{2d}) be the least N such that every colouring of the edges of the complete graph K_N with the colours 1, 2, 3, 4 contains a cycle C_{2a} of colour 1, a C_{2b} of colour 2, a C_{2c} of colour 3 or a C_{2d} of colour 4. (All edges of the cycle have this colour.) The order of the lengths plays no role for this number. For real numbers 0 ≤ a ≤ b ≤ c ≤ d put

G(a, b, c, d) = S+max(d, a+b, min(a+c, 2a+b, 2d-b)), where S = a+b+c+d.

**Theorem 1.** For every ε > 0 there is a number n_0(ε) such that for all integers 2 ≤ a ≤ b ≤ c ≤ d with d ≥ n_0(ε)

G(a, b, c, d)-6 ≤ R(C_{2a}, C_{2b}, C_{2c}, C_{2d}) ≤ G(a, b, c, d)+εd.

The lower bound holds for all integers 2 ≤ a ≤ b ≤ c ≤ d.

**Corollary (paths).** The same two bounds hold, under the same conditions, for the Ramsey number R(P_{2a}, P_{2b}, P_{2c}, P_{2d}) of paths with 2a, 2b, 2c and 2d points. *Proof.* C_{2l} contains P_{2l}, so the upper bound holds. The colourings of Section 2 contain no path P_{2l} either: a path with 2l points has l disjoint edges, so it has at least 2l points and is not covered by l-1 points. ∎

So for fixed real numbers 0 < k_1 ≤ k_2 ≤ k_3 ≤ k_4 and lengths a, b, c, d = ⌊k_1 n⌋, ..., ⌊k_4 n⌋ the Ramsey number is (G(k_1, k_2, k_3, k_4)+o(1))n. This is the leading term for all proportions. The shorter cycles may also have a length that is small compared with d, or bounded. The error εd is always relative to the longest length. The maximum in G has the following values.

| case (always a ≤ b ≤ c ≤ d) | leading term |
|---|---|
| d ≥ a+c or d ≥ 2a+b | a+b+c+2d |
| 2d ≤ a+2b | 2a+2b+c+d |
| c ≤ a+b, d ≤ a+c, 2d ≥ a+b+c | 2a+b+2c+d |
| c ≥ a+b, d ≤ 2a+b | 3a+2b+c+d |
| a+2b ≤ 2d ≤ a+b+c | a+c+3d |

*Examples.* For lengths in the proportion 1:1:1:1 the leading term is 6n, for 1:1:2:2 it is 9n, for 1:2:2:3 it is 11n, and for 2:2:3:3 it is 14n.

**What we do not claim.**

- The number n_0(ε) is not explicit, because the proof uses the regularity lemma.
- This is the leading term only. We do not give the exact value for large lengths.

The proof is partly by hand and partly by computer. The computer part is a finite set of finite search trees (49 or 53) for each of five regions of proportions. Every step of these trees is written to certificate files, and a separate checking program, which uses integers only, tests them.

**What was known.**

- *Three even cycles of different lengths.* For all a_1, a_2, a_3 > 0 the Ramsey number of the three cycles with 2⌊a_i n⌋ edges is (a_1+a_2+a_3+max{a_1, a_2, a_3}+o(1))n (A. Figaj and T. Łuczak, The Ramsey number for a triple of long even cycles, J. Combin. Theory Ser. B 97, 2007).
- *Four even cycles of the same length.* The value 6n+o(n) for four cycles C_{2n} was claimed on 6 December 2026 by C. Qiao, Z. Lu and Q. Ying ([The Asymptotic Four-Colour Ramsey Number of Even Cycles](https://github.com/Conrules/the-asymptotic-four-colour-ramsey-number-of-even-cycles)). Our own proof is on the page [proof-cycles-four-colours.md](proof-cycles-four-colours.md).
- *Three equal lengths and one other length.* This is the page [proof-cycles-four-lengths.md](proof-cycles-four-lengths.md). For lengths that are proportional, its result is the case a = b = c or b = c = d of Theorem 1.
- *One very long cycle.* If a, b, c are fixed and d is very large, the exact value is known: P. Erdős, R. J. Faudree, C. C. Rousseau and R. H. Schelp, Generalized Ramsey theory for multiple colors, J. Combin. Theory Ser. B 20, 1976. It is a+b+c+2d minus a constant, as in the first line of the table.
- *Paths, a conjecture.* G. R. Omidi and G. Raeisi, On multicolor Ramsey number of paths versus cycles, Electron. J. Combin. 18(1), 2011, P24, conjectured for any number t of colours and n_1 ≥ ... ≥ n_t that R(P_{2n_1}, ..., P_{2n_t}) = n_1+Σ(n_i-1)+1. For four paths this is S+d-3. For equal lengths it was already in conflict with the known lower bound 6n+O(1). The corollary shows for which proportions its leading term is right.
- *Four different lengths in proportion.* We found no value. Our search was short, and we cannot exclude that something is known.

The formula for three cycles would suggest S+d for four cycles, as in the conjecture for paths. By Theorem 1 this is right exactly if d ≥ min(a+c, 2a+b), and too small in all other cases.

## 2. The lower bound

A set of points *covers* a graph if it meets all edges. A set that covers a graph with a cycle C_{2l} has at least l points. So a colour contains no C_{2l} if each of its components has fewer than 2l points, or is covered by at most l-1 points. The three colourings below have this property. In the tables "X_1 → X_4∪X_6" means all edges between X_1 and X_4∪X_6, and "inside X_1" means all edges with both ends in X_1.

**First colouring: a+b+c+2d-4 points.** Take a set D of 2d-1 points and disjoint sets Y_1, Y_2, Y_3 of a-1, b-1 and c-1 points. The edges inside D get colour 4. All edges inside Y_i and all edges between Y_i and D∪Y_1∪…∪Y_{i-1} get colour i.

*Proof.* Colour 4 has one component with 2d-1 points. All edges of colour i ≤ 3 meet Y_i. ∎

**Second colouring: 2a+2b+c+d-6 points.** Take disjoint sets X_1, ..., X_6 with a-1, b-1, d-1, c-1, a-1, b-1 points in this order.

| colour (forbidden cycle) | edges between the sets | inside |
|---|---|---|
| 1 (C_{2a}) | X_1 → X_4∪X_6; X_5 → X_2∪X_3 | X_1, X_5 |
| 2 (C_{2b}) | X_6 → X_3; X_5 → X_1; X_2 → X_4 | X_6 |
| 3 (C_{2c}) | X_2 → X_1∪X_6; X_4 → X_3∪X_5 | X_2, X_4 |
| 4 (C_{2d}) | X_3 → X_1∪X_2; X_6 → X_4∪X_5 | X_3 |

*Proof.* Each of the 15 pairs of different sets occurs exactly once, and so does each of the six sets in the last column, always in a row in which it stands before an arrow. In each row the parts between the semicolons belong to disjoint sets of points. So every component of a colour is covered by a set before an arrow. These sets have at most a-1 points in row 1, at most b-1 in row 2, b-1 and c-1 in row 3, and d-1 and b-1 in row 4. ∎

**Third colouring: (d-1)+(a-1)+min(a+b-2, c-1)+min(a+b+c-3, 2d-1) points.** Take disjoint sets X_1, ..., X_7 with x_1, ..., x_7 points, where

- x_1 = x_3 = a-1, x_6 = d-1, x_5 = min(b-1, c-a);
- x_2 ≤ a-1, x_4 ≤ b-1, x_7 ≤ c-1 and x_2+x_4+x_7 = min(a+b+c-3, 2d-1).

| colour (forbidden cycle) | edges between the sets | inside |
|---|---|---|
| 1 (C_{2a}) | X_1 → X_7; X_2 → X_6; X_3 → X_4∪X_5 | X_1, X_2, X_3 |
| 2 (C_{2b}) | X_3 → X_1∪X_2; X_4 → X_6; X_5 → X_7 | X_4, X_5 |
| 3 (C_{2c}) | X_1∪X_5 → X_2∪X_4, and X_1 → X_5; X_7 → X_3∪X_6 | X_7 |
| 4 (C_{2d}) | X_6 → X_1∪X_3∪X_5; all edges between two of X_2, X_4, X_7 | X_6 |

*Proof.* Each of the 21 pairs of different sets occurs exactly once, and so does each of the seven sets in the last column. The parts between the semicolons belong to disjoint sets of points. In row 1 the components are covered by X_1, X_2 or X_3, with at most a-1 points each. In row 2 they are covered by X_3, X_4 or X_5, with at most b-1 points each. In row 3 they are covered by X_1∪X_5, with a-1+min(b-1, c-a) ≤ c-1 points, or by X_7, with at most c-1 points. In row 4 the first part is covered by X_6 with d-1 points, and the second part has only x_2+x_4+x_7 ≤ 2d-1 points. The number of points is right, because x_1+x_5 = min(a+b-2, c-1). ∎

**The lower bound of Theorem 1.** The first two colourings give R ≥ S+d-3 and R ≥ S+a+b-5. The number of points of the third colouring is the least of the four numbers

- 3a+2b+c+d-7 = S+(2a+b)-7,
- 2a+b+2c+d-6 = S+(a+c)-6,
- a+c+3d-4 = S+(2d-b)-4,
- 2a+b+3d-5 = S+(a+2d-c)-5 ≥ S+(a+c)-5, because d ≥ c.

So R ≥ S+min(a+c, 2a+b, 2d-b)-6. Together this gives R ≥ G(a, b, c, d)-6. ∎

## 3. Types and the reduction

**Definitions.** They are the same as in [proof-cycles-four-lengths.md](proof-cycles-four-lengths.md), Section 3. Let s ≥ 1 be the number of colours. A *type* x gives every colour i a *label* and a *value* x_i in {0, 1/2, 1}. A value 1 is a *hub* of the type, 1/2 a *half*, 0 a *zero*. Two types x and y are *compatible through i* if they have the same label in i and x_i+y_i ≥ 1. They are *compatible* if this holds for some i. A finite set P of types is *legal* if any two different types of P are compatible, and every type of P is compatible with itself, that is, it has a value ≥ 1/2. Labels of different colours have nothing to do with each other.

Let w give every type of a legal set P a weight w_x ≥ 0. The *load* of a label of colour i is the sum of w_x·x_i over the types with this label. Let k = (k_1, ..., k_s) with real numbers k_i ≥ 0, the *capacities*. F(k) is the supremum of the *value* T = Σ w_x over all legal sets P with s colours and all weights such that every load of a label of colour i is at most k_i. For a set Z of colours let k(Z) be the sum of k_i over i in Z.

F does not decrease if a capacity grows, and F(zk) = z·F(k) for z > 0 (multiply all weights by z). The order of the capacities plays no role.

*F is finite:* F(k) ≤ 2(k_1+...+k_s). Every ordered pair (x, y) of types of P, also (x, x), is compatible through some colour i, and there 1 ≤ x_i+y_i. So T² = Σ_{x,y} w_x w_y is at most the sum over all colours i and all labels K of colour i of Σ_{x,y with label K} w_x w_y (x_i+y_i) = 2·load(K)·(weight of the types with label K). For one colour i this is at most 2k_i·T. ∎

**Theorem 2.** F(k_1, k_2, k_3, k_4) ≤ G(k_1, k_2, k_3, k_4) for all 0 ≤ k_1 ≤ k_2 ≤ k_3 ≤ k_4.

Sections 4 to 7 prove it. (For k_1 > 0 there is equality. This follows from the lower bound of Section 2 and Lemma 2, and we do not need it.)

**Lemma 1 (types give colourings).** Let a_1, ..., a_s ≥ 2 be integers, and let P be a legal set with weights w such that all loads of labels of colour i are at most a_i-1/2. Then there is a colouring of the complete graph on Σ_x ⌊w_x⌋ points without a cycle C_{2a_i} of colour i, for all i.

*Proof.* Take ⌊w_x⌋ points of every type x. Two points, also of the same type, have types that are compatible through some colour i. Give the edge such a colour. All points of a cycle C_{2a_i} of colour i have the same label K in i. On each edge the two values add up to at least 1, and each point lies on two edges of the cycle. So the values x_i of its points add up to at least a_i. But this sum is at most the load of K, a contradiction. ∎

**Lemma 2 (reduction).** Let k_1, ..., k_s > 0 and ε > 0. Let a_i(n) ≥ 2 be integers with a_i(n) ≤ (k_i+o(1))n. Then for all large n the Ramsey number of the cycles C_{2a_1(n)}, ..., C_{2a_s(n)} is at most (F(k)+ε)n+1.

(The numbers a_i(n) need not grow. They may be bounded.)

*Proof.* The method is due to Łuczak (regularity lemma and connected matchings). Suppose that for infinitely many n there is a colouring of K_N, N = ⌈(F(k)+ε)n⌉, without these cycles. We fix constants in this order: a small t > 0, then a number p with s/(t²p) ≤ 1/4, then a small ζ > 0 with 2ζp² ≤ 1/4. Then n is large. Put δ = 1/(2s).

*Step 1, clusters.* The regularity lemma for s colours (quoted in Section 3.1 of [proof-cycles-one-even-long.md](proof-cycles-one-even-long.md)) gives disjoint sets of points V_1, ..., V_m (clusters) of the same even size q with mq ≥ (1-ζ)N, where p ≤ m ≤ M(ζ, p), such that at most ζm² pairs are not *good*. A pair is good if it is ζ-regular in all colours. Give every good pair a colour in which its density is at least 1/s. Let Γ_i be the graph of the good pairs of colour i.

*Step 2, long paths in a pair.* Let X, Y be disjoint sets of r points, and let (X, Y) be ρ-regular with density at least δ in the colour i, where 20ρ ≤ δ and r is large. Let x in X have at least 5ρr neighbours in Y, and y in Y at least 5ρr neighbours in X. Delete some points other than x and y, a number that does not depend on r. Then for every odd l with 3 ≤ l ≤ 2(1-7ρ/δ)r there is a path of colour i from x to y with l edges.

To see this, reserve a set Q of ⌈ρr⌉ neighbours of y other than x. Build a path from x step by step in the remaining points outside Q and without y. As long as the path has fewer than l-2 edges, at least (5ρ/δ)r points are left in each of X and Y. All but ρr points of a side have at least (δ-ρ)(5ρ/δ)r ≥ 4.75ρr neighbours among the points left on the other side. So the path can always go on to a point which again has at least 4ρr neighbours left. Stop at a point u of X after l-3 edges (for l = 3 this is u = x). The set of its neighbours that are left and the set Q have at least ρr points each. By regularity there is an edge vv' between them, and u, v, v', y closes the path. The last three edges give l edges in all.

*Step 3, connected matchings give cycles.* Let K be a component of Γ_i with at least one edge (otherwise ν(K) = 0), and let ν(K) be the least sum of a fractional cover of K: numbers ≥ 0 at the clusters that add up to at least 1 at both ends of every edge. It is well known that there is such a cover with values in {0, 1/2, 1}, and that ν(K) is also the sum of a fractional matching with values in {0, 1/2, 1} at the edges, that is, at every cluster the values add up to at most 1 (see (Q2) in Section 3 of [proof-cycles-one-even-long.md](proof-cycles-one-even-long.md), with proof). Cut every cluster into two halves of r = q/2 points. Then the fractional matching becomes an ordinary matching of 2ν(K) pairs of halves: an edge with the value 1 gives two pairs, and an edge with the value 1/2 gives one pair. A cluster has at most two edges with the value 1/2, and it gives a different half to each of them. The pairs of halves are 2ζ-regular with density at least 1/s-ζ ≥ δ. Two halves are called neighbours if their clusters are neighbours in K. This graph of halves is connected.

Take a closed walk in the graph of halves that runs through a spanning tree there and back, and at suitable places through every matching pair there and back. Its length is even and at most a number that depends on m only. In every matching pair choose one passage. If we cut the walk at these passages, we get pieces, each a walk that begins and ends in halves of matching pairs. Realise the pieces by different points: choose the points one after the other, each a neighbour of the one before, and each with at least (δ-2ζ)r ≥ (δ/2)r neighbours in every half that follows or that is its partner at a cut. At every step fewer than 4ζr points are excluded because they have too few neighbours, and a bounded number because they are used, so this is possible for ζ small and r large. Then replace the chosen passage of every matching pair by an odd path of Step 2 with ρ = 2ζ, which avoids the points chosen before. The matching pairs are disjoint, so these paths do not meet.

Each path can have every odd length from 3 to (1-14ζ/δ)q-2. So in colour i there are cycles of all even lengths from a number L to 2ν(K)(1-15ζ/δ)q, if n is large. Here L depends on the constants only, not on n, because m ≤ M(ζ, p).

Short cycles come from a single pair. Let (X, Y) be a good pair of colour i. It is ζ-regular with density at least 1/s ≥ δ, and |X| = |Y| = q. All but at most ζq points of X have at least (1/s-ζ)q ≥ 5ζq neighbours of colour i in Y, and the same holds for Y and X. Between the remaining points of X and Y there is an edge xy of colour i, because their numbers are at least (1-ζ)q ≥ ζq and the density between them is at least 1/s-ζ > 0. Step 2 with r = q and ρ = ζ gives paths of colour i from x to y with l edges, for every odd l with 3 ≤ l ≤ 2(1-7ζ/δ)q. Such a path does not contain the edge xy, and together with it forms a cycle with l+1 points. As 7ζ/δ ≤ 7/20, colour i contains cycles of all even lengths from 4 to q.

Now q ≥ (1-ζ)N/M(ζ, p), so q ≥ L for large n. So if Γ_i has an edge, the lengths from 4 to q and from L to 2ν(K)(1-15ζ/δ)q together contain all even lengths from 4 to 2ν(K)(1-15ζ/δ)q, for every component K. There is no cycle C_{2a_i}, and 2a_i ≥ 4. So we get, for every a_i ≥ 2,

(1) ν(K) ≤ a_i/((1-15ζ/δ)q) for every component K of Γ_i and every colour i.

*Step 4, a sample.* Take a random set U of p clusters. The expected number of pairs in U that are not good is at most ζm²·p(p-1)/(m(m-1)) ≤ 2ζp² ≤ 1/4. Fix a cover with values in {0, 1/2, 1} and the sum ν(K) for every component K of every Γ_i. The sum of the values over the clusters of K in U has the mean pν(K)/m, and its variance is at most p/m times the sum of the squares of the values in K. For one colour the variances of all K add up to at most p. By Chebyshev's inequality the probability that some K of some colour has a sum greater than pν(K)/m+tp in U is at most s/(t²p) ≤ 1/4. So there is a U in which all pairs are good and all these sums are at most pν(K)/m+tp.

*Step 5, the types.* The type of a cluster of U has in colour i the component of Γ_i as label and the value of the cover. Two different clusters of U form a good pair with some colour i. So they have the same label in i and values with the sum at least 1: their types are compatible, also if the types are equal. So at most one cluster has a type with zeros only. Leave it out. The other clusters give a legal set, if every type gets the number of its clusters as weight. The value is at least p-1. By (1) and mq ≥ (1-ζ)N the loads in colour i are at most

k'_i = p·a_i/((1-15ζ/δ)(1-ζ)N)+tp ≤ (1+β)·(pn/N)·k_i.

Here β tends to 0 if t and ζ tend to 0 and n tends to infinity, because k_i > 0 and N/n is bounded. So p-1 ≤ F(k') ≤ (1+β)(pn/N)F(k), and

1-1/p ≤ (1+β)·F(k)/(F(k)+ε).

This is false if t, 1/p and ζ are small enough and n is large. ∎

**Theorem 2 implies the upper bound of Theorem 1.** Suppose that the upper bound is false for some ε. Then there are lengths (a, b, c, d) with d → ∞ for which the Ramsey number is greater than G(a, b, c, d)+εd. Choose a subsequence with strictly growing d for which (a/d, b/d, c/d, 1) converges to some k. Then 0 ≤ k_1 ≤ k_2 ≤ k_3 ≤ k_4 = 1, and some k_i may be 0. For 0 < z ≤ 1 put k^z = (max(k_1, z), ..., max(k_4, z)). The order is kept and all entries are positive. G is continuous, so we can choose z with G(k^z) ≤ G(k)+ε/3. The lengths are at most (k_i+o(1))d ≤ (k^z_i+o(1))d. So Lemma 2 with n = d, the capacities k^z and ε/3, and Theorem 2, show that the Ramsey number is at most (G(k^z)+ε/3)d+1 ≤ (G(k)+2ε/3)d+1. But G(a, b, c, d) = d·G(a/d, b/d, c/d, 1) = (G(k)+o(1))d. So this is less than G(a, b, c, d)+εd for large d, a contradiction. ∎

## 4. A minimal counterexample

In this section s ≥ 1, the capacities k_i ≥ 0 are arbitrary, S = k_1+...+k_s, B is a number with 0 ≤ B < F(k), and q = 2S-B. Among all legal sets P with weights w, with loads as required and with a value greater than B, choose one such that

(number of types, number of hubs, number of halves, number of labels in use)

is smallest in the lexicographic order. The hubs and halves of all types are counted. Such a pair exists, because this order is a well-order. Then all weights are positive. We call such a pair (P, w) *minimal*. Let T > B be its value. For a label K of colour i let H, Q and I be the total weights of the types that have there a hub, a half or a zero. (Below, H, Q, I and the capacity κ = k_i belong to the label in question.) So

(2) 2H+Q ≤ 2κ.

**Lemma 3.** If a label has a hub, then H+Q+I > 2κ, and so I > H.

*Proof.* Change all values at this label to 1/2. All types with this label are now compatible through i. So the set stays legal (types that become equal are joined), and it has fewer types or fewer hubs. By minimality the load is now greater than κ, that is, (H+Q+I)/2 > κ. Subtract (2). ∎

For x in P let a_i(x) be the total weight of the types of P, with x itself, that are compatible with x through i. At the label of x this is H+Q+I, H+Q or H, if x_i is 1, 1/2 or 0. (For x itself this is right too: x is compatible with itself through i exactly if x_i ≥ 1/2.) Every type of P is compatible with x through at least one colour. So

(3) Σ_i a_i(x) = T+E(x) with E(x) ≥ 0.

**Lemma 4.** Let x in P have no hub, and let Z be the set of the colours in which x is a zero. Then k(Z) < q.

*Proof.* By (2), a_i(x) ≤ 2k_i at a half and a_i(x) = H ≤ k_i at a zero. So (3) gives B < T ≤ 2S-k(Z). ∎

**Lemma 5 (witnesses).** Let x be in P and x_i > 0. If x_i = 1/2, suppose that x has another positive value. Then P contains a type y ≠ x with the same label in i, with y_i = 1-x_i, such that x and y are compatible through no colour other than i.

*Proof.* Lower x_i by 1/2. No load grows, and x still has a value ≥ 1/2. If the new type is in P already, join the two. All types were compatible with the type that was there, so the set is legal and has fewer types, a contradiction. Otherwise there are fewer hubs, or as many hubs and fewer halves. By minimality the new set is not legal. So some y ≠ x in P was compatible with x, and it is not any more. It was compatible with x through i only, and x_i+y_i = 1. ∎

**Lemma 6.** Two labels in use of the same colour i have loads with a sum greater than k_i.

*Proof.* Otherwise make them one label. Pairs stay compatible, all loads stay as required, and there are fewer labels (or fewer types, if two types become equal). ∎

**Lemma 7.** Let C be a set of colours, not empty and not the set of all colours. Then the types of P that are zeros in all colours of C have a total weight of at most F(k_i: i not in C).

*Proof.* Two of these types are compatible through a colour outside C, and each of them has a value ≥ 1/2 outside C. So they form a legal set if we restrict them to the colours outside C. (Types that become equal are joined and their weights are added.) ∎

**Lemma 8.** Suppose that every type of P without a hub has only halves, and that P has a hub. Then P contains a type x with a hub such that

(4) Σ_{hubs of x} (2κ+I-2H) ≤ Σ_{zeros of x} (2κ-H),

where κ, H and I belong to the label of x in the colour in question. This x has at least one zero, and if A is the set of colours in which x is a hub, then k(A) < q.

*Proof.* For a type x and a colour i let r_i(x) be 2H-I-2κ if x is a hub in i, 0 if it is a half, and 2κ-H if it is a zero. Let g(x) = Σ_i r_i(x). Then (4) says g(x) ≥ 0.

For one label the sum of w_x·r_i(x) over the types x with this label is H(2H-I-2κ)+I(2κ-H) = 2(κ-H)(I-H). If the label has a hub, this is ≥ 0 by Lemma 3 and (2). If not, then H = 0 and it is 2κI ≥ 0. So Σ_x w_x·g(x) ≥ 0. Types without a hub have only halves, and so g = 0. So there is a type x with a hub and g(x) ≥ 0. At a hub r_i(x) = -2(κ-H)-I < 0, since I > H ≥ 0. So x has a zero.

At a hub, 2κ-a_i(x) = 2κ-H-Q-I = r_i(x)+κ+(κ-H)+(2κ-2H-Q) ≥ r_i(x)+κ. At a half, 2κ-a_i(x) = 2κ-H-Q ≥ 0. At a zero, 2κ-a_i(x) = r_i(x). Now add over all colours and use (3):

2S-T-E(x) ≥ g(x)+k(A) ≥ k(A).

As E(x) ≥ 0 and T > B, the left side is less than q. ∎

**Lemma 9 (exchange).** There are no real numbers m_x (x in P), not all 0, with Σ_x m_x = 0, such that for every label of every colour i the sum of m_x·x_i over the types with this label is at most 0.

*Proof.* Otherwise replace the weights w_x by w_x+z·m_x with z > 0. The value stays T, and no load grows. Some m_x is negative. Take the first z at which a weight becomes 0, and leave out the types with weight 0. The rest is legal and has fewer types, a contradiction. ∎

A special case: P has no two different types x and y such that in every colour i with y_i > 0 the labels are the same and y_i ≤ x_i. (Take m_x = -1 and m_y = 1.)

**Lemma 10 (at most three colours).** F(k_1) = 2k_1. For s = 2 and s = 3, F(k) ≤ k_1+...+k_s+max k_i.

*Proof.* For s = 1 all types of a legal set have the same label and values ≥ 1/2, so T is at most twice the load, and one type with a half and the weight 2k_1 shows equality.

For s = 2 let k_1 ≤ k_2, and suppose that the claim is false for B = k_1+2k_2. Take a minimal pair. We have q = k_1, and no set of colours except the empty one has k(Z) < q. By Lemma 4 every type without a hub has only halves. By Lemma 8 there is no hub. So all types have only halves, and any two of them have a common label. The types are the edges of a bipartite graph whose points are the labels of the two colours, and any two edges meet. So all edges have a common point, because three edges that meet in pairs without a common point form a triangle. So T/2 is the load of one label, and T ≤ 2k_2 ≤ B, a contradiction.

For s = 3 and k_i > 0 this is the upper bound in the theorem of Figaj and Łuczak, translated by Lemma 1: let P be a legal set with weights w, loads at most k_i and value T. Put a_i = ⌊k_i n⌋. If we multiply the weights by the least of the numbers (a_i-1/2)/k_i, which is n-O(1), Lemma 1 gives a colouring with at least Tn-O(1) points. So T ≤ k_1+k_2+k_3+max k_i. If some k_i are 0, replace them by a small number z > 0, which does not make F smaller, and let z → 0. ∎

The case of three colours also has a certificate of the kind described below (region T3, 13 roots and 44 nodes). With it the proof does not need the theorem of Figaj and Łuczak. T3 is 0 ≤ k_1 ≤ k_2 ≤ k_3 with the rays 001, 011, 111 and the claim B(k) = k_1+k_2+2k_3. Its rows M (Section 6) use F only for one and two colours, which is proved by hand above.

So in Lemma 7, for s ≤ 4, the bound may be replaced by

(5) F(k_i: i not in C) ≤ Σ_{i not in C} k_i+max_{i not in C} k_i.

## 5. The six regions

Let 0 ≤ k_1 ≤ k_2 ≤ k_3 ≤ k_4. On each of the following six regions we claim a bound that is linear in k. Each region is a convex cone: it consists of all sums of its rays with factors ≥ 0. A ray is written as its four coordinates; for example 1123 is the ray (1, 1, 2, 3).

| region | conditions besides the order | claim B(k)-S | rays |
|---|---|---|---|
| C1 | k_4 ≥ k_1+k_3 | k_4 | 0001 0011 0111 1112 |
| C2 | k_4 ≥ 2k_1+k_2 | k_4 | 0001 0011 0111 1113 1133 |
| E | 2k_4 ≤ k_1+2k_2 | k_1+k_2 | 0111 1111 2223 2233 |
| M1 | k_3 ≤ k_1+k_2, k_4 ≤ k_1+k_3, 2k_4 ≥ k_1+k_2+k_3 | k_1+k_3 | 0111 1112 1122 1123 2223 |
| M2 | k_3 ≥ k_1+k_2, k_4 ≤ 2k_1+k_2 | 2k_1+k_2 | 0111 1122 1123 1133 |
| M3 | k_1+2k_2 ≤ 2k_4 ≤ k_1+k_2+k_3 | 2k_4-k_2 | 0111 1122 2223 2233 |

**The regions cover everything, and the claim is G(k).** Let m = min(k_1+k_3, 2k_1+k_2, 2k_4-k_2), so that G(k) = S+max(k_4, k_1+k_2, m). We have k_1+k_3 ≥ k_1+k_2 and 2k_1+k_2 ≥ k_1+k_2 and 2k_4-k_2 ≥ k_4.

- If 2k_4 ≤ k_1+2k_2 (region E), then m ≤ 2k_4-k_2 ≤ k_1+k_2, and also k_4 ≤ 2k_4-k_2 ≤ k_1+k_2. The maximum is k_1+k_2.
- If 2k_4 ≥ k_1+2k_2, then 2k_4-k_2 ≥ k_1+k_2, so m ≥ k_1+k_2, and the maximum is max(k_4, m).
  - If k_4 ≥ k_1+k_3 (C1) or k_4 ≥ 2k_1+k_2 (C2), then m ≤ k_4. The maximum is k_4.
  - Otherwise k_4 is at most each of the three terms of m, and the maximum is m.
    - If 2k_4 ≤ k_1+k_2+k_3 (M3), then 2k_4-k_2 ≤ k_1+k_3. Also k_3 ≤ 2k_4-k_3 ≤ k_1+k_2, and so 2k_4-k_2 ≤ k_1+k_3 ≤ 2k_1+k_2. So m = 2k_4-k_2.
    - If 2k_4 ≥ k_1+k_2+k_3 and k_3 ≤ k_1+k_2 (M1), then m = k_1+k_3.
    - If k_3 ≥ k_1+k_2 (M2), then 2k_4 ≥ 2k_3 ≥ 2k_1+2k_2, and m = 2k_1+k_2.

So every k lies in a region whose claim at the point k is G(k). It is enough to prove the claim F(k) ≤ B(k) in every region. ∎

The program [code/cycles_four_any_lengths_regions.py](code/cycles_four_any_lengths_regions.py) tests in integers that the rays of C1, C2, E, M1 and M2 are right, that the claims there are at most G, and that the six regions cover everything.

**Region M3 follows from region E.** Let k be in M3, and put k' = (k_1, k_4-k_1/2, k_3, k_4). From k_1+2k_2 ≤ 2k_4 we get k_2 ≤ k_4-k_1/2. From 2k_4 ≤ k_1+k_2+k_3 ≤ k_1+2k_3 we get k_4-k_1/2 ≤ k_3. So k' is in the right order, and no capacity of k' is smaller than that of k. As 2k_4 = k_1+2k'_2, the point k' lies in E. If the claim is proved in E, then

F(k) ≤ F(k') ≤ (k_1+k'_2+k_3+k_4)+k_1+k'_2 = 2k_1+2k'_2+k_3+k_4 = k_1+k_3+3k_4 = S+2k_4-k_2,

and this is the claim in M3. ∎

So five regions are left: C1, C2, E, M1 and M2. For each of them we show that no minimal pair with B = B(k) exists, for any k in the region. The case k = 0 is trivial, as F(0) = 0.

## 6. The search

Fix one of the five regions. For a set Z of colours q-k(Z) = 2S-B(k)-k(Z) is linear in k. We say that Z is *possible* if q-k(Z) > 0 at some ray. If Z is not possible, then k(Z) ≥ q in the whole region.

**The roots.** The *profile* of a type is the list of its four values, with h for 1/2. By Lemma 4 the profile of a type of P without a hub is hhhh or has a set of zeros that is possible. Let N be the list of the profiles without a hub, with at least one zero and at least one half, for which the set of the zeros is possible. Let H be the list of the profiles with at least one hub and at least one zero for which the set of the hubs is possible. We put the profiles of N and H in some order, for example those of N first. For every profile r we show

- (a) for every r except the last one: no minimal P has a type of the profile r and no type of a profile before r;
- (b) for the last one, which is in H: no minimal P has a type of the profile r that satisfies (4), and no type of a profile before r;
- (c) no minimal P has only types with the profile hhhh.

*Why this is enough.* Suppose that there is a minimal P. By (a), going through the list, P has no type of any profile before the last one. So all profiles of N are excluded, and by Lemma 4 every type without a hub has only halves. If P has a hub, Lemma 8 gives a type with (4) and with a profile in H. This can only be the last one, in contradiction to (b). So P has only halves, in contradiction to (c). ∎

The inequality (4) may be used only for the last profile. If it were used for an earlier one, this profile could not be excluded afterwards. The four capacities are different in general, so all orders of the values count as different profiles. There is no use of symmetry.

**Nodes.** Each of these statements is shown by a tree, and r is its *root*. At a node of the tree there is a list F of types that are assumed to be in P, the root first. The labels of the types in F have names. A *pattern* gives every colour a value and a label, which is either a name or the sign ∗ for "some label without a name". Every type of P has exactly one pattern. The node has a list A of patterns. The following holds at every node: *if P is minimal, contains F and satisfies the assumptions of the root and of the branches above, then every type of P has a pattern in A.* A node is closed if we see that no such P exists.

At the root A contains all patterns with a positive value that are compatible with the root through a named label, except those with an excluded profile and those that Lemma 4 forbids. For (c) only patterns with halves are taken.

**Branching.** Take a pattern y in A that is not a type of F. In the first branch P contains a type of the pattern y. This type joins F, its labels without a name get names, and the patterns in A are refined: in every colour with a new name, a pattern with the label ∗ is replaced by two patterns, one with the new name and one with ∗, where ∗ now means a label that still has no name. Of the refined patterns only those are kept that are compatible with the new type through a named label. This is right, because all labels of the new type have names and every type of P is compatible with it. When this branch is closed, no type of P has the pattern y, and y is deleted from A.

**The exchange rule.** Let x_1, ..., x_f be the types of F, and let m_1, ..., m_f be integers with the sum M ≠ 0. A pattern t in A that is not a type of F is deleted if the numbers m_1, ..., m_f for x_1, ..., x_f and -M for t give sums that are at most 0 at all named labels and also at the labels of t without a name. *Reason:* a type of P with the pattern t would be different from all types in F, and Lemma 9 forbids these numbers. A label of t without a name does not occur in F, so nothing else is added there.

**The witness rule.** By Lemma 5 every positive value of a type of P needs a witness in P, except a half of a type whose other values are all 0. A pattern z can be a witness for the pattern y in the colour i if z has the same label (a name or ∗) and the value 1-y_i in i, if there is no other colour in which y and z have the same named label and values with a sum of at least 1, and if the special case of Lemma 9 does not forbid y and z together. (For this, one of them has, at every label where the other one is positive, the same named label and at least the same value.) If no pattern in A can be a witness, y is deleted. This is repeated as long as possible.

**Inequalities.** The unknowns are the total weights w_j ≥ 0 of the types with the pattern j, for j in A. The following inequalities hold at the node. H, Q and I are sums of unknowns, and all right sides are linear functions of k in the region, because the order of the capacities is fixed.

| name | inequality | reason |
|---|---|---|
| L | the load of a named label of colour i is at most k_i | definition |
| T | H+Q+I ≥ 2k_i for a named label with a hub in F | Lemma 3 |
| Q | H-I ≤ 0 for a named label | Lemma 3, if there is a hub; else H = 0 |
| U | the same for the sum over all labels of one colour without a name | Lemma 3 |
| R | the loads of two named labels of colour i add up to at least k_i | Lemma 6 |
| M | for a set C of colours, not empty and not all: the patterns that are zeros in all colours of C have a total weight of at most the right side of (5) | Lemma 7 and Lemma 10 |
| O | the inequality (4) for the root, only in case (b) | choice of the root |
| Z | 0 ≤ q-k(Z), if F has a type without a hub whose set of zeros is Z ≠ ∅, or, in case (b), if Z is the set of the hubs of the root | Lemma 4, Lemma 8 |

Write them with the sign ≤, multiply some of them by integers > 0 and add. The result is an inequality Σ_j b_j·w_j ≤ r(k), where the b_j are numbers and r(k) is linear in k. Every b_j is an integer multiple of 1/2.

**Certificates.** A node is closed if we know such a sum with one of the following two properties.

- All b_j are at least some number b > 0, and r(k) ≤ b·B(k) at every ray. Then this holds in the whole region, because both sides are linear there. So b·T ≤ Σ b_j w_j ≤ b·B(k), in contradiction to T > B(k).
- All b_j are ≥ 0, and r(k) < 0 at every ray. Then r(k) < 0 for all k ≠ 0 in the region, in contradiction to Σ b_j w_j ≥ 0.

A node is also closed if a type of F has been deleted from A. So one tree with fixed multipliers treats all proportions in a region, and no k has to be chosen.

**Clauses.** Take a sum of inequalities as above that are valid at a node, and let b > 0 be such that 2b is an integer and r(k) ≤ b·B(k) at every ray. Then P contains a type whose pattern j has b_j < b. (Otherwise we get the same contradiction as before.) Such a statement is called a *clause*, and the patterns with b_j < b are its *members*. A clause that is true at a node is true at all nodes below it. There the members are worked out anew: a name that was given after the clause was made counts as ∗ in b_j.

A clause is used as follows. If a type of F is a member, it says nothing more. If A has no member, the node is closed. Otherwise a pattern y in A that is not a member is deleted, if there is no member z such that y and z could be compatible (in some colour they have the same label, a name or ∗, and values with a sum of at least 1) and are not forbidden together by the special case of Lemma 9. *Reason:* P contains a type of the pattern of some member z. A type with the pattern y is a different type of P, so both conditions hold.

**Result.** All trees close. The number of nodes counts the nodes that are written in the files, with those in branches that turn out to be excluded already.

| region | roots | nodes |
|---|---|---|
| C1 | 49 | 1,210,209 |
| C2 | 53 | 693,557 |
| E | 53 | 3,278,348 |
| M1 | 49 | 2,045,854 |
| M2 | 53 | 849,987 |

The last root, hhhh, is counted here too. So no minimal pair exists in these five regions. Together with Section 5 this proves Theorem 2, and so Theorem 1. ∎

## 7. Checking

    JOBS=4 sh make-four-any-lengths.sh OUTPUT-FOLDER

The script [make-four-any-lengths.sh](make-four-any-lengths.sh) builds the programs, makes all certificates from nothing, compares the list of the files made with the list of the files expected, and then checks each region completely. At the end it prints a line `PROVED region ...` for every region and `ALL REGIONS PROVED:` with the names of the regions treated, and its exit code is 0. It needs a C++ compiler for C++17 with 128-bit integers (g++), Python 3 and a Unix shell with xargs. It can be stopped and started again with the same folder: a certificate gets its final name only when its search has ended without an error, and unfinished files are made again. With names of regions after the folder it treats only these regions. The certificates are not stored here, because they are too large. Those of M2 have about 190 MB as plain text. On one core they took about 19 minutes to make and about 2 minutes to check. All five regions together have about 2 GB, and took about 3 hours of processor time.

To check files that are there already, for one region:

    g++ -O2 -std=c++17 -o check code/cycles_four_any_lengths_check.cpp
    ./check -c M2 OUTPUT-FOLDER/certificates/M2.*.cert

The last line is `PROVED region M2`, and the exit code is 0, if all is right. The second program is called with `./check2 M2` and the same files. If the last line is `FILES OK (root list not checked)`, only single files were checked, and no region is proved.

The proof does not depend on the search program [code/cycles_four_any_lengths_search.cpp](code/cycles_four_any_lengths_search.cpp). It solves linear programs in floating point. So with another processor or compiler the trees and the numbers of nodes can be different. This does no harm if the checking program accepts them. All files of a region should come from one run, because the exclusions depend on the order of the roots.

**What the checking program does.** [code/cycles_four_any_lengths_check.cpp](code/cycles_four_any_lengths_check.cpp) works with integers only: all values are doubled, and a file is refused if a number becomes too large. It has its own table of the rays, and it computes the claims from the formula for G. It builds the lists A, the refinements and the inequalities from the rules of Section 6, and reads from the files only the steps. For every file it checks each step. With `-c` it also makes the lists N and H from Lemmas 4 and 8 and checks that there is an accepted file for each of these profiles and for hhhh, that the exclusions can be put in an order (no circle), and that in case (b) all other profiles are excluded.

**Format of the files.** There is one file for each root, in plain text. A pattern is written as four pairs of a label and a value: a letter is a named label (a is the first name in its colour, b the second one, and so on), `*` is a label without a name, and 0, h, 1 are the values. Colours, labels and clauses are counted from 0.

- `H s J k1 .. ks B ... root PROFILE KIND excluded...` is the first line: s colours, J rays, each with its claim, the root, and the profiles that are assumed not to occur. The kind is N for a root without a hub, H for a root with a hub, O for the last root, where (4) may be used, and A for the root hhhh.
- `B y` opens the branch in which P contains a type of the pattern y. The lines of this branch follow, up to its `P` or `X`. After it y is deleted. If y is not in A any more, the lines up to the end of this branch are skipped, because there is nothing to show. Their nodes are counted, and their clauses keep their numbers.
- `E m1 .. mf` is the exchange rule with these numbers for the types of F.
- `W` is the witness rule, repeated until nothing changes.
- `C rows` states a clause, with the least b ≥ 1/2 that is allowed. The clauses of a file are numbered in their order. A clause made in a branch may not be used after the branch is closed; its number is not given again. In the same way the names given in a branch are forgotten at its end.
- `c` states a clause with the rows of the last `P` line before it. They have to be valid at the present node.
- `N i j ..` uses the clauses i, j, ... in this order.
- `P rows` closes the node by a certificate.
- `X` closes the node because a type of F was deleted or a clause has no member.
- `END` is the last line.

A row like `L0,1:3` means: inequality L, colour 0, label 1, multiplier 3. The other forms are `Tc,l`, `Qc,l`, `Uc`, `Rc,l,l'`, `O`, and `Mz` and `Zz`, where z is the sum of 2^c over the colours c in the set.

**What is checked by computer, and what is not.**

- The checking program covers the statements (a), (b) and (c) of Section 6 for the five regions, and for three colours (T3).
- The program for the regions covers the table and the covering of Section 5. The step from E to M3 is by hand.
- By hand are Section 2, the reduction in Section 3, the lemmas of Section 4, and the reasons for the rules in Section 6.

**What could be wrong.**

- A second checking program, [code/cycles_four_any_lengths_check2.cpp](code/cycles_four_any_lengths_check2.cpp), was written separately from this text. It accepts all files of all regions too, with the same numbers of nodes. An error in the rules of Section 6 themselves would not be found by either program.
- We quote the regularity lemma and, if T3 is not used, the theorem of Figaj and Łuczak.
- The list of known results may be incomplete.

This text is not peer reviewed, and it is not formalised in Lean.
