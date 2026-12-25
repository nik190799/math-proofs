# Three long even cycles of any lengths and one long odd cycle

Worked out with the help of an AI assistant. No human expert has read this proof yet.

## 1. Result

For integers a, b, c ≥ 2 and l ≥ 1 let R(C_{2a}, C_{2b}, C_{2c}, C_{2l+1}) be the least N such that every colouring of the edges of the complete graph K_N with the colours 1, 2, 3 and o contains a cycle C_{2a} of colour 1, a C_{2b} of colour 2, a C_{2c} of colour 3 or a C_{2l+1} of colour o. (All edges of the cycle have this colour.) The colours 1, 2, 3 are the *even colours*, and o is the *odd colour*.

**Theorem 1.** For every ε > 0 there are numbers C and n_0 such that for all integers 2 ≤ a ≤ b ≤ c with c ≥ n_0 and all integers l with C ≤ l ≤ c

2(a+b+2c)-5 ≤ R(C_{2a}, C_{2b}, C_{2c}, C_{2l+1}) ≤ 2(a+b+2c)+εc.

The lower bound holds for all integers 2 ≤ a ≤ b ≤ c and l ≥ 1.

So for fixed real numbers 0 < k_1 ≤ k_2 ≤ k_3 and lengths a, b, c = ⌊k_1 n⌋, ⌊k_2 n⌋, ⌊k_3 n⌋ the Ramsey number is 2(k_1+k_2+2k_3)n+o(n), if l ≤ c and l tends to infinity with n. It does not depend on l. The two shorter even cycles may also have a length that is small compared with c, or bounded: only 2 ≤ a ≤ b ≤ c and c ≥ n_0 are assumed. The error εc is always relative to the longest even length.

*Examples.* For a = b = c = n the value is 8n+o(n). For (a, b, c) = (n, 2n, 3n) it is 18n+o(n), and for a = b = 2 and c = n it is 4n+o(n).

**What we do not claim.**

- The numbers C and n_0 depend only on ε. They are not explicit, because the proof uses the regularity lemma and a compactness argument.
- This is the leading term only, not the exact value.
- *Odd cycles longer than the longest even one* (l > c) are not covered. For l much larger than c the formula is false: take a set D of 2l points and sets Y_1, Y_2, Y_3 of a-1, b-1, c-1 points. The edges inside D get colour o, and all edges inside Y_i and between Y_i and D∪Y_1∪…∪Y_{i-1} get colour i. Colour o has only 2l points, and Y_i meets all edges of colour i, so there is no forbidden cycle. These are a+b+c+2l-3 points, which is more than 2(a+b+2c)+εc if 2l > a+b+(3+ε)c+3. We do not know the value for any l > c. For c < l < (a+b+3c)/2 this example does not even decide whether the formula stays true.
- We do not know whether the condition l ≥ C is needed.

The proof is partly by hand and partly by computer. The computer part is a set of 23 finite search trees. Every step of these trees is written to certificate files, and two checking programs, which use integers only, test them.

**What was known.**

- *Without the odd cycle.* For three even cycles of lengths proportional to n the Ramsey number is (k_1+k_2+2k_3+o(1))n (A. Figaj and T. Łuczak, The Ramsey number for a triple of long even cycles, J. Combin. Theory Ser. B 97, 2007). The odd colour doubles it.
- *Equal even lengths.* For a = b = c = n, and with any number r of odd cycles, the value 2^r·4n+o(n) is Theorem 1 of the page [proof-cycles-several-even.md](proof-cycles-several-even.md). For r = 1 this is the case a = b = c of Theorem 1 here. Different even lengths are not covered there. Two or more odd colours are not covered here.
- *One or two even cycles.* One even and one odd cycle: R. J. Faudree and R. H. Schelp 1974, V. Rosta 1973. Two even cycles and one odd cycle: A. Figaj and T. Łuczak, The Ramsey number for a triple of large cycles, arXiv 0709.0048, and exactly for large n D. G. Ferguson, The Ramsey number of mixed-parity cycles I and II, arXiv 1508.07154 and 1508.07171. For more odd cycles see [proof-cycles-one-even.md](proof-cycles-one-even.md), [proof-cycles-one-even-long.md](proof-cycles-one-even-long.md) and [proof-cycles-two-even.md](proof-cycles-two-even.md) and the credits there.
- *The two general steps.* The passage from connected matchings to cycles is due to T. Łuczak. For any number of even and odd colours and lengths proportional to n it is Lemma 3 of the paper arXiv 0709.0048 just named. We prove the version that we use, in which the even cycles may be short. The doubling of a colouring by one more odd colour is well known; for mixed parities it is described, for example for two even and two odd cycles, in Section 12 of D. G. Ferguson, The Ramsey number of mixed-parity cycles III, arXiv 1508.07176; it is given there as a source of lower bounds.
- *Three even cycles of different lengths and one odd cycle.* We found neither the value nor a conjecture. Our search was short, and we cannot exclude that something is known.

**Plan.** Section 2 is the lower bound. Section 3 describes colourings by *types*, and replaces the problem for the odd colour by a problem with a different weight for some of the types: types that are really touched by the odd colour count one half. Section 4 is the passage from colourings to types. Section 5 collects the properties of a smallest counterexample, and Section 6 is the search. The page [proof-cycles-four-any-lengths.md](proof-cycles-four-any-lengths.md), called [F], treats four even cycles by the same method. The arguments are written out here again, because the weights change them. From [F] we use only its Lemma 10, on at most three colours. The results of [F] on four colours are not used.

## 2. The lower bound

Take a set D of 2c-1 points and disjoint sets Y_1, Y_2 of a-1 and b-1 points. The edges inside D get colour 3. All edges inside Y_1 and between Y_1 and D get colour 1. All edges inside Y_2 and between Y_2 and D∪Y_1 get colour 2. Colour 3 has only 2c-1 points, so it contains no C_{2c}. A set of points that meets all edges of a C_{2a} has at least a points, and Y_1 meets all edges of colour 1. So there is no C_{2a} of colour 1, and in the same way no C_{2b} of colour 2. This is a colouring on a+b+2c-3 points.

Now take two disjoint copies of it, and give colour o to all edges between the copies. The components of the colours 1, 2, 3 are the same as before. Colour o is bipartite, so it contains no odd cycle. So there is a colouring without the forbidden cycles on 2(a+b+2c-3) points, and R ≥ 2(a+b+2c)-5. ∎

## 3. Types

**Ordinary types** (as in [F], Section 3). Let a finite number of colours be given. An *ordinary type* x gives every colour i a *label* and a *value* x_i in {0, 1/2, 1}. A value 1 is a *hub* of the type, 1/2 a *half*, 0 a *zero*. Two types x and y are *compatible through i* if they have the same label in i and x_i+y_i ≥ 1. Labels of different colours have nothing to do with each other. A finite set of ordinary types is *legal* if any two different types of it are compatible through some colour, and every type of it has a value ≥ 1/2 (so that it is compatible with itself). If the types have weights w_x ≥ 0, the *load* of a label of colour i is the sum of w_x·x_i over the types with this label. For capacities k_i ≥ 0 let F(k) be the supremum of Σ w_x over all legal sets and all weights such that every load in every colour i is at most k_i.

*F is finite:* F(k) ≤ 2Σk_i. Every ordered pair (x, y) of types, also (x, x), is compatible through some colour i, and there 1 ≤ x_i+y_i. So (Σ w_x)² is at most the sum over all colours i and all labels K of colour i of Σ w_x w_y (x_i+y_i) over the pairs x, y with label K, and this is 2·load(K)·(weight of the types with label K). For one colour i these terms add up to at most 2k_i·Σ w_x. ∎

**Types with a word.** From now on there are the three even colours with capacities k_1, k_2, k_3 and the odd colour o with capacity θ. A *type* x has a *word* in {0, 1, ∗}, and a label and a value in every even colour. If the word is ∗, it also has a label and a value x_o in {0, 1/2, 1} in the colour o. A type with the word ∗ is called a *star type*, the others are called *point types*. The words 0 and 1 are *separated*; no other two words are separated, so ∗ is separated from no word.

Two types are *compatible* if they are compatible through an even colour, or if both are star types and they are compatible through o. A finite set P of types is *legal* if any two different types of P whose words are not separated are compatible, and every type of P has a value ≥ 1/2. Loads are defined as before; in the colour o only the star types count. *The loads fit* if they are at most k_i in the even colours and at most θ in the colour o.

**The value.** Let Ψ(k; θ) be the supremum of

T = Σ_{point types} w_x + (1/2)·Σ_{star types} w_x

over all legal sets P in which *no two words are separated*, with weights w such that the loads fit. As the word 0 or 1 of the point types then plays no role, we do not mention it: a point type is a type without a label and a value in the colour o. Put g_x = 1 for a point type and g_x = 1/2 for a star type. So T = Σ g_x w_x.

Such a set P becomes a legal set of ordinary types for the four colours 1, 2, 3, o, if we give every point type the value 0 at a new label, the same for all point types of the colour o. So

(1) Σ_x w_x ≤ F(k_1, k_2, k_3, θ) ≤ 2(k_1+k_2+k_3+θ).

So Ψ is finite. It does not decrease if a capacity grows, and Ψ(zk; zθ) = z·Ψ(k; θ) for z > 0.

**Lemma 1 (averages).** Let P be a legal set of types with words, with weights w such that the loads fit. Then Σ_x w_x ≤ 2Ψ(k; θ).

*Proof.* For u = 0 and u = 1 let P_u be the set of the types of P with the word u or ∗. No two words in P_u are separated, P_u is legal, and its loads are not larger than those of P. So the value T(P_u) is at most Ψ(k; θ). A point type of P lies in exactly one of the sets P_0 and P_1 and has the factor 1 there. A star type lies in both and has the factor 1/2 in each. So T(P_0)+T(P_1) = Σ_x w_x. ∎

**Theorem 2.** Ψ(k_1, k_2, k_3; θ) ≤ k_1+k_2+2k_3 for all 0 ≤ k_1 ≤ k_2 ≤ k_3 and 0 ≤ θ ≤ k_3.

Sections 5 and 6 prove it. As Ψ does not decrease if θ grows, we may assume θ = k_3.

*Remark.* The condition θ ≤ k_3 is necessary: Ψ(k; θ) ≥ k_1+k_2+k_3+θ. Take one label for each colour, for i = 1, 2, 3 a point type with a hub in the colour i and zeros in the two others, with the weight k_i, and a star type with zeros in the even colours and a half in o, with the weight 2θ. Any two of these types are compatible, the loads fit, and T = k_1+k_2+k_3+θ. So for θ > k_3 Theorem 2 is false. This does not mean that Theorem 1 is false there, because Lemma 1 may lose something.

## 4. From colourings to types

**Lemma 2 (reduction).** Let k_1, k_2, k_3, θ > 0 and ε > 0. For the numbers n in an infinite set of positive integers let a_1(n), a_2(n), a_3(n) ≥ 2 and l(n) ≥ 1 be integers with a_i(n) ≤ (k_i+o(1))n and l(n) ≤ (θ+o(1))n, and let l(n) → ∞. Then for all large n of this set

R(C_{2a_1(n)}, C_{2a_2(n)}, C_{2a_3(n)}, C_{2l(n)+1}) ≤ (2Ψ(k; θ)+ε)n+1.

(The numbers a_i(n) need not grow. They may be bounded.)

*Proof.* We write Ψ for Ψ(k; θ). We have Ψ > 0, since one point type with halves in all even colours and a small weight is allowed. Suppose that for infinitely many n there is a colouring of K_N, N = ⌈(2Ψ+ε)n⌉, without the four cycles. We fix constants in this order: a small t > 0, then a number p with 4/(t²p) ≤ 1/4, then a small ζ > 0 with 2ζp² ≤ 1/4 and ζ ≤ 1/400. Then n is large. Put δ = 1/8.

*Step 1, clusters.* The regularity lemma for four colours (quoted in Section 3.1 of [proof-cycles-one-even-long.md](proof-cycles-one-even-long.md)) gives disjoint sets of points V_1, ..., V_m (clusters) of the same even size q with mq ≥ (1-ζ)N, where p ≤ m ≤ M(ζ, p), such that at most ζm² pairs are not *good*. A pair is good if it is ζ-regular in all colours. (For the even size use the lemma with ζ/2 and leave out one point of every cluster, if necessary.) (We use the lemma with at least p clusters.) Give every good pair *one* colour in which its density is at least 1/4. For every colour i ∈ {1, 2, 3, o} let Γ_i be the graph on the clusters whose edges are the good pairs with the colour i.

*Step 2, long paths in a pair.* Let X, Y be disjoint sets of r points, and let (X, Y) be ρ-regular with density at least δ in the colour i, where 20ρ ≤ δ and r is large. Let x in X have at least 5ρr neighbours in Y, and y in Y at least 5ρr neighbours in X. Delete some points other than x and y, a number that does not depend on r. Then for every odd h with 3 ≤ h ≤ 2(1-7ρ/δ)r there is a path of colour i from x to y with h edges.

To see this, reserve a set Q of ⌈ρr⌉ neighbours of y other than x. Build a path from x step by step in the remaining points outside Q and without y. As long as the path has fewer than h-2 edges, it has at most (1-7ρ/δ)r points in each of X and Y, so at least (5ρ/δ)r points are left in each of them. All but ρr points of a side have at least (δ-ρ)(5ρ/δ)r ≥ 4.75ρr neighbours among the points left on the other side. So the path can always go on to a point which again has at least 4ρr neighbours left. Stop at a point u of X after h-3 edges (for h = 3 this is u = x). The set of its neighbours that are left and the set Q have at least ρr points each. By regularity there is an edge vv' between them, and u, v, v', y closes the path. The last three edges give h edges in all.

*Step 3, connected matchings give cycles.* Let K be a component of Γ_i with at least one edge, and let ν(K) be the least sum of a fractional cover of K: numbers ≥ 0 at the clusters that add up to at least 1 at both ends of every edge. It is well known that there is such a cover with values in {0, 1/2, 1}, and that ν(K) is also the sum of a fractional matching with values in {0, 1/2, 1} at the edges, that is, at every cluster the values add up to at most 1 (see (Q2) in Section 3 of [proof-cycles-one-even-long.md](proof-cycles-one-even-long.md), with proof). Cut every cluster into two halves of r = q/2 points. Then the fractional matching becomes an ordinary matching of 2ν(K) pairs of halves: an edge with the value 1 gives two pairs, and an edge with the value 1/2 gives one pair. A cluster has at most two edges with the value 1/2, and it gives a different half to each of them. The pairs of halves are 2ζ-regular with density at least 1/4-ζ ≥ δ. Two halves are called neighbours if their clusters are neighbours in K. This graph of halves is connected. It is bipartite if and only if K is.

Take a closed walk in the graph of halves that runs through a spanning tree there and back, and at suitable places through every matching pair there and back. Its length is even. If K is not bipartite, we also take a second walk: the first one, and in addition at one place once around a closed walk of odd length. Its length is odd. The lengths of both walks are at most a number that depends on m only. In every matching pair choose one passage. If we cut the walk at these passages, we get pieces, each a walk that begins and ends in halves of matching pairs. Realise the pieces by different points: choose the points one after the other, each a neighbour of the one before, and each with at least (δ-2ζ)r ≥ (δ/2)r neighbours in the half that follows and, at a cut, in its partner. At every step fewer than 4ζr points are excluded because they have too few neighbours, and a bounded number because they are used. As 4ζ < δ/2, this is possible if r is large. Then replace the chosen passage of every matching pair by a path of odd length as in Step 2 with ρ = 2ζ, which avoids the points chosen before. This is allowed, because 20ρ = 40ζ ≤ δ and 5ρr = 10ζr ≤ (δ/2)r. The matching pairs are disjoint, so these paths do not meet.

Each path can have every odd length from 3 to (1-14ζ/δ)q-2, and the passage that it replaces has length 1. So the length of the cycle has the same parity as the length of the walk, and it takes all values of this parity between two limits. So there is a number L, which depends on ζ and p only and not on n (because m ≤ M(ζ, p)), such that for large n:

(2) Colour i contains cycles of all even lengths from L to 2ν(K)(1-15ζ/δ)q. If K is not bipartite, it also contains cycles of all odd lengths from L to 2ν(K)(1-15ζ/δ)q.

Short even cycles come from a single pair. Let (X, Y) be a good pair with the colour i. It is ζ-regular with density at least 1/4 ≥ δ, and |X| = |Y| = q. All but at most ζq points of X have at least (1/4-ζ)q ≥ 5ζq neighbours of colour i in Y, and the same holds for Y and X. Between the remaining points of X and Y there is an edge xy of colour i, because their numbers are at least (1-ζ)q ≥ ζq and the density between them is at least 1/4-ζ > 0. Step 2 with r = q and ρ = ζ gives paths of colour i from x to y with h edges, for every odd h with 3 ≤ h ≤ 2(1-7ζ/δ)q. Such a path does not contain the edge xy, and together with it forms a cycle with h+1 points. As 7ζ/δ ≤ 7/20, colour i contains cycles of all even lengths from 4 to q.

*The bounds for the components.* We have q ≥ (1-ζ)N/M(ζ, p), so q ≥ L for large n. So if an even colour i has a component K with an edge, it contains cycles of all even lengths from 4 to 2ν(K)(1-15ζ/δ)q. There is no C_{2a_i} of colour i, and 2a_i ≥ 4. So

(3) ν(K) ≤ a_i/((1-15ζ/δ)q) for every component K of Γ_i with an edge, i = 1, 2, 3.

For the odd colour we have 2l+1 ≥ L for large n, because l = l(n) → ∞ and L is fixed. There is no C_{2l+1} of colour o. So (2) gives

(4) ν(K) ≤ (l+1/2)/((1-15ζ/δ)q) for every component K of Γ_o *that is not bipartite*.

We get no bound for the bipartite components of Γ_o, and we do not need one: they will be described by the words.

*Step 4, a sample.* Take a random set U of p clusters. The expected number of pairs in U that are not good is at most ζm²·p(p-1)/(m(m-1)) ≤ 2ζp² ≤ 1/4. Fix a cover with values in {0, 1/2, 1} and the sum ν(K) for every component K of Γ_1, Γ_2, Γ_3 and for every component of Γ_o that is not bipartite. (A component without an edge gets the value 0.) The sum of the values over the clusters of K in U has the mean pν(K)/m, and its variance is at most p/m times the sum of the squares of the values in K. For one colour the variances of all K add up to at most p. By Chebyshev's inequality the probability that some K of some colour has a sum greater than pν(K)/m+tp in U is at most 4/(t²p) ≤ 1/4. So there is a U in which all pairs are good and all these sums are at most pν(K)/m+tp.

*Step 5, the types.* Take a 2-colouring with 0 and 1 of every bipartite component of Γ_o (a component with one cluster gets 0). A cluster A of U gets the following type.

- In every even colour i the label is the component of Γ_i that contains A, and the value is the value of the cover at A.
- If the component of Γ_o that contains A is bipartite, the word is the number 0 or 1 of A in the 2-colouring. Then A is a point type.
- If this component is not bipartite, the word is ∗, the label in o is the component, and the value is the value of its cover at A.

*Two different clusters of U whose words are not separated have compatible types.* They form a good pair with exactly one colour i. If i is even, they have the same label in i, and the values add up to at least 1. If i = o, they lie in the same component of Γ_o. If this component were bipartite, they would have different numbers in its 2-colouring, and their words would be separated. So it is not bipartite, both are star types with the same label in o, and the values in o add up to at least 1. This shows why bipartite components cost nothing: a pair with the colour o in such a component is a pair with separated words, and for these pairs nothing is required.

This holds also if the two clusters have the same type. So two clusters whose types have only zeros have separated words. So at most two clusters have such types. Leave them out. The other clusters give a legal set of types with words, if every type gets the number of its clusters as weight. The sum of the weights is at least p-2. By (3), (4) and mq ≥ (1-ζ)N the loads in the even colour i are at most

k'_i = p·a_i/((1-15ζ/δ)(1-ζ)N)+tp ≤ (1+β)·(pn/N)·k_i,

and in the same way, with l+1/2 in place of a_i, the loads in o are at most θ' ≤ (1+β)·(pn/N)·θ. Here β tends to 0 if t and ζ tend to 0 and n tends to infinity, because k_i > 0, θ > 0, and N/n is bounded. So by Lemma 1 p-2 ≤ 2Ψ(k'; θ') ≤ (1+β)(pn/N)·2Ψ, and

1-2/p ≤ (1+β)·2Ψ/(2Ψ+ε).

This is false if t, 1/p and ζ are small enough and n is large. ∎

**Theorem 2 implies the upper bound of Theorem 1.** Suppose that the upper bound is false for some ε. So for every j = 1, 2, ... the numbers C = n_0 = j are not good enough, and there are lengths 2 ≤ a ≤ b ≤ c with c ≥ j and an l with j ≤ l ≤ c for which the Ramsey number is greater than 2(a+b+2c)+εc. Choose a subsequence with strictly growing c for which (a/c, b/c) converges to some (k_1, k_2). Then 0 ≤ k_1 ≤ k_2 ≤ 1, and l → ∞. Put k_3 = θ = 1. Some k_i may be 0, so we choose z with 0 < z ≤ min(1, ε/12) and take the capacities max(k_1, z), max(k_2, z), 1 and θ = 1. They are positive and in the right order, a ≤ (k_1+o(1))c ≤ (max(k_1, z)+o(1))c, and in the same way for b, and l ≤ c. By Lemma 2 with n = c and ε/3 in place of ε, and Theorem 2, the Ramsey number is at most

(2(max(k_1, z)+max(k_2, z)+2)+ε/3)c+1 ≤ (2(k_1+k_2+2)+2ε/3)c+1.

But 2(a+b+2c) = (2(k_1+k_2+2)+o(1))c. So for large c the Ramsey number is less than 2(a+b+2c)+εc, a contradiction. ∎

So it remains to prove Theorem 2.

## 5. A minimal counterexample

In this section 0 ≤ k_1 ≤ k_2 ≤ k_3 = θ, S = k_1+k_2+k_3 and B = S+k_3. We say "set" for a legal set of types without separated words (point types and star types), with weights such that the loads fit. Suppose that Theorem 2 is false for k. Among all sets with a value T > B choose one such that

(number of types, number of star types, number of hubs, number of halves, number of labels in use)

is smallest in the lexicographic order. The hubs and halves of all types in all colours are counted. Such a set exists, because this order is a well-order. We call it a *minimal* set P with weights w. All its weights are positive. For a label K of a colour i let H, Q and I be the total weights (not halved) of the types that have there a hub, a half or a zero. Let κ be the capacity of the colour. So

(5) 2H+Q ≤ 2κ.

The number of the star types stands in the second place of the order. Only Lemma 5(b) needs this. In the other proofs the number of star types does not grow when we change P.

**Lemma 3.** If a label has a hub, then H+Q+I > 2κ, and so I > H.

*Proof.* Change all values at this label to 1/2. All types with this label are now compatible through this colour. So the set stays legal (types that become equal are joined and their weights are added), T stays the same, and there are fewer types, or as many types and star types and fewer hubs. By minimality the loads do not fit any more. Only this label has changed, so (H+Q+I)/2 > κ. Subtract (5). ∎

**Lemma 4.** Let x in P be a *point type* without a hub, and let Z be the set of the even colours in which x is a zero. Then k(Z) < 2S-B, where k(Z) is the sum of the k_i with i in Z.

*Proof.* x is compatible with every type of P, also with itself, and only through even colours. Let a_i be the total weight of the types that are compatible with x through i, x included if x_i ≥ 1/2. By (5) a_i ≤ H+Q ≤ 2k_i if x_i is a half, and a_i ≤ H ≤ k_i if it is a zero. So B < T ≤ Σ_x w_x ≤ a_1+a_2+a_3 ≤ 2S-k(Z). ∎

For star types without a hub we get no such condition, and we use none.

**Lemma 5 (witnesses).** Let x be in P.

(a) Let i be a colour in which x has a value x_i > 0. If x_i = 1/2, suppose that x has another positive value. Then P contains a type y ≠ x with the same label in i, with y_i = 1-x_i, such that x and y are compatible through no colour other than i.

(b) Let x be a star type with x_o = 0. Then P contains a star type y ≠ x with the same label in o, with y_o = 1, such that x and y are compatible through no even colour.

*Proof.* (a) Lower x_i by 1/2. No load grows, T stays the same, and x still has a value ≥ 1/2. If the new type is in P already, join the two. All types were compatible with the type that was there, so the set is legal and has fewer types, a contradiction. Otherwise the numbers of types and star types are the same, and there are fewer hubs, or as many hubs and fewer halves. By minimality the new set is not legal. So some y ≠ x in P was compatible with x, and it is not any more. It was compatible with x through i only, and x_i+y_i = 1.

(b) Replace x by the point type x' that has the same labels and values in the even colours, and give it the weight w_x/2. The value T stays the same, because x had the factor 1/2 and x' has the factor 1. The loads in the even colours do not grow, and the load in o does not change, because x_o = 0. As x has a value ≥ 1/2 and x_o = 0, it has one in an even colour, and so has x'. If x' is in P already, add the weight w_x/2 to it; then the set is legal and has fewer types, a contradiction. Otherwise the number of types is the same, and there are fewer star types. By minimality the new set is not legal. So some y ≠ x in P is not compatible with x', but it was compatible with x. So y was compatible with x through o only. Then y is a star type with the same label in o and y_o ≥ 1-x_o = 1. ∎

**Lemma 6.** Two labels in use of the same colour (even or odd) have loads with a sum greater than the capacity of the colour.

*Proof.* Otherwise make them one label. Pairs stay compatible, all loads fit, and there are fewer labels (or fewer types, if two types become equal). The numbers of star types, hubs and halves do not grow. ∎

**Lemma 7.** Let D be a set of some of the four colours 1, 2, 3, o, but not of all of them. A point type counts as a zero in o. Then the types of P that are zeros in all colours of D have a total weight (not halved) of at most F(capacities of the colours not in D). For D = ∅ this is (1).

*Proof.* Give the point types the value 0 at some label of o, the same for all. This does not make two types incompatible. Two of the types in question are compatible through a colour outside D, and each of them has a value ≥ 1/2 outside D. So they form a legal set of ordinary types if we restrict them to the colours outside D. (Types that become equal are joined and their weights are added.) ∎

**Lemma 8 (at most three colours).** For one, two or three colours F(k) ≤ Σ k_i+max k_i.

This is [F], Lemma 10. For one and two colours the proof there is by hand. For three colours it follows from the theorem of Figaj and Łuczak on three even cycles, or from a small certificate of its own (called T3 there), so that this theorem is not needed. For four colours we use only the bound (1). So in Lemma 7 the bound may be replaced by

(6) Σ_{i not in D} κ_i+max_{i not in D} κ_i if D ≠ ∅, and 2(k_1+k_2+k_3+θ) if D = ∅,

where κ_i is the capacity of the colour i.

**Lemma 9 (exchange).** There are no real numbers m_x (x in P), not all 0, with Σ_x g_x m_x = 0, such that for every label of every colour i the sum of m_x·x_i over the types with this label is at most 0.

*Proof.* Otherwise replace the weights w_x by w_x+z·m_x with z > 0. The value stays T, and no load grows. Some m_x is negative, because all g_x are positive. Take the first z at which a weight becomes 0, and leave out the types with weight 0. The rest is legal and has fewer types, a contradiction. ∎

*The special case for two types.* P has no two different types x and y such that in every colour i with y_i > 0 the type x has the same label and g_x·y_i ≤ g_y·x_i. (Take m_x = -g_y and m_y = g_x.) We say then that x and y *exclude* each other. If both types are of the same kind, the condition is y_i ≤ x_i. If x is a star type and y a point type, it is y_i ≤ 2x_i. If x is a point type and y a star type, it is 2y_i ≤ x_i.

## 6. The search

We treat all k at once. The cone 0 ≤ k_1 ≤ k_2 ≤ k_3 = θ consists of all sums, with factors ≥ 0, of the three *rays* (k_1, k_2, k_3 | θ) = 001|1, 011|1 and 111|1. The claim B(k) = k_1+k_2+2k_3 is 2, 3 and 4 there. An inequality that is linear in k holds in the whole cone if it holds at the three rays. For k = 0 Theorem 2 is trivial by (1). We show that there is no minimal set P for any other k in the cone.

By Lemma 4 a set Z of even colours can be the set of the zeros of a point type without a hub only if 2S-B-k(Z) > 0. As this is linear in k, we say that Z is *possible* if it holds at some ray.

**The roots.** The *profile* of a point type is the list of its three values, with h for 1/2, and the letter p: for example 1h0p. Let L be the list of all profiles with at least one hub, and of those profiles without a hub, but with at least one half, for which the set of the zeros is empty or possible. These are 23 profiles: of the 26 profiles that are not 000p only h00p, 0h0p and 00hp are missing. We put L in some order. For every profile in L we show

- (a) no minimal P has a point type of this profile and no point type of a profile before it.

*Why this is enough.* Suppose that there is a minimal P. Going through the list, we see that P has no point type of a profile in L. By Lemma 4 there are no other point types. So all types of P are star types, and by (1) T = Σ w_x/2 ≤ k_1+k_2+k_3+θ = B, a contradiction to T > B. ∎

The three even capacities are different in general, so all orders of the values count as different profiles. There is no use of symmetry.

**Nodes.** Each of the statements (a) is shown by a tree, and the point type in question, with the profile r, is its *root*. At a node of the tree there is a list Φ of types that are assumed to be in P, the root first. The labels of the types in Φ have names. A *pattern* is of the kind "point" or "star" and gives every even colour, and for the kind "star" also the colour o, a value and a label. The label is either a name or the sign ∗ for "some label without a name". Every type of P has exactly one pattern. The node has a list A of patterns. The following holds at every node: *if P is minimal, contains Φ and satisfies the assumptions of the root and of the branches above, then every type of P has a pattern in A.* A node is closed if we see that no such P exists.

At the root the three even labels of the root have names, and there is no name in the colour o. A contains all patterns of both kinds with a positive value that are compatible with the root through a named label, except the point patterns with a profile before r and those without a hub whose set of zeros is not empty and not possible. No star pattern is left out for one of these two reasons.

**Branching.** Take a pattern y in A that is not a type of Φ. In the first branch P contains a type of the pattern y. This type joins Φ, its labels without a name get names, and the patterns in A are refined: in every colour with a new name, a pattern with the label ∗ is replaced by two patterns, one with the new name and one with ∗, where ∗ now means a label that still has no name. (A point pattern has no label in o, so it is not changed by a new name in o.) Of the refined patterns only those are kept that are compatible with the new type through a named label. This is right, because all labels of the new type have names and every type of P is compatible with it. When this branch is closed, no type of P has the pattern y, and y is deleted from A.

**The exchange rule.** Let x_1, ..., x_f be the types of Φ, and let m_1, ..., m_f be integers (all numbers of the rule may be multiplied by a common positive factor, so -M/g_t need not be an integer) with M = Σ g_{x_j} m_j ≠ 0. A pattern t in A that is not a type of Φ is deleted if the numbers m_1, ..., m_f for x_1, ..., x_f and -M/g_t for t give sums that are at most 0 at all named labels and also at the labels of t without a name. *Reason:* a type of P with the pattern t would be different from all types in Φ, and Lemma 9 forbids these numbers. A label of t without a name does not occur in Φ, so nothing else is added there.

**The witness rule.** By Lemma 5 the following entries of a type of P need a witness in P: every positive value, except a half of a type whose other values are all 0, and the value 0 of a star type in the colour o. A pattern z can be a witness for the pattern y in the colour i if z has a label and a value in i, the label is the same (a name or ∗), the value is 1-y_i, there is no other colour in which y and z have the same named label and values with a sum of at least 1, and y and z do not exclude each other. (For this, one of them has, at every label where the other one is positive, the same named label and a value that is large enough, as in the special case of Lemma 9.) If no pattern in A can be a witness, y is deleted. This is repeated as long as possible.

**Inequalities.** The unknowns are the total weights w_j ≥ 0 (not halved) of the types with the pattern j, for j in A. The following inequalities hold at the node. H, Q and I are sums of unknowns, and all right sides are linear functions of k in the cone, because the order of the capacities is fixed. The colour i may be even or o, if nothing else is said, and κ_i is its capacity.

| name | inequality | reason |
|---|---|---|
| L | the load of a named label of colour i is at most κ_i | definition |
| T | H+Q+I ≥ 2κ_i for a named label with a hub in Φ | Lemma 3 |
| Q | H-I ≤ 0 for a named label | Lemma 3, if there is a hub; else H = 0 |
| U | the same for the sum over all labels of one colour without a name | Lemma 3 |
| R | the loads of two named labels of colour i add up to at least κ_i | Lemma 6 |
| M | for a set D of colours, not all of them: the patterns that are zeros in all colours of D (point patterns count as zeros in o) have a total weight of at most (6) | Lemma 7 and Lemma 8, or (1) |
| Z | 0 ≤ 2S-B-k(Z), if Φ has a point type without a hub whose set of zeros in the even colours is Z ≠ ∅ | Lemma 4 |

Write them with the sign ≤, multiply some of them by integers > 0 and add. The result is an inequality Σ_j b_j·w_j ≤ r(k), where the b_j are numbers and r(k) is linear in k. Every b_j is an integer multiple of 1/2. Let g_j be 1 for a point pattern and 1/2 for a star pattern, so T = Σ_j g_j w_j.

**Certificates.** A node is closed if we know such a sum with one of the following two properties.

- For some b > 0 we have b_j ≥ b·g_j for all j in A, and r(k) ≤ b·B(k) at every ray. Then b·T ≤ Σ b_j w_j ≤ r(k) ≤ b·B(k) in the whole cone, in contradiction to T > B(k). So a star pattern needs only half of the coefficient of a point pattern.
- All b_j are ≥ 0, and r(k) < 0 at every ray. Then r(k) < 0 for all k ≠ 0 in the cone, in contradiction to Σ b_j w_j ≥ 0.

A node is also closed if a type of Φ has been deleted from A.

**Clauses.** Take a sum of inequalities as above that are valid at a node, and let b > 0 be such that 2b is an integer and r(k) ≤ b·B(k) at every ray. Then P contains a type whose pattern j has b_j < b·g_j. (Otherwise we get the same contradiction as before.) Such a statement is called a *clause*, and the patterns with b_j < b·g_j are its *members*. A clause that is true at a node is true at all nodes below it. There the members are worked out anew: a name that was given after the clause was made counts as ∗ in b_j.

A clause is used as follows. If a type of Φ is a member, it says nothing more. If A has no member, no such P exists: all patterns are deleted from A, and the node is closed. Otherwise a pattern y in A that is not a member is deleted, if there is no member z such that y and z could be compatible (in some colour they have the same label, a name or ∗, and values with a sum of at least 1) and do not exclude each other. *Reason:* P contains a type of the pattern of some member z. A type with the pattern y is a different type of P, so both conditions hold.

**Result.** All 23 trees close. They have 423,820 nodes in all. The table gives them in the order of the roots (down the columns). The number of nodes counts the nodes that are written in the files, with those in branches that turn out to be excluded already.

| root | nodes | root | nodes | root | nodes |
|---|---|---|---|---|---|
| hh0p | 13 | 101p | 10,227 | 0h1p | 2,915 |
| h0hp | 10 | 011p | 8,765 | 11hp | 90,063 |
| 0hhp | 19 | 111p | 116,074 | 1h1p | 75,147 |
| hhhp | 40 | 1h0p | 4,207 | h11p | 66,948 |
| 100p | 610 | h10p | 3,410 | 1hhp | 9,063 |
| 010p | 504 | 10hp | 4,350 | h1hp | 8,268 |
| 001p | 565 | 01hp | 3,803 | hh1p | 5,962 |
| 110p | 9,928 | h01p | 2,929 |  |  |

So there is no minimal set P for any k ≠ 0 in the cone. This proves Theorem 2, and so Theorem 1. ∎

## 7. Checking

    JOBS=2 sh make-three-even-one-odd.sh OUTPUT-FOLDER

The script [make-three-even-one-odd.sh](make-three-even-one-odd.sh) builds the programs, makes all certificates from nothing, compares the list of the files made with the list of the files expected, and then runs both checking programs on all files. At the end it prints `PROVED: all 23 roots, both checking programs`, and its exit code is 0. It needs a C++ compiler for C++17 with 128-bit integers (g++) and a Unix shell with xargs. It can be stopped and started again with the same folder: a certificate gets its final name only when its search has ended without an error. The certificates have about 81 MB as plain text. They took about 8 minutes of processor time to make, and the two checking programs took about 10 and 6 minutes. The certificates are not stored here, because they are too large.

To check files that are there already:

    g++ -O2 -std=c++17 -o check code/cycles_three_even_one_odd_check.cpp
    cd OUTPUT-FOLDER/certificates && PATH-TO/check $(cat ../expected)

The files have to be given in the order of the roots, which is the order in the file `expected`. The last line is `PROVED`, and the exit code is 0, if all is right.

The proof does not depend on the search program [code/cycles_three_even_one_odd_search.cpp](code/cycles_three_even_one_odd_search.cpp). It solves linear programs in floating point. So with another processor or compiler the trees and the numbers of nodes can be different. This does no harm if the checking programs accept them.

**What the checking programs do.** [code/cycles_three_even_one_odd_check.cpp](code/cycles_three_even_one_odd_check.cpp) works with integers only: all values are doubled, and sums are formed with 128 bits. It has its own table of the rays and claims. It builds the lists A, the refinements and the inequalities from the rules of Section 6, and reads from the files only the steps. It checks every step of every file. It also makes the list of the roots from Lemma 4, checks that there is an accepted file for each of them, that a file leaves out only profiles whose files were accepted before it, and that k_1+k_2+k_3+θ ≤ B at the rays, which is the last step for star types only. [code/cycles_three_even_one_odd_check2.cpp](code/cycles_three_even_one_odd_check2.cpp) does the same. It was written separately from the text of Section 6 and is organised differently.

**Format of the files.** There is one file for each root, in plain text. A pattern is written as four pairs of a label and a value, for the colours 1, 2, 3, o: a letter is a named label (a is the first name in its colour, b the second one, and so on), `*` is a label without a name, and 0, h, 1 are the values. A point pattern has `t0` in the place of the colour o. Colours, labels and clauses are counted from 0; the odd colour has the number 3.

- `H k1 k2 k3 θ B ... root PROFILE excluded...` is the first line: the three rays, each with its claim, the root, and the profiles before it, which are assumed not to occur.
- `B y` opens the branch in which P contains a type of the pattern y. The lines of this branch follow, up to its `P` or `X`. After it y is deleted. If y is not in A any more, the lines up to the end of this branch are skipped, because there is nothing to show. Their nodes are counted, and their clauses keep their numbers.
- `E m1 .. mf` is the exchange rule with these numbers for the types of Φ.
- `W` is the witness rule, repeated until nothing changes.
- `C rows` states a clause, with the least b ≥ 1/2 that is allowed. The clauses of a file are numbered in their order. A clause made in a branch may not be used after the branch is closed; its number is not given again. In the same way the names given in a branch are forgotten at its end.
- `c` states a clause with the rows of the last `P` line before it in the file, also if that line is in a part that is skipped. They have to be valid at the present node.
- `N i j ..` uses the clauses i, j, ... in this order. If a clause has no member, all patterns are deleted. The file may go on after this; branches `B y` that follow are then skipped, up to the `X` of the node.
- `P rows` closes the node by a certificate.
- `X` closes the node because a type of Φ was deleted or a clause has no member.
- `END` is the last line.

A row like `L0,1:3` means: inequality L, colour 0, label 1, multiplier 3. The other forms are `Tc,l`, `Qc,l`, `Uc`, `Rc,l,l'`, `Mz` and `Zz`, where z is the sum of 2^c over the colours c in the set. `M0` is the inequality M with the empty set.

**What is checked by computer, and what is not.**

- The checking programs cover the statement (a) of Section 6 for all 23 profiles.
- By hand are Section 2, Lemma 1 and the reduction in Sections 3 and 4, the lemmas of Section 5, and the reasons for the rules in Section 6.

**What could be wrong.**

- An error in the rules of Section 6 themselves would not be found by either checking program.
- We quote the regularity lemma, and Lemma 10 of [F]. The proof of that lemma for three colours uses either the theorem of Figaj and Łuczak or the certificate T3 of that page, which `sh make-four-any-lengths.sh OUTPUT-FOLDER T3` makes and checks in less than a minute.
- The list of known results may be incomplete.

This text is not peer reviewed, and it is not formalised in Lean.
