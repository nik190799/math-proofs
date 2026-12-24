# The Ramsey number of long odd cycles of different lengths, with explicit conditions

## 1. Results

Graphs are finite and simple. C_{2l+1} is the cycle with 2l+1 edges. For integers k ≥ 2 and l_1, ..., l_k ≥ 1 let

R(C_{2l_1+1}, ..., C_{2l_k+1})

be the least N such that every colouring of the edges of the complete graph K_N with the colours 1, ..., k contains, for some i, a C_{2l_i+1} with all edges of colour i. We always write l = max l_i.

This page is a supplement to [proof-cycles-odd-exact.md](proof-cycles-odd-exact.md), which we call **the equal-length page**. There the case l_1 = ... = l_k = l is treated.

**Theorem 1 (exact value).** Let k ≥ 2, l = max l_i ≥ 2^{12k+182} and min l_i ≥ 2^{4k+45}. Then

R(C_{2l_1+1}, ..., C_{2l_k+1}) = 2^k·l + 1.

So only the longest cycle matters, and the condition on the shorter ones does not depend on l.

*The formula is not new.* For fixed k ≥ 3, when all lengths are sufficiently large, it is Theorem 9.15 of Jenssen and Skokan (arXiv 1608.05705). They give no explicit bound for "sufficiently large". For k = 2 it is classical. What we add is the explicit range. See Section 7.

**Theorem 2 (colourings on 2^k·l points).** Let k and the l_i be as in Theorem 1. Suppose the edges of K_N with N = 2^k·l are coloured with the colours 1, ..., k and there is no C_{2l_i+1} of colour i for any i. Then the set of points is the union of 2^{k-1} disjoint sets U of **exactly 2l points** each, and each U has a colour c and a subset W with the following properties.

- |W| ≥ 1.978l, and every edge that lies inside U and has at least one end in W has the colour c.
- l_c = l.

In particular, if only one of the numbers l_i is equal to l, then c is this colour i for all the sets U.

**Proposition 3 (short cycles).** Let 1 ≤ f ≤ k-1, and let S be a set of f colours such that some colour i outside S has l_i = l. Suppose that K_{2^f+1} has a colouring with the colours of S in which, for every i ∈ S, there is no odd cycle of colour i with length at most 2l_i+1. Then

R(C_{2l_1+1}, ..., C_{2l_k+1}) ≥ 2^k·l + 2^{k-f}·l + 1.

*Two consequences.* (a) K_5 is the union of two cycles with 5 edges. So for k = 3 and l_2 = l_3 = 1 we have R(C_{2l+1}, C_3, C_3) ≥ 10l + 1 for every l, while the formula of Theorem 1 would give 8l + 1. (b) **A lower bound on min l_i that depends on k is necessary in Theorem 1**, however large l is. This uses a quoted result of Day and Johnson; see Section 6.

Section 2 contains the lower bound. The upper bound and Theorem 2 are proved in Sections 3 to 5, and Proposition 3 in Section 6.

## 2. The lower bound, and what we use from the equal-length page

**The lower bound (classical).** Let l = l_1, say. Start with K_{2l}, all edges in colour 1. For i = 2, ..., k take two disjoint copies of the coloured graph we have, and give colour i to all edges between the copies. At the end there are 2^k·l points. The components of colour 1 have 2l points, so there is no C_{2l+1} in colour 1. Every other colour is bipartite, so it contains no odd cycle. So R(C_{2l_1+1}, ..., C_{2l_k+1}) ≥ 2^k·l + 1, for all l_i ≥ 1.

**What we use.** Sections 2, 3, 4 and 6 of the equal-length page are used without any change. In Sections 2 and 6 no length of a cycle occurs. Lemma 2 there depends on ρ only: it gives paths of one fixed length s = ⌊5Λ/ρ⌋, where Λ = ln(1/ρ). Lemma 3 and Section 4 are already stated there for different lengths l_i. They need ρ ≤ 1/250, 2l_i ≥ s for **all** i, and g(N) ≤ l for the **maximum** l only. The two theorems quoted there (Erdős–Gallai and Kopylov) are also used here, in the same form.

What changes is Sections 7 and 8 of that page. The steps have the same names here. The steps cleaning, (P0), (P1), (Q3), (E1), (E2) and (E3) are written out in full below. For (Q1), (Q2), (Q4) and (Q5) the text of the equal-length page is valid word for word, and we repeat the statements.

**The main change.** In the equal-length page a path with 2l+1 edges in a mixing part shows that this part has more than 2l points. Here a path with 2l_i+1 edges can lie in a much smaller mixing part. So we do the cleaning for all mixing parts with more than l points, we state (P0) for these parts only, and we count the edges in the small parts trivially.

## 3. The set-up

Let k ≥ 2, l = max l_i ≥ 2^{12k+182} and min l_i ≥ 2^{4k+45}. Let

N = 2^k·l + e, where e = 1 or e = 0,

and suppose the edges of K_N are coloured with the colours 1, ..., k and there is no C_{2l_i+1} of colour i for any i. For e = 1 we shall find a contradiction. This proves Theorem 1. For e = 0 we shall prove Theorem 2. As in the equal-length page put

ρ = 2^{-3k-38}/k², Λ = ln(1/ρ) = (3k+38)·ln 2 + 2 ln k, η = 2^{-k-34}/k, g = g(N).

**The condition on the short lengths.** We claim that

(1) 5Λ/(2ρ) ≤ 2^{4k+45} for all k ≥ 2. So **2l_i ≥ 5Λ/ρ ≥ s for all i.**

Let q(k) = 5Λ/(2ρ) = (5/2)·Λ·k²·2^{3k+38}. For k = 2, 3, 4 we have log_2 q(k) < 52.4, 56.7, 60.6, and 4k+45 = 53, 57, 61. For larger k we use induction. The quotient Λ/k = 3 ln 2 + (38 ln 2 + 2 ln k)/k decreases with k, since the derivative of the last term has the sign of 2 - 38 ln 2 - 2 ln k < 0. So for k ≥ 4

q(k+1)/q(k) ≤ 8·((k+1)/k)³ ≤ 8·(5/4)³ = 15.625 < 16.

This proves (1).

**Size of g.** The claim g ≤ 2^{-2k-35}·l/k is proved in Section 7 of the equal-length page for 2^k·l+1 points. Only k, l and ρ occur in that proof. As g(n) does not decrease when n grows, the claim holds for e = 0 too. In particular g ≤ l. As ρ ≤ 1/250 and by (1), Section 4 of the equal-length page applies to our colouring, with our l_1, ..., l_k. We use its notation: kept and deleted edges, Del, the parts of a colour, V_0^i, V_1^i, V_∗^i, V_τ, m = l+g, M = N/(2m), β', v and y.

**Closeness to O.** Here only N, l, g and ρ occur. For e = 0 and for e = 1 we have

2^{k-1} - 2^{k-1}·g/l ≤ 2^{k-1}·l/(l+g) ≤ M ≤ N/(2l) ≤ 2^{k-1} + 1/(2l),

and these are the only bounds on M that are used in this step of the equal-length page. So as there we get β' < η/8, 2^k - H(y) ≤ η and |y| ≤ 2^{k-1} + 1/100, and Lemma 7 there gives a vector x∗ ∈ O with

|v - x∗| ≤ 0.0101.

Also 2l ≤ 2m ≤ 2.001l and |Del| ≤ 2kρN² ≤ 2^{-k-36}·l²/k, as there.

## 4. The structure of the colouring

**Cleaning.** *In every colour there are fewer than 2^k mixing parts with more than l points*, since N < 2^k·(l+1). For each of them, with h points say, we have g(h) ≤ g ≤ l < h. So Lemma 2 of the equal-length page gives a set R of g(h) points in this part. Let R∗ be the union of all these sets R, over all colours. Then

|R∗| ≤ k·2^k·g ≤ 2^{-k-35}·l ≤ 10^{-6}·l.

Let Bad be the set of points on more than l/1000 deleted edges. So |Bad| ≤ 2000·|Del|/l ≤ 10^{-6}·l. Put V' = V \ (R∗∪Bad).

**(P0)** *Let i be a colour and let P be a mixing part of colour i with more than l points. Then there is no path with 2l_i+1 kept edges of colour i inside V'∩P. So there is also no path with 2l+1 such edges inside V'∩P.*

Suppose there is such a path with 2l_i+1 edges. By (1) we have 2l_i+1-s ≥ 1. Cut off s edges at one end, so that a path with 2l_i+1-s ≥ 1 edges is left. Its two ends are different and lie in V', so they are outside the set R of P. By Lemma 2 they are joined by a path with s edges of colour i with all inner points in R. The first path has no point in R. So the two paths together are a cycle of colour i with (2l_i+1-s)+s = 2l_i+1 edges, a contradiction. The second statement follows, as l_i ≤ l and a path with 2l+1 edges contains one with 2l_i+1 edges.

*(In a mixing part with at most l points there may be paths with 2l_i+1 edges. We say nothing about them.)*

**(P1)** *The support of x∗ has no word of weight 2.* Suppose x∗_τ = 2 and let i, j be the places of the two stars of τ. Then |V_τ| = 2m·v_τ, so 3.979l ≤ |V_τ| ≤ 4.03l. A kept edge inside V_τ cannot have a colour c with τ_c ∈ {0,1}, since then both ends lie on the same side of the bipartite parts of colour c. So all kept edges inside V_τ have colour i or j. Let U' = V_τ∩V'. So |U'| ≥ 3.978l, and every point of U' is on at most l/1000 deleted edges.

*One of the two colours is connected (by kept edges) on a set U ⊆ U' with |U| ≥ 3.977l.* Consider the components of colour i on U'. First suppose that the union A of some of them satisfies l/1000 < |A| ≤ |U'|/2, and let B = U' \ A. All kept edges between A and B have colour j. Two points of A have a common neighbour in B in colour j, as |B| > 2l/1000, and every point of B has a neighbour in A in colour j, as |A| > l/1000. So colour j is connected on U = U'. Now suppose there is no such A. Then some component has more than |U'|/2 points. Otherwise all components would have at most l/1000 points, and adding them one by one we would find a union A as above. All other components together have at most |U'|/2 points, so at most l/1000 points. So the large component is the set U.

By symmetry let colour i be connected on U, and let u = |U|, so 3.977l ≤ u ≤ 4.03l.

*Colour i.* As τ_i = ∗, all points of U lie in mixing parts of colour i. No kept edge joins two parts, and colour i is connected on U. So U lies in **one** mixing part P of colour i, and P has more than l points. By (P0), colour i has no path with 2l+1 kept edges in U, that is, no path on 2l+2 points. By Kopylov's theorem with K = 2l+1 it has in U at most

max{ C(2l,2) + u - 2l, C(l+1,2) + l(u-l-1) } ≤ max{ 2l² + 2.1l, lu - l²/2 } ≤ 3.54l²

kept edges, where C(a,2) = a(a-1)/2.

*Colour j.* As τ_j = ∗, the set U is the disjoint union of the sets F = U∩P, where P runs over the mixing parts of colour j. Every kept edge of colour j inside U lies inside one of the sets F. If P has more than l points, then F has no path with 2l_j+1 kept edges of colour j, by (P0). So by Erdős–Gallai with q = 2l_j+1 the set F spans at most l_j·|F| ≤ l·|F| kept edges of colour j. If P has at most l points, then F spans at most |F|(|F|-1)/2 ≤ l·|F| edges. The sum over all F is at most lu.

*The count.* At most u·l/2000 pairs inside U are deleted. So u(u-1)/2 ≤ 3.54l² + lu + ul/2000. But u(u/2-l) increases for u ≥ l, so

u(u/2-l) - u/2 - ul/2000 ≥ 3.977·0.988·l² - 0.003·l² > 3.92l².

This is a contradiction, and (P1) is proved.

So 𝓜 := supp x∗ is a partition of the cube into 2^{k-1} edges, that is, a perfect matching of the cube {0,1}^k, and x∗_τ = 1 for τ ∈ 𝓜. For τ ∈ 𝓜 let c(τ) be the colour i with τ_i = ∗.

**(Q1), (Q2), (Q4).** As in the equal-length page we now remove at most 10^{-6}·l further points from the sets V_τ∩V' and get sets W_τ ⊆ V_τ∩V', τ ∈ 𝓜, with:

(Q1) |W_τ| ≥ 1.978l for τ ∈ 𝓜, and the set Z of all points of V in no W_τ has at most 0.021l points. Every point of every W_τ is on at most l/1000 deleted edges.

(Q2) All kept edges inside W_τ have colour c(τ).

(Q4) For σ ≠ τ in 𝓜 and every colour j, there is no kept edge of colour j between W_σ and W_τ, or there is a matching of 2^{k+2} such edges.

Only the number of points and of deleted edges is used for this, and no length l_i.

**(Q3)** *All kept edges between W_σ and W_τ, σ ≠ τ in 𝓜, have colours in Δ(σ,τ) := {j : {σ_j,τ_j} = {0,1}}.* Suppose a kept edge ab, a ∈ W_σ, b ∈ W_τ, has a colour j not in Δ(σ,τ). Then it does not join V_0^j to V_1^j, so it lies in a mixing part P of colour j, and σ_j = τ_j = ∗, that is, j = c(σ) = c(τ). By (Q1) and (Q2) every point of W_σ is joined by kept edges of colour j to all other points of W_σ except at most l/1000, and the same holds for W_τ. As |W_σ| ≥ 1.978l, any two points of W_σ have a common neighbour in W_σ in these edges. So W_σ is connected in colour j by kept edges, and W_σ ⊆ P. In the same way W_τ ⊆ P. So **P has more than l points**. Choosing the points one after the other, we find a path with l kept edges of colour j in W_σ that ends in a, and one in W_τ that starts in b. This is possible, since at most l+1 points are used on each side and each step excludes at most l/1000 further points. With ab this is a path with 2l+1 kept edges of colour j in V'∩P, against (P0).

As in the equal-length page let Γ_j be the graph on the set 𝓜 in which στ is an edge if the second case of (Q4) holds for the colour j. Any two σ ≠ τ in 𝓜 are joined in at least one Γ_j. If στ is an edge of Γ_j, then j ∈ Δ(σ,τ) by (Q3). So the value τ_j is a proper 2-colouring of Γ_j on the points that are not isolated, and every τ with c(τ) = j is isolated in Γ_j.

**(Q5)** *Zigzags. Let σ ∈ 𝓜 and j ≠ c(σ). Then there is π ∈ 𝓜, π ≠ σ, with the following property. For any two points a ≠ a' of W_σ, every even t with 2 ≤ t ≤ 2l and every set of at most l/100 forbidden points not containing a, a', there is a path with t edges from a to a', all of colour j, whose points lie alternately in W_σ and W_π and avoid the forbidden points.* The proof in the equal-length page uses (Q1), (Q3), the matching 𝓜 and the bound t ≤ 2l, and no length l_i. Here l is the maximum, so (Q5) can be used for every even t ≤ 2l_j ≤ 2l.

## 5. The end of the proof

**(E1)** *All edges of K_N inside W_σ, also the deleted ones, have colour c(σ).* Suppose an edge xy inside W_σ has a colour j ≠ c(σ). We use (Q5) with t = 2l_j. This number is even and 2 ≤ 2l_j ≤ 2l. So there is a path from x to y with 2l_j edges of colour j. With xy this is a C_{2l_j+1} of colour j, a contradiction.

**(E2)** *For every point w ∈ Z there is σ ∈ 𝓜 such that all edges from w to W_σ have colour c(σ).* Suppose this is false for w. Then for each σ ∈ 𝓜 we can choose u_σ ∈ W_σ such that the colour j_σ of the edge w u_σ is not c(σ).

*Claim: there are a colour j and σ, τ in one component of Γ_j with j_σ = j_τ = j and σ_j ≠ τ_j.* This is the claim in step (E2) of the equal-length page. Its proof there uses only that 𝓜 is a perfect matching of the cube, that any two members of 𝓜 are joined in some Γ_j, and that j ∈ Δ(σ,τ) for the edges στ of Γ_j. All this holds here, so the claim holds.

*The cycle.* Take j, σ, τ as in the claim, and a shortest path σ = ρ_0, ρ_1, ..., ρ_t = τ in Γ_j. (These ρ_i are words; the number ρ does not occur any more.) The j-th coordinate changes in every step, and σ_j ≠ τ_j, so t is odd, and t < 2^{k-1}. All ρ_i have c(ρ_i) ≠ j, as they are not isolated in Γ_j. Put b_0 = u_σ and a_t = u_τ. By (Q4) we can choose, one after the other for i = 0, ..., t-1, kept edges a_i b_{i+1} of colour j with a_i in the set W of ρ_i and b_{i+1} in the set W of ρ_{i+1}, such that all the points a_0, ..., a_t, b_0, ..., b_t are different: there are 2t+2 ≤ 2^k points, and each point excludes at most one of the 2^{k+2} edges of a matching.

By (Q5), for i = 1, ..., t join b_i to a_i by a path with 2 edges of colour j, and at last join b_0 to a_0 by a path with **2l_j-1-3t** edges of colour j. This number is even, as t is odd. It is at most 2l_j ≤ 2l. It is at least 2, since 3t < 3·2^{k-1} and 2l_j ≥ 2^{4k+46}. As the forbidden points we take each time all the other chosen points and all points of the paths found before. When we use (Q5), these are at most (2t+2)+t < 2^{k+2} ≤ l/100 points. So together we get a path from u_σ to u_τ with

t + 2t + (2l_j-1-3t) = 2l_j-1

edges of colour j. The point w is not on it, as w ∈ Z. With the edges w u_σ and w u_τ we get a C_{2l_j+1} of colour j, a contradiction. This proves (E2).

**(E3)** *The sets U_σ.* Assign every w ∈ Z to one σ as in (E2), and let U_σ be the union of W_σ and the points assigned to σ. These 2^{k-1} sets partition the N points. By (E1) and (E2) every edge inside U_σ with at least one end in W_σ has the colour c(σ). We claim that

(2) |U_σ| ≤ 2l_c ≤ 2l for every σ ∈ 𝓜, where c = c(σ).

Suppose |U_σ| ≥ 2l_c+1. Choose 2l_c+1 points of U_σ, as many as possible in W_σ. If |W_σ| ≥ 2l_c+1, all of them are in W_σ, and they are the points of a C_{2l_c+1} of colour c. Otherwise all points of W_σ are chosen. These are at least 1.978l points, and at most 2l+1-1.978l = 0.022l+1 of the chosen points are not in W_σ. This is less than half of the number of chosen points. So the 2l_c+1 points can be put on a cycle in which no two points outside W_σ are neighbours. All edges of this cycle have colour c. In both cases we have a C_{2l_c+1} of colour c, a contradiction. This proves (2).

**Proof of Theorem 1.** Let e = 1. By (2) we have N ≤ 2^{k-1}·2l = 2^k·l, but N = 2^k·l+1. This is a contradiction. So R(C_{2l_1+1}, ..., C_{2l_k+1}) ≤ 2^k·l + 1. With the lower bound of Section 2 this proves Theorem 1. ∎

**Proof of Theorem 2.** Let e = 0. The 2^{k-1} sets U_σ are disjoint and have 2^k·l points together, and each has at most 2l_{c(σ)} ≤ 2l points by (2). So |U_σ| = 2l and l_{c(σ)} = l for all σ ∈ 𝓜. Together with |W_σ| ≥ 1.978l, (E1) and (E2) this is the statement of Theorem 2 for the sets U = U_σ, W = W_σ and the colours c = c(σ). ∎

*Remark.* It is not true that a word σ ∈ 𝓜 with l_{c(σ)} < l is excluded by the size of W_σ alone. If for example l_c = 0.99l, a set of 1.978l points contains no C_{2l_c+1}. For Theorem 1 the points of Z are needed, and for Theorem 2 the exact count.

## 6. Short cycles

**Proof of Proposition 3.** Let J be the coloured graph of Section 2 for the k-f colours outside S. One of them has l_i = l; we use this one first. So J is a complete graph on 2^{k-f}·l points, and for no i outside S it contains a C_{2l_i+1} of colour i. Let K be the coloured K_{2^f+1} of the proposition. Replace every point of K by a copy of J, and give all edges between two copies the colour of the edge of K between the two points. This is a colouring of the complete graph on

(2^f+1)·2^{k-f}·l = 2^k·l + 2^{k-f}·l

points. All edges of a colour i outside S lie inside the copies of J, and different copies are disjoint. So there is no C_{2l_i+1} of such a colour. Suppose there is a C_{2l_i+1} of a colour i ∈ S. All its edges join different copies of J. So it gives a closed walk with 2l_i+1 edges of colour i in K. A closed walk of odd length contains an odd cycle that is not longer. So K has an odd cycle of colour i with length at most 2l_i+1, a contradiction. ∎

**The case f = 2.** K_5 is the union of two 5-cycles, so Proposition 3 applies if S consists of two colours with l_i = 1. This gives consequence (a), and for every k ≥ 3 the formula of Theorem 1 fails for all l if two of the lengths are 3 and l is attained by another colour. If S consists of two colours with 2l_i+1 = 3 and 5, or 5 and 5, there is no such colouring of K_5. (Suppose there is one. The second colour has no odd cycle at all, as K_5 has only 5 points. So it is bipartite, and one of its sides has at least 3 points. The first colour contains all edges inside this side, so it contains a triangle.)

**A bound that depends on k is necessary.** Day and Johnson (arXiv 1602.07607, Corollary 6) proved: there is a constant c ≈ 4.7685 such that for f ≥ c·2^{(t²-3t+2)/2} the graph K_{2^f+1} has a colouring with f colours in which every odd cycle of one colour is longer than 2^t. Let k ≥ f+1, let S be a set of f colours with 2l_i+1 ≤ 2^t for all i ∈ S, and let l be attained outside S. By Proposition 3 the formula of Theorem 1 is false for these lengths, **for every l**. So a condition min l_i ≥ L_0 with a constant L_0 for all k is not enough, whatever we demand of l. The condition min l_i ≥ 2^{4k+45} in Theorem 1 is far from this lower bound, which grows only like 2^{√(2 log_2 k)}, and we do not know the truth.

*Where the condition min l_i ≥ 2^{4k+45} comes from.* It is used in (1), for Lemma 3 and in (P0): we cut s edges off a path with 2l_i+1 edges, and s is about 5Λ/ρ. The condition on l is the one of the equal-length page, for the same reasons.

## 7. Related work and status

- **Jenssen and Skokan** (Exact Ramsey numbers of odd cycles via nonlinear optimisation, arXiv 1608.05705). Their Theorem 9.15 says: for all k ≥ 3 there is N_k such that R(C_{n_1}, ..., C_{n_k}) = 2^{k-1}(n_k-1)+1 for all odd N_k ≤ n_1 ≤ ... ≤ n_k. With n_k = 2l+1 this is the formula of Theorem 1. So Theorem 1 is their theorem with explicit conditions. They write of their method that it gives no effective bound on how large the lengths must be with respect to k. What our proof takes from their paper is described in Section 10 of the equal-length page; in particular Section 5 here follows the last section of their paper.
- **Two colours.** For k = 2 the formula is R(C_{2l_1+1}, C_{2l_2+1}) = 4l+1. This is classical (Bondy and Erdős, Faudree and Schelp, Rosta), and it holds for all l_1, l_2 ≥ 1 except l_1 = l_2 = 1. We know it only as quoted. So Theorem 1 says nothing new for k = 2.
- **Allen, Brightwell and Skokan** (Ramsey-goodness—and otherwise, arXiv 1010.5079, Corollary 26): R(C_n, C_{m_1}, ..., C_{m_r}) = 2^r·(n-1)+1 for fixed odd m_1, ..., m_r with m_s > 2^s for all s, and all sufficiently large n. So if one cycle is much longer than all others, much weaker conditions on the short cycles are enough. Theorem 1 does not contain this.
- **Day and Johnson** (Multicolour Ramsey numbers of odd cycles, arXiv 1602.07607): quoted in Section 6.

We have not found Theorem 1 with explicit conditions, or Theorem 2, in the literature. Our search was short, and we cannot exclude that they are known. The construction in Proposition 3 is a standard one, and we do not claim it as new. We do not know what happens when several lengths are of the size of l and some other length is below 2^{4k+45}.

The program code/cycles_odd_mixed.py checks the numerical inequalities of Sections 3 to 5 for 2 ≤ k ≤ 400 and the smallest allowed lengths, the steps of the induction for (1), all 1024 colourings of K_5 with two colours, and the construction of Proposition 3 for f = 2 in some small cases. It does not test the steps (P0) to (E3) beyond their constants and the lengths of the cycles, and it does not test what is used from the equal-length page. These tests are not part of the proof, and the small cases are far below the range of l in Theorem 1.

This text has not been peer reviewed, and no human expert has read it.

Worked out with the help of an AI assistant.
