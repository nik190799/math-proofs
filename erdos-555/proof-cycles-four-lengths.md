# Four colours, three long even cycles of one length and one of another

## 1. Result

For n, m ≥ 2 let N(n, m) be the least N such that every colouring of the edges of the complete graph K_N with the colours 1, 2, 3, 4 contains a cycle C_{2n} with all edges of colour 1, 2 or 3 (one of them), or a cycle C_{2m} with all edges of colour 4. So N(n, m) is the Ramsey number of C_{2n}, C_{2n}, C_{2n}, C_{2m}.

**Theorem 1.** For every ε > 0 there is a number n_0(ε) such that

- (a) 4n+2m-5 ≤ N(n, m) ≤ 4n+2m+εn for all n ≥ n_0(ε) and all m with 2 ≤ m ≤ n;
- (b) max(5n+m-5, 3n+2m-3) ≤ N(n, m) ≤ max(5n+m, 3n+2m)+εm for all m ≥ n_0(ε) and all n with 2 ≤ n ≤ m.

The lower bounds hold for all n, m ≥ 2 with m ≤ n in (a) and n ≤ m in (b).

*What is uniform.* The error is ε times the length of the longer cycle, and n_0(ε) does not depend on the shorter one. In (a) this is an error o(n), uniformly in m. In (b) it is o(m), uniformly in n. If m/n stays bounded, this is also o(n). But if m/n → ∞, we do not claim an error o(n), and (b) then says little more than N(n, m) = 2m+o(m). In the same way (a) says only 4n+o(n) if m/n → 0. The number n_0(ε) is not explicit, because the proof uses the regularity lemma. We do not give the exact value for large n and m.

For m ≥ n the maximum is 5n+m if m ≤ 2n, and 3n+2m if m ≥ 2n. For m = n the upper bounds in (a) and (b) are both 6n+εn.

The proof is partly by hand and partly by computer. The computer part is a finite search tree. Every end of a branch is closed by a certificate in integers or by a simple rule for deleting types, and the checking program uses integers only.

**What was known.**

- *Three even cycles of different lengths.* For all a_1, a_2, a_3 > 0 the Ramsey number of the three cycles with 2⌊a_i n⌋ edges is (a_1+a_2+a_3+max{a_1, a_2, a_3}+o(1))n (A. Figaj and T. Łuczak, The Ramsey number for a triple of long even cycles, J. Combin. Theory Ser. B 97, 2007).
- *Four even cycles of the same length.* R_4(C_{2n}) = 6n+o(n): the page [proof-cycles-four-colours.md](proof-cycles-four-colours.md). Before it, the best upper bound we found was 7n+o(n) (C. Knierim and P. Su, Improved bounds on the multicolor Ramsey numbers of paths and even cycles, Electron. J. Combin. 26(1), 2019, P1.26, arXiv 1801.04128). Their theorem is for equal lengths. The same value was claimed earlier, on 6 December 2026, by C. Qiao, Z. Lu and Q. Ying ([The Asymptotic Four-Colour Ramsey Number of Even Cycles](https://github.com/Conrules/the-asymptotic-four-colour-ramsey-number-of-even-cycles)).
- *One cycle much longer than the others.* If n is fixed and m is large, then N(n, m) = 2m+3n-3 (P. Erdős, R. J. Faudree, C. C. Rousseau and R. H. Schelp, Generalized Ramsey theory for multiple colors, J. Combin. Theory Ser. B 20, 1976, Corollary 2, which we know only from a secondary source). This is the lower bound in (b). How large m has to be is not said there, so it gives nothing for lengths that grow together.
- *Four even cycles of different lengths.* We found no value from others. The leading term for all proportions is on the page [proof-cycles-four-any-lengths.md](proof-cycles-four-any-lengths.md).

With a_4 = m/n the formula for three cycles would suggest a_1+a_2+a_3+a_4+max a_i, that is, 4n+m for m ≤ n and 3n+2m for m ≥ n. By Theorem 1 the first is too small for every ratio m/n > 0, and the second is right only for m ≥ 2n and too small for n ≤ m < 2n.

This page does not use the result for four equal lengths. It proves it again (m = n).

## 2. The lower bounds

A set of points *covers* a graph if it meets all edges. A set that covers a graph with a cycle C_{2l} has at least l points. So a colour contains no C_{2l} if each of its components has fewer than 2l points, or is covered by at most l-1 points. The three colourings below have this property, with l = n for the colours 1, 2, 3 and l = m for colour 4.

**First colouring: 4(n-1)+2(m-1) points, for m ≤ n.** Take disjoint sets A_1, B_1, A_2, B_2 of n-1 points and A_4, B_4 of m-1 points. All edges inside A_i∪B_i, i = 1, 2, 4, get colour 3. For i < i' (both in {1, 2, 4}) the edges A_iA_{i'} and B_iB_{i'} get colour i, and the edges A_iB_{i'} and B_iA_{i'} get colour i'.

*Proof.* The components of colour 3 have at most 2(n-1) points. Let i ∈ {1, 2, 4}. An edge of colour i has exactly one end in A_i∪B_i. From A_i these edges go to the sets A_{i'} with i' > i and B_{i'} with i' < i, and from B_i to the sets B_{i'} with i' > i and A_{i'} with i' < i. These two families of sets are disjoint. So every component of colour i is covered by A_i or by B_i. These sets have n-1 points for i = 1, 2 and m-1 points for i = 4. ∎

**Second colouring: 5(n-1)+(m-1) points, for m ≥ n.** Take disjoint sets X_1, X_2, X_4, X_5, X_6 of n-1 points and X_3 of m-1 points. The edges get the colours of this table. Here "X_1 → X_4∪X_6" means all edges between X_1 and X_4∪X_6.

| colour | edges between the sets | edges inside |
|---|---|---|
| 1 | X_1 → X_4∪X_6; X_5 → X_2∪X_3 | X_1, X_5 |
| 2 | X_2 → X_1∪X_6; X_4 → X_3∪X_5 | X_2, X_4 |
| 3 | X_6 → X_3; X_5 → X_1; X_2 → X_4 | X_6 |
| 4 | X_3 → X_1∪X_2; X_6 → X_4∪X_5 | X_3 |

*Proof.* Each of the 15 pairs of different sets occurs exactly once, and so does each of the six sets in the last column, always in a row in which it stands before an arrow. In each row the parts belong to disjoint sets of points: in row 1 these are X_1∪X_4∪X_6 and X_5∪X_2∪X_3, in row 2 X_2∪X_1∪X_6 and X_4∪X_3∪X_5, in row 3 X_6∪X_3, X_5∪X_1 and X_2∪X_4, in row 4 X_3∪X_1∪X_2 and X_6∪X_4∪X_5. So every component of a colour is covered by the set before the arrow. In the rows 1, 2, 3 this set has n-1 points. In row 4 it has m-1 points or n-1 ≤ m-1 points. ∎

**Third colouring: 3(n-1)+(2m-1) points.** Take a set D of 2m-1 points and disjoint sets Y_1, Y_2, Y_3 of n-1 points. The edges inside D get colour 4. All edges inside Y_i and all edges between Y_i and D∪Y_1∪…∪Y_{i-1} get colour i.

*Proof.* Colour 4 has a component with 2m-1 points only. All edges of colour i ≤ 3 meet Y_i. ∎

The colourings have 4n+2m-6, 5n+m-6 and 3n+2m-4 points. This proves the lower bounds of Theorem 1. ∎

## 3. Types

**Definitions.** We repeat them from [proof-cycles-four-colours.md](proof-cycles-four-colours.md), Section 2, now with a capacity for each colour. Let s ≥ 1 be the number of colours. A *type* x gives every colour c a *label* and a *value* x_c in {0, 1/2, 1}. An *entry* of x is one of these s pairs. An entry with the value 1 is a *hub*, with 1/2 a *half*, with 0 a *zero*. Two types x and y are *compatible through c* if they have the same label in c and x_c+y_c ≥ 1. They are *compatible* if this holds for some c. A finite set P of types is *legal* if any two different types of P are compatible, and every type of P is compatible with itself, that is, it has a value ≥ 1/2. Labels of different colours have nothing to do with each other.

Let w give every type of a legal set P a weight w_x ≥ 0. The *load* of a label of colour c is the sum of w_x·x_c over the types with this label. Let κ_1, ..., κ_s ≥ 0 be real numbers, the *capacities*. F(κ_1, ..., κ_s) is the supremum of the *value* T = Σ w_x over all legal sets P with s colours and all weights such that every load of a label of colour c is at most κ_c.

F does not decrease if a capacity grows. If all capacities are multiplied by a number z > 0, then F is multiplied by z. The order of the capacities plays no role.

**Theorem 2.** (Three colours) F(1, 1, λ) = 3+λ for 0 ≤ λ ≤ 1, and F(1, 1, λ) = 2+2λ for λ ≥ 1.

(Four colours) F(1, 1, 1, λ) = 4+2λ for 0 ≤ λ ≤ 1, F(1, 1, 1, λ) = 5+λ for 1 ≤ λ ≤ 2, and F(1, 1, 1, λ) = 3+2λ for λ ≥ 2.

*Lower bounds of Theorem 2.* The colourings of Section 2 give types: the label of a point in a colour is its component, and its value is 1 in the covering set, 0 outside it, and 1/2 in a component that is small. We write these types down.

- F(κ_1, ..., κ_s) ≥ κ_1+...+κ_s+max κ_c. Let κ_s be the largest capacity. Take types Y_0, Y_1, ..., Y_{s-1}. In colour s all of them have different labels, and Y_0 has the value 1/2, the others 0. In a colour c < s the types Y_0, ..., Y_c have one common label, with the value 1 for Y_c and 0 for the others, and all other types have labels of their own with the value 0. The weights are 2κ_s for Y_0 and κ_c for Y_c. Y_c is compatible with itself and with all earlier types through c, and Y_0 with itself through s. So F(1, 1, λ) ≥ 2+λ+max(1, λ) and F(1, 1, 1, λ) ≥ 3+2λ for λ ≥ 1.
- F(1, 1, 1, λ) ≥ 4+2λ for λ ≤ 1. Take six types A_i, B_i, i = 1, 2, 4, with weights 1, 1 and λ for i = 1, 2, 4. In colour 3 the label is i and the value 1/2. In colour i ∈ {1, 2, 4} there are two labels α and β. A_i has label α and value 1, B_i has label β and value 1. The A_{i'} with i' > i and the B_{i'} with i' < i have label α, the B_{i'} with i' > i and the A_{i'} with i' < i label β, all with value 0. The loads are at most 1 in the colours 1, 2, 3, and λ in colour 4.
- F(1, 1, 1, λ) ≥ 5+λ for λ ≥ 1. Take the following six types. The weight of the third one is λ, the others have weight 1. A letter is a label, the digit after it is the value.

| type | colour 1 | colour 2 | colour 3 | colour 4 | weight |
|---|---|---|---|---|---|
| X_1 | b1 | b0 | b0 | a0 | 1 |
| X_2 | a0 | b1 | c1 | a0 | 1 |
| X_3 | a0 | a0 | a0 | a1 | λ |
| X_4 | b0 | a1 | c0 | b0 | 1 |
| X_5 | a1 | a0 | b1 | b0 | 1 |
| X_6 | b0 | b0 | a1 | b1 | 1 |

Two different types are compatible through the colour given in the table of Section 2, and each type has a 1. The loads are 1 in the colours 1, 2, 3 and λ and 1 in colour 4. ∎

The upper bounds of Theorem 2 are proved in Sections 4 and 5.

**From systems to types.** A fractional cover of a graph gives every point a number ≥ 0 such that the two numbers at every edge add up to at least 1. Let ν∗ be the least possible sum. It is well known that a cover with sum ν∗ can be chosen with values in {0, 1/2, 1}.

**Lemma 1.** Let Q be a finite set in which every pair of different points has exactly one of s colours, such that ν∗(K) ≤ ν_c for every component K of the graph of the pairs of colour c, for all c. Then |Q| ≤ F(ν_1, ..., ν_s)+1.

*Proof.* Give every component of every colour a cover with values in {0, 1/2, 1} and the sum ν∗. The type of a point has in colour c the component of the point as label and its number in the cover as value. If two different points have a pair of colour c, they lie in one component of colour c, and their two numbers add up to at least 1. So their types are compatible. This is also true if the two points have the same type. Two points with only zeros would not be compatible, so there is at most one such point. Remove it. Give every type the number of its points as weight. The loads in colour c are at most ν_c, and the set of types is legal. The value is the number of points that are left. ∎

**Lemma 2 (reduction).** Let s = 3 or s = 4, 0 < ε ≤ 1 and 0 < η ≤ 1. There are δ > 0 and M_0 with the following property. Let M ≥ M_0, let l_1, ..., l_s be integers with ηM ≤ l_c ≤ M and max l_c = M, and suppose that F_0 := F(l_1/M, ..., l_s/M) ≤ 6. Let N = ⌈(F_0+ε)M⌉, and let all edges of K_N but at most δN² have one of s colours. Then for some c there is a C_{2l_c} with all edges of colour c.

*Proof.* This is the proof of Lemma 1 of [proof-cycles-several-even.md](proof-cycles-several-even.md), without odd colours, with different lengths and with some edges without a colour. It uses the regularity lemma and connected matchings, a method of Łuczak. We go through its steps and use its tools: Lemmas 1 and 4 of the page [proof-cycles-one-even.md](proof-cycles-one-even.md), the regularity lemma, and the statement (Q1), which is proved in Section 3.1 of the page [proof-cycles-one-even-long.md](proof-cycles-one-even-long.md) and quoted in the proof of Lemma 1. We say what changes.

*Constants.* We have M ≤ N ≤ 8M for M ≥ 1, as F_0 ≥ 2 (take one type with one half). Put Φ = 8. Choose θ > 0 (it is called λ there), then an integer p ≥ 10s/θ² (the size of the sample, called m there), then ζ > 0 with ζ ≤ 1/(400s²) and ζ ≤ 1/(20p²). Put κ = 4Φ√ζ. We choose θ, 1/p and ζ so small, depending on ε and η only, that the last line of this proof is a contradiction. Then let Δ = 1/(2s), ρ = min{1/250, ζ/(7s)} and δ = ζ/25. This fixes a function g that grows like a logarithm. At last M_0 is chosen large, so that the regularity lemma applies with at least p clusters and q is as large as (Q1) needs.

*Step 1.* Suppose that there is no such cycle. In colour c the lemmas of the page proof-cycles-one-even.md are used with l_c in place of n. For this, 2l_c has to be larger than a constant that depends on ρ, and g(N) ≤ l_c. Both are true for large M, since l_c ≥ ηM. At most 2.5ρN² edges are deleted in each colour. In colour c at most g(N) points are removed from every part with more than 2l_c points, and there are fewer than N/(2l_c) ≤ 4/η such parts. So the set Ω of all removed points has at most (4s/η)·g(8M) ≤ √ζ·N points, if M is large. Outside Ω the kept edges of colour c contain no path with 2l_c edges.

*Step 2.* The regularity lemma gives clusters A_1, ..., A_k of the same size q outside Ω, with (1-2√ζ)N ≤ kq ≤ N and kq ≥ 0.9N. The edges that are not kept, including those without a colour, are at most (2.5sρ+δ)N². So at most 2(2.5sρ+δ)N²/q² ≤ (5/7+2/25)·ζk²/0.81 ≤ ζk² pairs of clusters have more than q²/2 such edges. Together with the pairs that are not regular, at most 2ζk² pairs are not good. A good pair gets a colour in which it has density at least Δ. Let K be a component of the graph of the good pairs of colour c. By (Q1) there is a path of kept edges of colour c with at least 2q·ν∗(K)-10χkq edges, where χ = 2ζ/(Δ-ζ) ≤ 8sζ. So 2q·ν∗(K) ≤ 2l_c+10χΦM ≤ 2l_c+κM, because 80sζ ≤ 4√ζ. So ν∗(K) ≤ (l_c+κM)/q.

*Step 3.* Take a random set of p clusters. The computation of the page is made for each colour separately. With positive probability all pairs in the set are good, and every component of colour c inside the set has ν∗ ≤ ν_c := p(l_c+κM)/(kq)+θp. (The number of pairs that are not good has an expected value of at most 2ζp² ≤ 1/10. By Chebyshev's inequality the second property fails with probability at most s/(θ²p) ≤ 1/10.) Lemma 1 gives p ≤ F(ν_1, ..., ν_s)+1.

*End.* As l_c ≥ ηM, we have ν_c ≤ (l_c/M)·p·[(1+κ/η)M/(kq)+θ/η]. F is monotone and homogeneous, so p-1 ≤ F_0·p·[(1+κ/η)M/(kq)+θ/η]. With kq ≥ (1-2√ζ)(F_0+ε)M and F_0 ≤ 6 we get

1-1/p ≤ (6/(6+ε))·(1+κ/η)/(1-2√ζ)+6θ/η.

This is false if θ, 1/p and ζ (and so κ) are small enough. ∎

**Theorem 2 implies Theorem 1.** We also need the theorem of Bondy and Simonovits (Cycles of even length in graphs, J. Combin. Theory Ser. B 16, 1974) in the following form: a graph with N points and without a C_{2l} has at most 100·l·N^{1+1/l} edges, for l ≥ 2. We use this consequence:

(1) For every δ > 0 there is a number N_1 such that a graph with N ≥ N_1 points and without a C_{2l}, where 2 ≤ l ≤ δN/300, has at most δN² edges.

Indeed, if l ≤ ln N, then it has at most 100·ln N·N^{3/2} edges. If l > ln N, then N^{1/l} < e, and it has at most 100e·l·N ≤ δN² edges.

*Proof of (a).* We may assume ε ≤ 1. Let δ' be the number δ of Lemma 2 for s = 3, l_1 = l_2 = l_3 = n, η = 1 and ε/2. Put η_0 = δ'/300. Let n be large.

- *m < η_0 n.* Let N = ⌈(4+ε/2)n⌉, and suppose that a colouring of K_N has no forbidden cycle. By (1) colour 4 has at most δ'N² edges. We regard them as edges without a colour. By Theorem 2, F(1, 1, 1) = 4. So Lemma 2 gives a C_{2n} in one of the colours 1, 2, 3, a contradiction.
- *η_0 n ≤ m ≤ n.* Lemma 2 with s = 4, M = n, η = η_0, ε/2 and F(1, 1, 1, m/n) = 4+2m/n ≤ 6 gives N(n, m) ≤ ⌈4n+2m+εn/2⌉.

*Proof of (b).* We may assume ε ≤ 1. Choose δ with 0 < δ ≤ (ε/16)², and put η_0 = δ/900. Let m be large.

- *n < η_0 m.* Let N = ⌈(2+ε/2)m⌉ ≤ 4m, and suppose that a colouring of K_N has no forbidden cycle. By (1), used with δ/3, the colours 1, 2, 3 have together at most δN² edges. So at most 2√δ·N ≤ εm/2 points have more than √δ·N edges of these colours. Hence there is a set of 2m other points. Inside this set every point has at least 2m-1-√δ·N ≥ 2m-1-m/4 ≥ m edges of colour 4. By Dirac's theorem colour 4 has a cycle through all 2m points, a contradiction. As 2m ≤ 3n+2m, this proves (b) here.
- *η_0 m ≤ n ≤ m.* Use Lemma 2 with s = 4, M = m, η = η_0 and ε/2. For λ = m/n ≥ 1 Theorem 2 gives F(1, 1, 1, λ) = max(5+λ, 3+2λ), and so F(n/m, n/m, n/m, 1) = (n/m)·F(1, 1, 1, m/n) = max(5n+m, 3n+2m)/m ≤ 6. So N(n, m) ≤ ⌈max(5n+m, 3n+2m)+εm/2⌉. ∎

## 4. A minimal counterexample

**The five parts.** The upper bounds of Theorem 2 are five statements. In each of them the first s-1 colours have the same capacity. We write i, j for different colours among them and L for the last colour. We scale such that all capacities and the claim B(t) are linear functions of one parameter t.

| part | statement | capacities | parameter | claim B(t) | q(t) |
|---|---|---|---|---|---|
| I3 | F(1,1,λ) ≤ 3+λ, 0 ≤ λ ≤ 1 | 1, 1, t | t = λ, 0 ≤ t ≤ 1 | 3+t | 1+t |
| I4 | F(1,1,1,λ) ≤ 4+2λ, 0 ≤ λ ≤ 1 | 1, 1, 1, t | t = λ, 0 ≤ t ≤ 1 | 4+2t | 2 |
| II3 | F(1,1,λ) ≤ 2+2λ, λ ≥ 1 | t, t, 1 | t = 1/λ, 0 ≤ t ≤ 1 | 2+2t | 2t |
| II4 | F(1,1,1,λ) ≤ 5+λ, 1 ≤ λ ≤ 2 | 1, 1, 1, 1+t | t = λ-1, 0 ≤ t ≤ 1 | 6+t | 2+t |
| III4 | F(1,1,1,λ) ≤ 3+2λ, λ ≥ 2 | t, t, t, 1 | t = 1/λ, 0 ≤ t ≤ 1/2 | 2+3t | 3t |

Here S = κ_1+...+κ_s, and q = 2S-B.

**The setting.** In this section s ≥ 2, the capacities κ_c ≥ 0 are arbitrary, B is a number with B < F(κ_1, ..., κ_s), and q = 2S-B. Among all legal sets P with weights w, with loads as required and with a value greater than B, choose one such that

(number of types, number of hubs, number of halves, number of labels in use)

is smallest in the lexicographic order. Here every entry of every type counts. Then all weights are positive. We call such a pair (P, w) *minimal*. Let T > B be its value. For a label K of colour c let H, Q and I be the total weights of its hubs, halves and zeros (we write H_K, ... if it is necessary), κ = κ_c, and σ = 2κ-2H-Q. So

(2) σ ≥ 0, H ≤ κ and H+Q ≤ 2κ-H.

**Lemma 3.** If K has a hub, then H+Q+I > 2κ, and so I > H.

*Proof.* Change all values at K to 1/2. All types with the label K are now compatible through K. So the set stays legal (types that become equal are joined), and it has fewer types or fewer hubs. By minimality the load is now greater than κ, that is, (H+Q+I)/2 > κ. Subtract 2H+Q ≤ 2κ. ∎

For types x and y let t(x, y) be the number of colours through which they are compatible. Put E(x) = Σ_y w_y·(t(x, y)-1), where y = x is included. Then E(x) ≥ (t(x, x)-1)·w_x ≥ 0. Let a_c(x) be the total weight of the types that are compatible with x through c. If K is the label of x in c, then a_c(x) is H+Q+I, H+Q or H, if x_c is 1, 1/2 or 0. And

(3) Σ_c a_c(x) = T+E(x).

**Lemma 4.** Let x be a type without a hub, and let Z be the set of the colours in which x is a zero. Then the sum of κ_c over Z is less than q.

*Proof.* By (2), a_c(x) ≤ 2κ_c at a half and a_c(x) ≤ κ_c at a zero. So (3) gives B < T ≤ 2S-Σ_{c∈Z} κ_c. ∎

*In the five parts:* the set Z is empty or one of the following. (For some t one of them is not possible either. This does no harm.)

| part | possible sets Z | possible sets of hubs in Lemma 8 |
|---|---|---|
| I3, II3 | {i}, {L} | {i}, {L} |
| I4 | {i}, {L}, {i, L} | {i}, {L}, {i, L} |
| II4, III4 | {i}, {L}, {i, j} | {i}, {L}, {i, j} |

Indeed, compare the sum of the capacities with q. In I3, κ_i+κ_j = 2 ≥ 1+t and κ_i+κ_L = 1+t. In I4, κ_i+κ_j = 2. In II3, κ_i+κ_j = 2t and κ_i+κ_L = 1+t ≥ 2t. In II4, κ_i+κ_L = 2+t, and the sum of the first three capacities is 3 ≥ 2+t. In III4, κ_i+κ_L = 1+t ≥ 3t as t ≤ 1/2, and the sum of the first three is 3t. None of these numbers is less than q, and every set that is not in the table contains one of these sets.

So in all five parts a type without a hub has at least two halves.

**Lemma 5 (witnesses).** Let x be in P and x_c > 0. If x_c = 1/2, suppose that x has another positive value. Then P contains a type y with the same label in c, with y_c = 1-x_c, such that x and y are compatible through no colour other than c.

*Proof.* Lower x_c by 1/2. No load grows, and x still has a value ≥ 1/2. If x becomes equal to another type of P, join the two; the set is legal and has fewer types, which contradicts the choice of P. Otherwise the number of hubs falls, or it stays and the number of halves falls. By minimality the new set is not legal. So some y in P with y ≠ x was compatible with x, and it is not any more. It was compatible with x through c only, and x_c+y_c = 1. ∎

**Lemma 6.** Two labels of the same colour c have loads with a sum greater than κ_c.

*Proof.* Otherwise make them one label. Pairs stay compatible, all loads stay as required, and there are fewer labels (or fewer types, if two types become equal). ∎

**Lemma 7.** Let C be a set of colours, not empty and not the set of all colours. Then the types of P that are zeros in all colours of C have a total weight of at most F(κ_c: c ∉ C).

*Proof.* Two of these types are compatible through a colour outside C, and each of them has a value ≥ 1/2 outside C. So they form a legal set if we restrict them to the colours outside C. (Types that become equal are joined and their weights are added.) ∎

**Lemma 8.** Suppose that every type of P without a hub has only halves, and that P has a hub. Then P contains a type x with a hub such that

(4) Σ_{hubs of x} (2κ+I-2H) ≤ Σ_{zeros of x} (2κ-H),

where κ, H and I belong to the label of x in the colour in question. This x has at least one zero, and the sum of κ_c over the colours in which x is a hub is less than q.

*Proof.* For a type x and a colour c let r_c(x) be 2H-I-2κ if x is a hub in c, 0 if it is a half, and 2κ-H if it is a zero. Let g(x) = Σ_c r_c(x). Then (4) says g(x) ≥ 0.

For a label K the sum of w_x·r_c(x) over the types x with this label is H(2H-I-2κ)+I(2κ-H) = 2(κ-H)(I-H). By Lemma 3 this is ≥ 0. (If H = 0, it is 2κI.) So Σ_x w_x·g(x) ≥ 0. Types with only halves have g = 0. So there is a type x with a hub and g(x) ≥ 0. At a hub r_c(x) = -2(κ-H)-I < 0, since I > H ≥ 0 by Lemma 3. So x has a zero.

At a hub we have 2κ-a_c(x) = 2κ-H-Q-I, and this is r_c(x)+κ+(κ-H+σ). At a half we have 2κ-a_c(x) = H+σ. At a zero we have 2κ-a_c(x) = r_c(x). Now add over all colours and use (3) and (2):

2S-T-E(x) = g(x)+Σ_{halves} (H+σ)+Σ_{hubs} (κ+(κ-H+σ)) ≥ Σ_{hubs} κ.

As E(x) ≥ 0 and T > B, the right side is less than q. ∎

**One and two colours.** F(κ) = 2κ, and F(κ_1, κ_2) = κ_1+κ_2+max(κ_1, κ_2).

*Proof.* The lower bounds are in Section 3. For s = 1 all types have the same label and values ≥ 1/2, so T is at most twice the load. For s = 2 let κ_1 ≤ κ_2, and suppose that the claim B = κ_1+2κ_2 is false. Take a minimal pair. We have q = κ_1, and no set of colours except the empty one has a sum of capacities less than q. By Lemma 4 every type without a hub has only halves. By Lemma 8 there is no hub. So all types have only halves, and any two of them have a common label. The types are the edges of a bipartite graph (the labels of the two colours are the points), and any two edges meet. So all edges have a common point, because three edges that meet in pairs without a common point form a triangle. So T/2 is the load of one label, and T ≤ 2κ_2. This is a contradiction. ∎

So in Lemma 7 the bound is

(5) F(κ_c: c ∉ C) = Σ_{c∉C} κ_c+max_{c∉C} κ_c

if at most two colours are left. For three colours (5) is I3 and II3. (They also contain the case of three equal capacities.) So (5) may be used for one and two colours in I3 and II3, and for one, two and three colours in I4, II4 and III4, after I3 and II3 are proved. In each part the right side of (5) is linear in t.

## 5. The search

We show that no minimal pair exists in any of the five parts, for any t.

**The roots.** We write a type by its values, h for 1/2, with the colour L at the end. The colours other than L have the same capacity, so we may permute them. By Lemmas 4 and 8 a minimal set contains one of the types of the following list, its *root*, or all its types have only halves. In the last case the root is hhh or hhhh.

| part | roots without a hub, in this order | roots with a hub | all halves |
|---|---|---|---|
| I3, II3 | hh0, h0h | 100, 1h0, 10h, 001, h01 | hhh |
| I4 | hh00, hhh0, hh0h | 1000, 1h00, 1hh0, 100h, 1h0h, 0001, h001, hh01, 1001, 1h01 | hhhh |
| II4, III4 | h00h, hhh0, hh0h | 1000, 1h00, 1hh0, 100h, 1h0h, 0001, h001, hh01, 1100, 110h, 11h0 | hhhh |

For the second root without a hub we assume that P contains no type of the first kind, and for the third one no type of the first two kinds. For a root with a hub we assume that P contains no type without a hub and with a zero, and that the root satisfies (4). For hhh and hhhh all types of P have only halves. These cases contain everything: if every type without a hub has only halves, then P has no hub, or Lemma 8 gives a root with a hub. The list of the hub roots contains all types with hubs in one of the sets of the table in Section 4 and with at least one zero. In all there are 8+14+8+15+15 = 60 roots.

**Nodes.** At a node of the tree there is a list F of types that are assumed to be in P, the root first. The labels of the types in F have names. A *pattern* gives every colour a value and a label, which is either a name or the sign ∗ for "some label without a name". Every type of P has exactly one pattern. The node has a list A of patterns that are still possible for the types of P. It starts with all patterns that are compatible with the root through a named label, have a positive value, and are allowed by Lemma 4 (the table in Section 4) and by the assumptions for this root.

**Branching.** Take a pattern y. In the first branch P contains a type of the pattern y. This type joins F, its labels without a name get names, and the patterns in A are refined: in every colour with a new name, a pattern with the label ∗ is replaced by two patterns, one with the new name and one with ∗, where ∗ now means a label that still has no name. Of the refined patterns only those are kept that are compatible with the new type through a named label. When this branch is closed, y may be deleted from A. Also every image of y under a permutation of the colours other than L together with a renaming of labels that fixes every type of F may be deleted.

*Why this is right.* Let D be the set of the patterns deleted so far by this rule at the node and at the nodes above it. We claim at each node: no minimal P contains F and avoids D. Suppose that a minimal P contains F, avoids D, and contains a type of the pattern σ(y), where σ fixes all types of F. Then the image of P under the inverse of σ is again minimal, because the permuted colours have the same capacity. It contains F and a type of the pattern y, the assumptions for the root still hold, and (4) still holds for the root, because σ fixes the root. It also avoids D. Indeed, the sets deleted earlier at the same node are unions of orbits of the same group. Those deleted higher up are unions of orbits of a larger group, because there F was smaller. So this image was excluded in the first branch.

**The witness rule.** By Lemma 5 every entry with a positive value (except a half of a type whose other values are all 0) needs a witness in P. A pattern z can be a witness for the entry (label, v) of a pattern y in the colour c, if z has the same label (a name or ∗) and the value 1-v in c, and if there is no other colour in which y and z have the same named label and values with a sum of at least 1. If no pattern in A can be a witness for some entry of a pattern, this pattern is deleted. This is repeated as long as possible. If a type of F is deleted in this way, the node is closed. The node is also closed if some entry of a type of F has no witness in F and no possible witness in A.

**Certificates.** The other ends are closed by linear programming duality. The unknowns are the total weights w_j ≥ 0 of the patterns j in A. The following inequalities hold. The numbers H, Q and I are sums of unknowns, and κ_c is the capacity of the colour c in question.

- L: the load of a named label is at most κ_c.
- T: H+Q+I ≥ 2κ_c for a named label with a hub in F (Lemma 3).
- Q: H-I ≤ 0 for a named label. U: the same for the sum over all labels of one colour without a name (Lemma 3).
- R: the loads of two named labels of one colour add up to at least κ_c (Lemma 6).
- M: for a set C of colours, not empty and not all, the patterns that have the value 0 in all colours of C have total weight at most Σ_{c∉C} κ_c+max_{c∉C} κ_c (Lemma 7 and (5)).
- O: the inequality (4) for the root, only for roots with a hub.

**One linear program for all λ.** The coefficients of the unknowns in these inequalities are fixed numbers. They do not depend on t. The right sides are linear functions of t. A certificate gives some of the inequalities integer multipliers > 0, which do not depend on t either. Write all inequalities with the sign ≤, multiply and add. The result is an inequality Σ_j b_j·w_j ≤ r(t) with fixed numbers b_j and a linear function r. Let t run from 0 to t_1. The node is closed in each of the following cases.

- All b_j are at least some m > 0, and r(t) ≤ m·B(t) for t = 0 and for t = t_1. Both sides are linear in t, so this holds for all t in between. Then m·T ≤ Σ_j b_j·w_j ≤ r(t) ≤ m·B(t). This contradicts T > B(t).
- All b_j are ≥ 0, and r(t) < 0 for t = 0 and for t = t_1. Then r(t) < 0 for all t in between. This is a contradiction.
- A is empty.

Before the certificate is used, patterns may be deleted by the witness rule.

So one tree with fixed multipliers treats all λ of a part, and no λ has to be chosen.

**Result of the check.** All branches close.

| part | roots | pieces | nodes |
|---|---|---|---|
| I3 | 8 | 8 | 79 |
| I4 | 14 | 454 | 4353810 |
| II3 | 8 | 8 | 72 |
| II4 | 15 | 444 | 7569910 |
| III4 | 15 | 444 | 4189329 |

A *piece* is a part of a tree that was written to a file of its own. If a root is divided into pieces, its root node is counted once in every piece.

For the large parts the numbers for the roots are as follows. The number of pieces is the number of branches at the root (for hhhh there is one piece).

| root | I4: pieces | nodes | II4: pieces | nodes | III4: pieces | nodes |
|---|---|---|---|---|---|---|
| h00h | – | – | 40 | 66195 | 40 | 50339 |
| hh00 | 58 | 16027 | – | – | – | – |
| hhh0 | 28 | 74528 | 26 | 30615 | 26 | 5890 |
| hh0h | 48 | 129299 | 34 | 235141 | 34 | 124061 |
| 1000 | 35 | 47387 | 35 | 47369 | 35 | 18294 |
| 1h00 | 42 | 293243 | 52 | 354069 | 52 | 156583 |
| 1hh0 | 35 | 286337 | 38 | 1357669 | 38 | 893241 |
| 100h | 30 | 236577 | 24 | 213953 | 24 | 91383 |
| 1h0h | 38 | 1204545 | 38 | 1489777 | 38 | 423487 |
| 0001 | 15 | 10557 | 15 | 23170 | 15 | 16339 |
| h001 | 30 | 187880 | 24 | 149248 | 24 | 70244 |
| hh01 | 38 | 895824 | 34 | 572505 | 34 | 68149 |
| 1001 | 25 | 472260 | – | – | – | – |
| 1h01 | 31 | 499340 | – | – | – | – |
| 1100 | – | – | 43 | 459536 | 43 | 277721 |
| 110h | – | – | 20 | 377360 | 20 | 85076 |
| 11h0 | – | – | 20 | 2193296 | 20 | 1908517 |
| hhhh | 1 | 6 | 1 | 7 | 1 | 5 |

So there is no minimal pair in any part. This proves the upper bounds of Theorem 2, and so Theorem 2 and Theorem 1. ∎

## 6. Checking

The certificates for the small parts I3 and II3 are in [data/four-lengths/](data/four-lengths/). Those for I4, II4 and III4 are too large for this place (about 750 MB compressed). The script [make-four-lengths.sh](make-four-lengths.sh) makes them with the program [code/cycles_four_lengths_search.cpp](code/cycles_four_lengths_search.cpp). This takes about one hour on four cores. The proof does not depend on this program: the certificates are what counts, and a separate program checks all of them.

    sh make-four-lengths.sh certificates
    g++ -O3 -std=c++17 -o check code/cycles_four_lengths_check.cpp
    ./check data/four-lengths/*.gz certificates/*.gz

It prints a table with one line for each root and at the end `ALL CHECKS PASSED`, or a list of what is wrong or missing. The exit code is 0 if everything is proved, 1 if a piece is rejected or something is missing, and 2 if the program was called in a wrong way. With `--parts I3,I4` it checks only the parts that are named, and with `--list` it prints a line for each piece. It needs `gzip` and one core, and it takes about half an hour in all. The search solves linear programs in floating point. So with another processor or compiler the trees can be different, and then the numbers of nodes differ from the tables above. This does no harm if the checking program accepts them.

The program rebuilds the lists of patterns, the refinements, the symmetries, the witness rule and the inequalities from the rules above. It reads from the files only the name of the case, the patterns that are branched on, the hints W and the multipliers. It works with integers only: all values are doubled, and the right sides are multiplied by the denominator of t_1. For every piece it checks each step. Then it checks the combination:

- all 60 roots are there, each with exactly the assumptions of Section 5;
- for every root there is a piece that closes the root node after the last branch;
- the list of branches at the root in every other piece is a beginning of the list in this piece, so that the deletions before a given branch are the same everywhere;
- every branch at a root is worked out in some accepted piece.

**Format of the files.** A file is plain text, or text compressed with gzip. It has one or more pieces, one after the other. A pattern is written as s pairs of a label and a value: a letter is a named label (a is the first name in its colour, b the second one, and so on), `*` is a label without a name, and 0, h, 1 are the values. Each line has one of the following forms.

- `H a b root kind excluded...` begins a piece. The numbers a and b name the part: 3 30000 is I3, 4 40000 is I4, 4 20000 is II3, 9 60000 is II4 and 8 20000 is III4. These numbers are only names. The kind is 0 for a root without a hub and with a zero, 1 for the root with only halves and 2 for a root with a hub. Then come the types that are assumed not to be in P. (For kind 1 this list plays no role.) In II4 and III4 this list begins with hh00, which is impossible by Lemma 4.
- `B y` opens the branch in which P contains a type of the pattern y. The lines up to the end of this branch follow. After it y and its images are deleted.
- `S y` stands for a branch at the root that is in another piece. Here also y and its images are deleted.
- `W i c` is a hint: the branches that follow at this node are the possible witnesses for the entry of the type number i of F in the colour c (both counted from 0).
- `P` closes a node by a certificate. Entries like `L0,1:3` mean: inequality L, colour 0, label 1, multiplier 3. The other forms are `Tc,l`, `Qc,l`, `Uc`, `Rc,l,l'`, `O`, and `Mz`, where z is the sum of 2^c over the colours c in C. Colours and labels are counted from 0. An entry `V` stands for t ≤ t_1. It is not needed and is ignored.
- `X` closes a node by the witness rule.
- `END` ends a piece that does not close its root.

**What could be wrong.**

- The program checks Section 5 only. The hand part is Sections 2, 3 and 4, the reasons given in Section 5, and the proofs on other pages that are used in Lemma 2: Lemma 1 of proof-cycles-several-even.md and the statements that its proof uses.
- Lemma 2 changes the proof of another page at several places. A mistake there would touch Theorem 1, but not Theorem 2.
- The large parts I4, II4 and III4 are checked completely by one program only. An error in it, or in the compiler, could let a wrong step pass.
- We quote the theorem of Bondy and Simonovits, Dirac's theorem and the regularity lemma, and we do not prove them.
- The list of known results may be incomplete.

This text is not peer reviewed, no human expert has read it, and it is not formalised in Lean.

Worked out with the help of an AI assistant.
