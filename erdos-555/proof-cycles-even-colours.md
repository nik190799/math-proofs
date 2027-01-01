# Long even cycles in k colours: an upper bound below (2k-1)n

*Stronger results claimed earlier.* C. Qiao, Z. Lu and Q. Ying, [A Finite Model for the Multicolor Ramsey Numbers of Long Even Cycles and Paths](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths), posted on 22 December 2026, before this page, state the factor 2(k-1) for 5 ≤ k ≤ 19, a factor below 2(k-1)+1/4 for every k ≥ 20, and the exact five-colour values for long cycles. This covers every bound for five or more colours on this page. We learned of it on 31 December 2026 and have not checked its proof. The proof here is independent of theirs.

*The bound on this page has been replaced by better ones. For k ≥ 5 see [proof-cycles-five-or-more-colours-3.md](proof-cycles-five-or-more-colours-3.md), with the factor 2k-1.52 and a better one for large k, and for k = 5 also [proof-cycles-five-colours-2.md](proof-cycles-five-colours-2.md), with the factor 8.1. For k = 4 the asymptotic value 6n+o(n) is on the page [proof-cycles-four-colours.md](proof-cycles-four-colours.md). The proof below is correct as far as we know, and we keep it because it is a different one.*

## 1. Results

R_k(C_{2n}) is the least N such that every colouring of the edges of the complete graph K_N with k colours contains a cycle C_{2n} with 2n edges, all of one colour. Here k is fixed and n is large.

**Theorem 1.** For k ≥ 3 let

A_k = k²(k-1)³(2k-3)/(2(k-2)) and δ_k = (k-1)²/(2(k+1)²(A_k+1)).

Then R_k(C_{2n}) ≤ (2k-1-δ_k)·n + o(n) as n → ∞.

We have δ_4 = 9/27050 > 1/3006 and δ_5 = 2/16809, and δ_k ≥ 1/(4k⁵) for every k ≥ 3. The gain is small, and it tends to 0 as k grows. The pages named at the top have better bounds for every k ≥ 4.

The same bound holds for the path P_{2n} with 2n points, because C_{2n} contains it.

**What was known.**

- *Upper bounds.* T. Łuczak, M. Simonovits and J. Skokan (On the multi-colored Ramsey numbers of cycles, J. Graph Theory 69, 2012) proved R_k(C_{2n}) ≤ 2kn+o(n). G. Sárközy (On the multi-colored Ramsey numbers of paths and even cycles, Electron. J. Combin. 23, 2016) improved the factor 2k a little, E. Davies, M. Jenssen and B. Roberts (Multicolour Ramsey numbers of paths and even cycles, European J. Combin. 63, 2017) to 2k-1/2, and C. Knierim and P. Su (Improved bounds on the multicolor Ramsey numbers of paths and even cycles, Electron. J. Combin. 26(1), 2019, P1.26, arXiv 1801.04128) to 2k-1, for k ≥ 4. (They state the bounds for a cycle with n points, so their factors are half of these.) Knierim and Su remark at the end of their paper that they do not use the overlaps of large components of different colours, and that this might lead to better bounds. The proof below uses such overlaps.
- *Lower bound.* R_k(C_{2n}) ≥ 2(k-1)(n-1)+2 (Sun Yongqi, Yang Yuansheng, Xu Feng and Li Bingxi, 2006). It is conjectured that this bound is asymptotically right, that is, R_k(C_{2n}) = 2(k-1)n+o(n) (stated for paths in arXiv 2611.15376, Section 5). (Added on 1 January 2027: this is false for every sufficiently large number of colours, see [proof-cycles-many-colours.md](proof-cycles-many-colours.md).)
- *Two and three colours.* The values are 3n-1 for n ≥ 3 and 4n for large n. For k = 3 Theorem 1 gives only 5-1/872 as the factor, so it is of interest only for k ≥ 4.
- For k = 4 the page [proof-cycles-four-colours.md](proof-cycles-four-colours.md) gives the asymptotic value, 6n+o(n).
- Apart from this page and the three pages named at the top, we have not found a bound below (2k-1)n for any k ≥ 4. The 2026 revision of S. Radziszowski's survey *Small Ramsey Numbers* lists 2k-1 as the best factor, in Sections 6.3.2 and 6.4.2, and so does the paper arXiv 2611.15376 of November 2026. That paper compares, in its Section 5, the partitions into components of different colours for the related problem of set-colourings.

Theorem 1 follows from a statement about finite coloured graphs.

**Fractional matchings and covers.** A *fractional cover* of a graph gives every point a number ≥ 0 such that the numbers at the two ends of every edge add up to at least 1. Let ν∗ be the least possible sum of these numbers over all points. By linear programming duality it is the largest total weight of a fractional matching. It is well known that a cover with sum ν∗ can be chosen with values in {0, 1/2, 1} only.

**Systems.** Let ν ≥ 1 be real. A *k-system of capacity ν* is a finite set P in which every pair of different points has exactly one of k colours, such that ν∗(K) ≤ ν for every component K of the graph of the pairs of one colour. (Every colour graph has the point set P. So components may be single points.)

**Theorem 2.** Let k ≥ 3 and ν ≥ 1. Every k-system of capacity ν has fewer than (2k-1-δ_k)ν+1 points.

*Theorem 2 implies Theorem 1.* This is Lemma 1 of the page [proof-cycles-several-even.md](proof-cycles-several-even.md) without odd colours (r = 0) and with B = 2k-1-δ_k. It says: if for every ε' > 0 all k-systems of sufficiently large capacity ν have at most (B+ε')ν points, then R_k(C_{2n}) ≤ (B+ε)n for every ε > 0 and all large n. Its proof uses the regularity lemma and connected matchings, a method of Łuczak. ∎

For k = 2 there are systems with about 3ν points. So Theorem 2 has no analogue with a gain for k = 2. Section 6 shows where the proof uses k ≥ 3.

The rest of this page proves Theorem 2. It uses only the fact on covers just quoted.

## 2. Covers and losses

Fix k ≥ 3 and a k-system P of capacity ν. The *mass* of a set X of points is its number of points divided by 2ν. We write |X| for the mass, except where we say "number". One point has the mass d = 1/(2ν) ≤ 1/2. An integral over a set of points is the sum of the values, divided by 2ν. Let w = |P|. For a point x and a colour g let n_g(x) be the number of neighbours of x in colour g, divided by 2ν. So Σ_g n_g(x) = w-d for every x. Put

η = k - 1/2 - w + d.

Theorem 2 says that η > η_0, where η_0 = δ_k/2 = m_0²/(A_k+1) and m_0 = (k-1)/(2(k+1)). Indeed, the number of points is 2νw = (2k-1)ν-2νη+1.

**Covers.** Let K be a component of a colour. If |K| ≤ 1, give all its points the value 1/2. If |K| > 1, take a cover of K with values in {0, 1/2, 1} and the sum ν∗(K). In both cases the sum of the values is at most ν. The points with the values 1, 1/2 and 0 are the *hubs*, the *half points* and the *zero points* of K. Let H_K, Q_K and I_K be the sets of these points, and core(K) = H_K∪Q_K.

(1) 2|H_K|+|Q_K| ≤ 1. So |H_K| ≤ 1/2 and |core(K)| ≤ 1. If K has a hub, then |K| > 1.

(2) In this colour all neighbours of a zero point are hubs, because the two values of an edge add up to at least 1. So two zero points, or a zero point and a half point, are never joined in this colour. For a zero point x we get n_g(x) ≤ |H_K| ≤ 1/2. All neighbours of a half point lie in core(K).

(3) If K has hubs, then |I_K| ≥ |H_K|. Otherwise the cover with all values 1/2 would have a smaller sum.

**Losses.** A point x is *nonzero* in the colour g if it is a hub or a half point of its component K of colour g. For such a point let

l_g(x) = |K|-n_g(x) if x is a hub, and l_g(x) = 1-n_g(x) if x is a half point.

Let L(x) be the sum of l_g(x) over all colours g in which x is nonzero. Let M_g(x) be the set of the points of core(K) that are not neighbours of x in colour g. It contains x. By (1) and (2),

(4) d ≤ |M_g(x)| ≤ l_g(x).

For a half point we use here that all its neighbours are in core(K) and |core(K)| ≤ 1. For a hub we use core(K) ⊆ K.

Let #H(x) be the number of colours in which x is a hub, and

gain(x) = 1/2+η-#H(x)/2-L(x).

**Lemma 1.** ∫_P gain ≥ 0.

*Proof.* Let K be a component of a colour g, and let h, q and z be the masses of H_K, Q_K and I_K. We bound the integral of n_g over K. The half points contribute ∫_{Q_K} (1-l_g). The zero points contribute at most hz by (2). The hubs contribute h(h+q+z)-∫_{H_K} l_g, and this is at most h(1-h)+hz-∫_{H_K} l_g by (1). So

∫_K n_g ≤ ∫_{Q_K} (1-l_g) + z + ∫_{H_K} (1/2-l_g) - [z+h/2-2hz-h(1-h)].

The bracket is (1-2h)(z-h/2). It is ≥ 0 by (1) and (3). Add this up over all components and all colours. In every colour x contributes at most 1 to the right side, and at most 1/2-l_g(x) if it is a hub and 1-l_g(x) if it is a half point. So w(w-d) ≤ ∫_P (k-#H/2-L). Since k-(w-d) = 1/2+η, this is the claim. ∎

## 3. Points in two common components

**Lemma 2.** Let g ≠ g' be colours, K a component of colour g and K' a component of colour g'. Let S be a set of points that lie in K and in K' and are nonzero in both colours. Then |S| ≤ l_g(x)+l_{g'}(x) ≤ L(x) for every x ∈ S.

*Proof.* Let y ∈ S. Then y ∈ core(K) and y ∈ core(K'). If y ≠ x, the pair xy has only one colour. So y is not a neighbour of x in colour g, or not in colour g'. This holds also for y = x. Hence S ⊆ M_g(x)∪M_{g'}(x), and (4) gives the claim. ∎

**Lemma 3.** Let η > 0. For every colour g there are at most k-1 components K of colour g that contain a point x with x nonzero in g and l_g(x) < 1/(2k).

*Proof.* Such a component has a mass greater than 1-1/(2k)+d. If x is a half point, then |K| ≥ n_g(x)+d > 1-1/(2k)+d. If x is a hub, then |K| > 1 by (1), and d ≤ l_g(x) < 1/(2k). If there were k such components, then w > k-1/2+kd. But w = k-1/2-η+d < k-1/2+d. ∎

## 4. Four kinds of points

We call a point

- *balanced* if it is a half point in all colours,
- *pure* if it is a hub in one colour and a zero point in all others,
- *small* if it is a hub in no colour and a zero point in at least one colour,
- *mixed* if it is a hub in at least one colour and nonzero in at least one other colour.

Every point is of exactly one of these kinds. Let Bal, Pure, Sm and Mix be the sets of these points.

**Lemma 4.** |Bal| ≤ k²/(k+1).

*Proof.* Let Bal ≠ ∅. For every colour, "in the same component" is an equivalence relation on Bal. Any two points of Bal are equivalent in at least one of the k relations. Every class lies in a core and has at most the mass 1. Consider all functions ψ ≥ 0 on Bal such that the sum of ψ over every class of every relation is at most 1. They form a bounded polytope, and the function with the constant value d belongs to it. Let ψ be a vertex of the polytope for which the sum Ψ of all values is largest. So |Bal| ≤ Ψ. Let p be the number of points with ψ > 0. As ψ is a vertex, there are at least p classes with sum 1. (The conditions that hold with equality determine ψ, and those of the form ψ(y) = 0 belong to points outside these p points.)

Let ψ(x) > 0, and add up the sums of the k classes that contain x. Every point is in at least one of these classes, and x is in all of them. So k ≥ Ψ+(k-1)ψ(x). In particular Ψ < k. The classes of one relation are disjoint, so at most k-1 of them have the sum 1. Hence p ≤ k(k-1). Adding the inequality over the p points gives kp ≥ pΨ+(k-1)Ψ, and so Ψ ≤ kp/(p+k-1) ≤ k²(k-1)/((k+1)(k-1)) = k²/(k+1). ∎

**Lemma 5.** |Pure∪Bal| ≤ k²/(k+1).

*Proof.* Take two pure points that are hubs in the same colour a. They are zero points in all other colours. By (2) their pair has the colour a. So all pure points with the hub colour a are hubs of one component K_a. Let h_a = |H_{K_a}| ≤ 1/2. Let j be the number of colours a for which there are pure points. For j = 0 the claim is Lemma 4. Let j ≥ 1, and let h be the largest of the numbers h_a. By (2) a pair of a balanced point and a pure point with the hub colour a has the colour a. So all balanced points are half points of K_a, and |Bal| ≤ 1-2h_a by (1). Hence |Pure∪Bal| ≤ jh+1-2h. This is linear in h, and 0 ≤ h ≤ 1/2, so it is at most max{1, j/2} ≤ max{1, k/2} ≤ k²/(k+1). ∎

## 5. Proof of Theorem 2

Suppose that η ≤ η_0. We have η_0 < 1/(2k), since m_0 < 1/2 and A_k ≥ k².

**Step 1: small points and the sign of η.** Let x be a small point that is a zero point in exactly z ≥ 1 colours. In the other k-z colours it is a half point. In the zero colours the numbers n_g(x) add up to at most z/2 by (2). So

L(x) = (k-z) - Σ_{g nonzero} n_g(x) ≤ (k-z)-(w-d)+z/2 = 1/2+η-z/2.

As L(x) ≥ 0 and η < 1/2, we get z = 1 and

(5) L(x) ≤ η.

By (4) every nonzero colour has a loss of at least d, and so 0 < L(x). So if η ≤ 0, there are no small points. If η ≤ 0, then also gain(x) ≤ η-L(x) < 0 for every point x that is a hub in some colour. For a balanced point L(x) = k-(w-d) = 1/2+η, and so gain(x) = 0. Hence by Lemma 1 all points would be balanced for η ≤ 0, and Lemma 4 would give w ≤ k²/(k+1) < k-1/2 ≤ w-d. This is false. So

(6) 0 < η ≤ η_0 < 1/(2k), and w < k-1/2+d ≤ k.

**Step 2: small points have a small mass.** Let σ = |Sm|. We show

(7) σ ≤ (2k(k-1)/(k-2))·η.

For a pair p = {g, g'} of colours let Sm_p be the set of the small points whose zero colour is not in p. For x ∈ Sm_p we have l_g(x), l_{g'}(x) ≤ η < 1/(2k) by (5). So by Lemma 3 the set Sm_p splits into at most (k-1)² classes, one for each pair of a component of colour g and a component of colour g'. Let S_p(x) be the class of x. Lemma 2 gives |S_p(x)| ≤ l_g(x)+l_{g'}(x). Add this up over all pairs p of nonzero colours of x. Each of the k-1 nonzero colours is in k-2 such pairs. So Σ_p |S_p(x)| ≤ (k-2)L(x) ≤ (k-2)η. Integrate over Sm. The integral of |S_p(x)| over Sm_p is the sum of the squares of the masses of the classes, and this is at least |Sm_p|²/(k-1)². So

(k-2)ησ ≥ Σ_p |Sm_p|²/(k-1)² ≥ (Σ_p |Sm_p|)²/(C(k,2)·(k-1)²),

where C(a,2) = a(a-1)/2. Every small point is in C(k-1,2) of the sets Sm_p, so Σ_p |Sm_p| = C(k-1,2)·σ, and the right side is (k-2)²σ²/(2k(k-1)). This gives (7).

**Step 3: the total loss is small.** Let Y = Sm∪Mix. We have gain(x) = 0 for balanced points, gain(x) ≤ η-L(x) for pure and mixed points, and gain(x) = 1/2+η-L(x) for small points. So Lemma 1, w < k and (7) give

(8) ∫_Y L ≤ ηw+σ/2 ≤ η·(k+k(k-1)/(k-2)) = η·k(2k-3)/(k-2).

**Step 4: the total loss is large.** By Lemma 5, |Y| ≥ w-k²/(k+1). Since k-1/2-k²/(k+1) = (k-1)/(2(k+1)) = m_0, this is m_0-η+d. Let m = m_0-η. As η ≤ η_0 = m_0²/(A_k+1) < m_0, we have m > 0. So |Y| > m > 0.

Every point of Y is nonzero in at least two colours. For mixed points this is the definition. A small point is nonzero in k-1 ≥ 2 colours by Step 1. For every x ∈ Y choose one pair p(x) of two such colours. Let Y' be the set of the points x ∈ Y with L(x) < 1/(2k). By Lemma 3 it splits into at most

N = C(k,2)·(k-1)² = k(k-1)³/2

classes, where the points of a class have the same pair p(x) = {g, g'} and lie in the same component of colour g and in the same component of colour g'. By Lemma 2, L(x) ≥ |S| for every point x of a class S. Put c = m/N. As m < 1/2 and (k-1)³ ≥ 8 > 4, we have 2c < 2/(k(k-1)³) < 1/(2k). So L ≥ 2c on Y\Y'. With |S|² ≥ 2c|S|-c² we get

∫_Y L ≥ Σ_S |S|²+2c·|Y\Y'| ≥ 2c·|Y|-Nc² ≥ 2cm-Nc² = m²/N.

**Step 5: conclusion.** By (8), (m_0-η)² ≤ N·(k(2k-3)/(k-2))·η = A_k·η. So m_0² ≤ (A_k+2m_0)·η < (A_k+1)·η, that is, η > η_0. This is a contradiction. ∎

**The lower bound for δ_k.** The inequality δ_k ≥ 1/(4k⁵) says that (k+1)²(A_k+1) ≤ 2k⁵(k-1)². Divide by k²(k-1)². It becomes

(k+1)²(k-1)(2k-3)/(2(k-2)) + (k+1)²/(k²(k-1)²) ≤ 2k³.

For k = 3 the left side is less than 48.5, and the right side is 54. Let k ≥ 4. Then (2k-3)/(2(k-2)) ≤ 5/4, and the second term is less than 1. So the left side is less than (5/4)(k³+k²-k-1)+1 < (5/4)(k³+k²) ≤ (25/16)k³ < 2k³. ∎

## 6. Remarks

- *Where k ≥ 3 is used.* A small point is nonzero in k-1 colours, and Lemma 2 needs two of them. For k = 2 take 2ν-1 points with all pairs of colour 1 and about ν further points such that all pairs that meet them have colour 2. This system has about 3ν points. The points of the first kind are small and have only one nonzero colour.
- *The gap.* The lower bound has the factor 2(k-1), so no δ_k above 1 is possible. (Added on 1 January 2027: the factor 2(k-1) itself is not right for every sufficiently large number of colours, see [proof-cycles-many-colours.md](proof-cycles-many-colours.md).) The proof loses much when it counts classes, and we did not try to find the best δ_k that it can give. But δ_k → 0 as k → ∞ in this proof, while the page [proof-cycles-five-or-more-colours.md](proof-cycles-five-or-more-colours.md) has a gain of at least 8/25 for every k ≥ 5, by another method.
- *What was checked.* The program [code/cycles_even_colours.py](code/cycles_even_colours.py) checks Lemma 1, Lemma 2 and Lemma 5 in exact arithmetic on 3000 random coloured complete graphs with 3 or 4 colours and on some special ones, among them systems with 2(k-1)ν points, and the values of δ_k for k ≤ 12. This is a test and not a part of the proof.

This text has not been peer reviewed, and no human expert has read it.

Worked out with the help of an AI assistant.
