# An explicit upper bound for graphs without a cycle of length 2n

## 1. Results

Graphs are finite and simple. e(F) is the number of edges and |F| the number of points of a graph F. C_2n is the cycle with 2n edges, and ex(N, C_2n) is the largest number of edges of a graph with N points that contains no C_2n. R_k(C_2n) is the least N such that every colouring of the edges of the complete graph on N points with k colours contains a C_2n with all edges of one colour. "log" is the natural logarithm.

**Theorem 1.** For every n ≥ 3 and every N ≥ 1,

ex(N, C_2n) ≤ (n-1)^(1-1/n) (N/2)^(1/n) N + 2(n-1) N.

The first term equals (2(n-1))^(-1/n) · (n-1) N^(1+1/n). So Theorem 1 implies the simpler bound

(1.1)  ex(N, C_2n) ≤ (n-1) N^(1+1/n) + 2(n-1) N.

**Corollary 2.** For all k ≥ 1 and n ≥ 3,

R_k(C_2n) ≤ 2k(n-1) [ (6kn)^(1/(n-1)) + 2 ] + 2.

Hence R_k(C_2n) ≤ (6+o(1)) k n when n -> infinity and (log k)/n -> 0. Here k may be fixed or may grow with n.

Both conditions are needed for the last sentence as we read it from the formula: for bounded n, or if (log k)/n stays above a positive constant, the factor (6kn)^(1/(n-1)) does not tend to 1.

**Earlier bounds.** Pikhurko proved ex(N, C_2n) ≤ (n-1) N^(1+1/n) + 16(n-1) N for all n ≥ 2 and N ≥ 1. The method below is similar to his: layers around a point, and cycles with a chord inside the layers. As far as we can see, the differences are that we use a subgraph of largest density in place of one of large minimum degree, that we use the lemma on cycles with a chord in the form of Lemma B below, and that the layers start at a point of largest degree. The gain is modest: 2 in place of 16 in the second term, and the factor (2(n-1))^(-1/n) in the first, which is about 0.63 for n = 3, 0.64 for n = 4 and about 0.75 for n = 10, and tends to 1 as n grows. For fixed n ≥ 4 and N -> infinity, the leading factor in Theorem 1 is not the best known: a recent preprint of Wu and Peng gives (4/5)√n in its place, a preprint of Korsky gives √(n-1)/2 for n ≥ 17, and Bukh and Jiang, and later He, had earlier obtained bounds of order √n log n and √(n log n). What Theorem 1 offers is a bound with all constants explicit that holds for every N; see Section 6.

**Plan.** A cycle with a chord contains paths of nearly every length between two classes of its points (Lemma A). A graph F with more than q(|F|-1) edges contains a cycle with a chord on at least 2q+1 points (Lemma B). So in a graph without C_2n the layers around a point span few edges (Lemma C). If the graph is dense, then the layers must grow by a constant factor n times in a row, and this needs more than N points.

A *cycle with a chord* is a cycle together with one edge that joins two points of the cycle that are not consecutive on it. Its length is the length of the cycle.

## 2. Paths of prescribed length

**Lemma A.** Let c_0 c_1 ... c_{m-1} be a cycle (indices modulo m) with the chord c_0 c_a, where 2 ≤ a ≤ m-2. Let its points be coloured red and blue, both colours being used, and let 1 ≤ ℓ ≤ m-1. Then the cycle with its chord contains a path with exactly ℓ edges that has one red and one blue end, except in the following case: m is even, a is odd, the two colour classes are the points with even and with odd index, and ℓ is even.

In the exceptional case the graph is bipartite and the colour classes are its sides.

*Proof.* Let f(i) be the colour of c_i. Suppose that there is no path as required for ℓ. We show that we are in the exceptional case. As both colours occur on the cycle, some edge of the cycle has two colours, so ℓ ≥ 2.

*Step 1 (a period).* For each i the arc c_i, c_{i+1}, ..., c_{i+ℓ} is a path with ℓ edges, so f(i) = f(i+ℓ). Hence f has the period g = gcd(ℓ,m). As f is not constant, g ≥ 2. As g divides ℓ and m - ℓ, which are positive, ℓ ≥ g and m - ℓ ≥ g.

*Step 2 (symmetry).* Renaming c_i as c_{-i} turns the chord c_0c_a into c_0c_{m-a}. It keeps the hypotheses and, as a and m - a have the same parity for even m, also the description of the exceptional case. So assume a ≤ m - a.

*Step 3 (a period g_1 ≤ a).* We find g_1 ≥ 2 such that f has period g_1, g_1 divides ℓ and m, and g_1 ≤ a ≤ m - a. If g ≤ a, take g_1 = g. Now let a < g. Then ℓ ≤ m - g < m - a. For 0 ≤ i ≤ ℓ-1 consider

c_{-i}, ..., c_{-1}, c_0, c_a, c_{a+1}, ..., c_{a+ℓ-1-i}.

This is a path, since a + ℓ - 1 - i < m - i, and it has ℓ edges. So f(-i) = f(a+ℓ-1-i) = f(-i+a-1), as g divides ℓ. Here -i runs over ℓ ≥ g consecutive numbers, so f(i) = f(i+a-1) for all i. So f has the period g_1 = gcd(g, a-1) ≤ a - 1. It is at least 2, as f is not constant.

*Step 4 (two reflections).* Since g_1 divides ℓ and m, we have g_1 ≤ min(ℓ, m-ℓ, a, m-a). Let phi be f regarded as a function on the residues modulo g_1. Consider two families of paths; in both, i + i' = ℓ - 1.

First family: c_{-i}, ..., c_0, c_a, c_{a-1}, ..., c_{a-i'} with 0 ≤ i ≤ m-a-1 and 0 ≤ i' ≤ a-1.
Second family: c_i, ..., c_1, c_0, c_a, c_{a+1}, ..., c_{a+i'} with 0 ≤ i ≤ a-1 and 0 ≤ i' ≤ m-a-1.

All of these are paths with ℓ edges. In the first family i runs over the integers from max(0, ℓ-a) to min(m-a, ℓ) - 1. Their number is min(m-a, ℓ) - max(0, ℓ-a) = min(ℓ, m-ℓ, a, m-a) ≥ g_1. The same holds in the second family, with a and m - a exchanged. So in each family i takes every residue modulo g_1. The ends of a path in the first family have the indices -i and a - i' = a - ℓ + 1 + i, and those in the second family have i and a + ℓ - 1 - i. As g_1 divides ℓ, for every residue y

phi(y) = phi(a+1-y) (first family)  and  phi(y) = phi(a-1-y) (second family).

Together, phi(y) = phi(a+1-y) = phi(a-1-(a+1-y)) = phi(y-2). If g_1 were odd, phi would be constant. So g_1 is even, m and ℓ are even, and the colour of c_i is given by the parity of i.

*Step 5 (parity).* The first family is not empty. The indices of the two ends of a path in it differ by a - i' + i, which has the parity of a + ℓ - 1, hence of a + 1. If a were even, the ends would have different colours, a contradiction. So a is odd, and this is the exceptional case.

Conversely, in the exceptional case the graph is bipartite with the colour classes as sides, and a path of even length has both ends on one side. ∎

## 3. A long cycle with a chord

**Proposition 3.** Let F be a 2-connected graph with minimum degree at least d, where d ≥ 3. Then F contains a cycle with a chord of length at least min(|F|, 2d).

**Lemma B.** Let q ≥ 2 be an integer, and let F be a nonempty graph with e(F) > q(|F|-1). Then F contains a cycle with a chord of length at least 2q+1.

*Proof of Lemma B from Proposition 3.* Let F' be a subgraph of F with the fewest points among the nonempty subgraphs with e(F') > q(|F'|-1), and v' = |F'|. A graph with one point has no edges, so v' ≥ 2.
(i) q(v'-1) < e(F') ≤ v'(v'-1)/2, so v' ≥ 2q+1 ≥ 5.
(ii) If a point has degree at most q, deleting it leaves more than q(v'-2) edges on v'-1 ≥ 1 points, a contradiction. So all degrees are at least q+1 ≥ 3.
(iii) F' is 2-connected. Otherwise F' is the union of two nonempty subgraphs Π_1 and Π_2 with fewer points each and with at most one common point, and without common edges. Then (|Π_1|-1) + (|Π_2|-1) ≤ v'-1 and e(Π_1) + e(Π_2) = e(F') > q(v'-1), so e(Π_i) > q(|Π_i|-1) for i = 1 or i = 2, a contradiction.
Let d be the minimum degree of F', so d ≥ q+1. Proposition 3 gives a cycle with a chord of length at least min(v', 2d) ≥ 2q+1. ∎

*Proof of Proposition 3.* Let y_0 y_1 ... y_ω be a longest path in F. All neighbours of y_0 and of y_ω lie on it. Let I = {i : y_0y_i is an edge} and I' = {i : y_iy_ω is an edge}. So |I| ≥ d and |I'| ≥ d.

**Chord principle.** A cycle that contains y_0 and all neighbours of y_0 has a chord, for y_0 has at least 3 edges and only two of them are on the cycle.

*Case (a): i in I and i-1 in I' for some i.* Then y_0 ... y_{i-1} y_ω y_{ω-1} ... y_i y_0 is a cycle through all points of the path. If F had another point, then, F being connected, some point outside the cycle would have a neighbour on it, and this would give a path with more points than the longest one. So the cycle has length |F|, and it has a chord by the principle. If y_0y_ω is an edge, we are in this case, with i = ω.

*Case (b): not case (a), but there are i' in I' and i in I with i' < i.* Choose such a pair with i - i' smallest. Then no element of I ∪ I' lies strictly between i' and i, and i - i' ≥ 2. The cycle y_0 ... y_{i'} y_ω y_{ω-1} ... y_i y_0 consists of the points with index in [0,i'] ∪ [i,ω]. This set contains I, so there is a chord. The sets I and I'+1 = {i : i-1 in I'} are disjoint, as case (a) does not hold, and both lie in [1,i'+1] ∪ [i,ω]. The size of that set is the length of the cycle. So the length is at least 2d.

*Case (c): α ≤ β, where α = max I and β = min I'.* This is the remaining case. As y_0y_ω is not an edge, 0 < α ≤ β < ω.

*Ears.* An ear is a path in F from y_l to y_r, l < r, whose inner points are not on the path y_0...y_ω, and which is not an edge of that path. For each i with 0 < i < ω there is an ear with l < i < r: F - y_i is connected, so it contains a shortest path from {y_0, ..., y_{i-1}} to {y_{i+1}, ..., y_ω}, and this is an ear. If an ear starts at l = 0, its first step goes to a neighbour of y_0, which is on the path, so the ear is a single edge, r is in I, and r ≤ α. In the same way, an ear with r = ω has l in I' and l ≥ β.

*Choice of ears.* Let E_2 be an ear from l_2 to r_2 with l_2 < α < r_2 and with **r_2 as large as possible**. For i ≥ 2, as long as r_i ≤ β, let E_{i+1} be an ear from l_{i+1} to r_{i+1} with l_{i+1} < r_i < r_{i+1} and with **r_{i+1} as large as possible**. The numbers r_i increase, so the procedure ends. Let ν - 1 ≥ 2 be the first index with r_{ν-1} > β. So ν ≥ 3, and r_{ν-2} ≤ β if ν ≥ 4.

1. l_i > 0 for i ≥ 2, because r_i > α. Also r_{ν-1} < ω, because l_{ν-1} < β: we have l_{ν-1} < r_{ν-2} ≤ β if ν ≥ 4, and l_2 < α ≤ β if ν = 3.
2. If ν ≥ 4, then l_3 ≥ α, and l_{i+2} ≥ r_i for 2 ≤ i ≤ ν-3. Otherwise l_3 < α < r_3, or l_{i+2} < r_i < r_{i+2}, so E_{i+2} could have been chosen as E_{i+1} (with i = 1 in the first case), and r_{i+2} > r_{i+1}.
3. No two of the ears E_2, ..., E_{ν-1} have a common inner point. If E_i and E_{i'} with i < i' had one, then their union would contain an ear from l_i to r_{i'}. As l_i < r_{i-1} < r_{i'} (for i = 2, l_2 < α < r_{i'}) and r_{i'} > r_i, this contradicts the choice of E_i.

*Two edges at the ends.* Let α' = min{i in I : i > l_2}; it exists and is at most α, as l_2 < α. Let β' = max{i in I' : i < r_{ν-1}}; it exists and is at least β, as β < r_{ν-1}. We now have ν *jumps*: jump 1 is the edge y_0y_{α'}, jump i is E_i for 2 ≤ i ≤ ν-1, and jump ν is the edge y_{β'}y_ω. Put l_1 = 0, r_1 = α', l_ν = β' and r_ν = ω. Jump i goes from l_i to r_i, and

0 = l_1 < l_2 < r_1 ≤ l_3 < r_2 ≤ l_4 < r_3 ≤ ... < r_{ν-2} ≤ l_ν < r_{ν-1} < r_ν = ω.

Indeed l_{i+1} < r_i by the choices made, also for i = 1 and i = ν-1. Further, r_i ≤ l_{i+2} for i ≤ ν-3 by 2 (for i = 1, α' ≤ α ≤ l_3), and r_{ν-2} ≤ β ≤ β' = l_ν (for ν = 3, r_1 = α' ≤ α ≤ β).

*The cycle.* Take the following segments of the path, given by their indices: Seg_0 = [0, l_2], Seg_i = [r_i, l_{i+2}] for 1 ≤ i ≤ ν-2, and Seg_{ν-1} = [r_{ν-1}, ω]. By the order above they are disjoint; some may be single points. Each of the two ends of each segment is the end of exactly one jump (for a one-point segment, the point is the end of two jumps). Jump 1 joins Seg_0 to Seg_1, jump i joins Seg_{i-2} to Seg_i for 2 ≤ i ≤ ν-1, and jump ν joins Seg_{ν-2} to Seg_{ν-1}. So the segments are arranged in one ring,

... Seg_4, Seg_2, Seg_0, Seg_1, Seg_3, Seg_5, ...,

which is closed by jump ν. By 3 the jumps have no common inner points. So all segments and all jumps together form one cycle.

*It contains all neighbours of y_0 and of y_ω.* By the choice of α', I lies in [1,l_2] ∪ [α',α], and [α',α] lies in Seg_1 = [α', l_3], as α ≤ l_3 (by 2 if ν ≥ 4, and as α ≤ β ≤ β' = l_3 if ν = 3). By the choice of β', I' lies in [β,β'] ∪ [r_{ν-1}, ω-1], and [β,β'] lies in Seg_{ν-2} = [r_{ν-2}, β'].

So the cycle has a chord by the principle. I and I' have at most one common element, since α ≤ β, and neither 0 nor ω is in I ∪ I'. So the length is at least 2 + 2d - 1 = 2d + 1. ∎

## 4. The layers around a point

Let H be a graph and x a point of H. For i ≥ 0 let V_i be the set of points at distance i from x; so V_0 = {x}, and V_i may be empty for large i. H[V_i] is the subgraph of H on V_i, and H[V_i, V_{i+1}] is the bipartite subgraph of the edges between V_i and V_{i+1}.

**Lemma C.** Let n ≥ 3, let H contain no C_2n, and let 1 ≤ i ≤ n-1. Then
(a) e(H[V_i]) ≤ (n-1)(|V_i| - 1) if V_i is not empty;
(b) e(H[V_i, V_{i+1}]) ≤ (n-1)(|V_i| + |V_{i+1}| - 1) if V_i is not empty.
In particular e(H[V_i]) ≤ (n-1)|V_i| and e(H[V_i, V_{i+1}]) ≤ (n-1)(|V_i| + |V_{i+1}|), also when V_i is empty.

*Proof.* Join every point of V_{i'}, i' ≥ 1, to one neighbour in V_{i'-1}, its parent. This gives a tree T with root x, in which every point of V_{i'} has depth i'.

Suppose that (a) or (b) is false. By Lemma B with q = n-1 ≥ 2, the graph H[V_i] or H[V_i, V_{i+1}] contains a cycle with a chord, Γ, of length m ≥ 2n-1. If Γ is bipartite, then m is even, so m ≥ 2n.

*The set Z.* If Γ is not bipartite, then we are in (a), and Z is the set of all points of Γ. If Γ is bipartite, then Z is one side of Γ; in (b) we take the side that lies in V_i. In every case Z lies in V_i and has at least 2 points.

*Colours.* Let z be the lowest common ancestor of Z in T, and let h be the difference between i and the depth of z. As Z has two points of depth i, h ≥ 1; and h ≤ i ≤ n-1. The points of Z lie below at least two different children of z. Choose one of these children. Colour the points of Z below it red, and colour all other points of Γ blue. So Z has red and blue points.

*The path.* Let ℓ = 2n - 2h. This is even, and 2 ≤ ℓ ≤ 2n-2 ≤ m-1. We claim that Γ contains a path P with ℓ edges, one red end and one blue end, both ends in Z.

- If Γ is not bipartite, the exceptional case of Lemma A does not occur, and Lemma A gives P. Every point of Γ is in Z.
- If Γ is bipartite, the red points form a nonempty proper subset of the side Z. So red and blue are not the two sides of Γ, the exceptional case does not occur, and Lemma A gives P. As ℓ is even, both ends of P are on the same side of Γ. The red end is in Z, so the blue end is in Z too.

*Closing.* The ends of P lie below different children of z. So the tree paths from them to z have h edges each and meet only in z. All points of these tree paths except the ends of P have depth less than i, while all points of P have depth i or i+1. So P and the two tree paths form a cycle of length ℓ + 2h = 2n in H, a contradiction. ∎

## 5. Proofs of the results

**Proof of Theorem 1.** Let G be a graph with N points and without C_2n. We may assume that G has an edge. Let H be a nonempty subgraph of G for which rho = e(H)/|H| is largest. So rho ≥ e(G)/N, and it is enough to show

(5.1)  rho ≤ (n-1)^(1-1/n) (N/2)^(1/n) + 2(n-1).

*Edges that meet a set.* Let S be a set of points of H. By the choice of H, at most rho(|H| - |S|) edges of H have no end in S (this also holds if S is everything). So at least rho|S| edges of H have an end in S.

*The root.* The average degree in H is 2 rho. Let x be a point of largest degree in H, so x has at least 2 rho neighbours. Let V_0, V_1, ... be the layers of H around x, and let b_t = |V_0| + |V_1| + ... + |V_t|. So b_0 = 1, b_1 ≥ 1 + 2 rho, and b_t ≤ |H| ≤ N for all t.

*One step.* Let 1 ≤ t ≤ n. Every edge of H with an end in V_0 ∪ ... ∪ V_{t-1} lies in H[V_i] or in H[V_i, V_{i+1}] for some i ≤ t-1. For i = 0 these graphs have together |V_1| edges. For 1 ≤ i ≤ t-1 ≤ n-1 we use Lemma C. So

rho b_{t-1} ≤ |V_1| + Σ_{i=1}^{t-1} [ (n-1)|V_i| + (n-1)(|V_i| + |V_{i+1}|) ]
 = |V_1| + 2(n-1)(b_{t-1} - 1) + (n-1)(b_t - 1 - |V_1|)
 ≤ 2(n-1) b_{t-1} + (n-1) b_t.

In the second line we used that |V_1| + ... + |V_{t-1}| = b_{t-1} - 1 and |V_2| + ... + |V_t| = b_t - 1 - |V_1|. The result is

(5.2)  (rho - 2(n-1)) b_{t-1} ≤ (n-1) b_t  for 1 ≤ t ≤ n.

*Growth.* If rho ≤ 2(n-1), then (5.1) holds. Otherwise let y = (rho - 2(n-1))/(n-1) > 0. By (5.2), b_t ≥ y b_{t-1} for t = 2, ..., n. These are n-1 steps, so

N ≥ b_n ≥ y^(n-1) b_1 > 2 rho y^(n-1) > 2(n-1) y^n,

as rho = (n-1)(y+2) > (n-1) y. Hence y < (N/(2(n-1)))^(1/n), and

rho = (n-1) y + 2(n-1) < (n-1) (N/(2(n-1)))^(1/n) + 2(n-1) = (n-1)^(1-1/n) (N/2)^(1/n) + 2(n-1). ∎

**Proof of Corollary 2.** Let N = R_k(C_2n) - 1. As R_k(C_2n) ≥ 2n, N ≥ 1. There is a colouring of the edges of the complete graph on N points with k colours and without a C_2n of one colour. Some colour has at least N(N-1)/(2k) edges. Let x = N^(1/n) ≥ 1. By (1.1),

(5.3)  N - 1 ≤ 2k(n-1)(x+2).

As x ≥ 1, the right side is at most 6k(n-1)x = 6knx - 6kx ≤ 6knx - 1. So x^n = N ≤ 6knx, that is x ≤ (6kn)^(1/(n-1)). We insert this in (5.3) and add 2:

R_k(C_2n) = N + 1 ≤ 2k(n-1) [ (6kn)^(1/(n-1)) + 2 ] + 2.

If n -> infinity and (log k)/n -> 0, then log(6kn)/(n-1) -> 0, so (6kn)^(1/(n-1)) -> 1. The bound becomes 2k(n-1)(3+o(1)) + 2 = (6+o(1)) k n. ∎

*Example.* For k = 100 and n = 50, Corollary 2 gives R_k(C_2n) ≤ 31,696.

## 6. Related work and what has been checked

**Turán numbers.** Bondy and Simonovits proved that ex(N, C_2n) is at most a constant, depending on n, times N^(1+1/n). Pikhurko's bound (n-1) N^(1+1/n) + 16(n-1) N is quoted in Section 1; the proof here is close to his. Bukh and Jiang proved ex(N, C_2n) ≤ 80 √n log n · N^(1+1/n) + 10 n^2 N for N ≥ (2n)^(8n^2). He improved the leading factor to the order √(n log n), for N larger still in terms of n. Wu and Peng (Even-cycle Turán numbers without a logarithmic factor, preprint, 11 December 2026, doi:10.5281/zenodo.25067014) state that for every fixed n ≥ 4 the leading factor can be taken at most (4/5)√n, and at most √(n/2) + O(n^(1/4) √(log n)); for C_8, C_10, C_12 and C_14 they give 0.773160, 0.937580, 1.223798 and 1.435525, where Theorem 1 gives about 1.917, 2.639, 3.407 and 4.207. So for every fixed n ≥ 4 and N -> infinity their bound is better than Theorem 1. Their lower-order term is O(N) for C_8 and C_10 and O_n(N^(1+1/n-1/(n(n-1)))) in general, with a constant that depends on n and is not specified. Their bound therefore does not give Theorem 1 for a given N, and it does not give Corollary 2, where n grows and N^(1/n) stays bounded. Their proof starts from the same estimate for the edges between two layers, which goes back to Pikhurko, and then counts walks of length n that are monotone from both ends. For every fixed n ≥ 17, Korsky (Bounds for the Turán number of an even cycle, preprint, 14 December 2026, hexagonmath.org/2612.02113v1) states ex(N, C_2n) ≤ (√(n-1)/2) N^(1+1/n) + O_n(N), with a constant in O_n(N) that is not specified. So this bound also does not give Theorem 1 for a given N, or Corollary 2. For n = 3, Füredi, Naor and Verstraëte proved the better leading factor 0.6272, and a recent preprint of Das, Islam, Mohapatra and Sen (arXiv 2609.10003) states 0.6144. Theorem 1 is meant for moderate N, and for n that grows with N.

**Ramsey numbers.** Used in the same way as in Section 5, Pikhurko's bound gives R_k(C_2n) ≤ (34+o(1)) k n when n -> infinity and (log k)/n -> 0. For fixed n ≥ 4 and k -> infinity, the bound of Wu and Peng gives, in the same way, R_k(C_2n) ≤ (c_n + o(1)) k^(n/(n-1)) with c_n = ((8/5)√n)^(n/(n-1)), and c_4 = 1.789; Theorem 1 gives only 2(n-1) in place of c_n. For n ≥ 17, Korsky's bound gives the smaller value c_n = (n-1)^(n/(2(n-1))). Corollary 2 is of interest when log k is small against n. For a fixed number k ≥ 4 of colours and n -> infinity much better bounds are known: (2k - 1/2) n + o(n) by Davies, Jenssen and Roberts, and (2k - 1 + o(1)) n by Knierim and Su. From below, R_k(C_2n) ≥ 2(k-1)(n-1) + 2, due to Sun, Yang, Xu and Li. So for k -> infinity the constant 6 is at most a factor 3 away from the truth. The companion page "Cycles of length exactly 2n in graphs with more than (1+eps) n N edges" (proof-cycles-long.md) proves the constant 2+eps, but only when n is at least a very large constant, depending on eps, times log k. Corollary 2 has small explicit constants and holds for all k and all n ≥ 3.

**What has been checked.** The proofs above are complete, apart from elementary facts. The program code/cycles_side.py tests Lemma A for all cycles with a chord on up to 11 points; Lemma B for q = 2 on all graphs with at most 6 points; Lemma C and the edge count behind inequality (5.2) on random maximal graphs without C_6 or C_8; Theorem 1 against known exact values of ex(N, C_6) and ex(N, C_8) for N = 19, 20, 25, 26, where the bound is about three times the exact value, so this is a weak test; and the arithmetic of Corollary 2 for k, n < 60. The statements of earlier results are quoted. The preprints of Wu and Peng, of Korsky and of Das et al. have, as far as we know, not been refereed; we quote their statements. The proof has not been peer reviewed, and no human expert has read it. Worked out with the help of an AI assistant.
