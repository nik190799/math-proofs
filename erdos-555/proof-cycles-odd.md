# Upper bounds for multicolour Ramsey numbers of odd cycles

## 1. Results

Graphs are finite and simple. e(F) is the number of edges and |F| the number of points of a graph F. C_{2l+1} is the cycle with 2l+1 edges. R_k(C_{2l+1}) is the least N such that every colouring of the edges of the complete graph K_N with k colours contains a C_{2l+1} with all edges of one colour. Put

**S = (k-1)(2l-1) + 1.**

**Theorem A.** Let k ≥ 2, 0 < eps ≤ 1 and l ≥ 4·2^{k/2}/√eps. Then R_k(C_{2l+1}) ≤ (1+eps)·2^k·S + 1.

**Theorem B.** Let k ≥ 2 and l ≥ 3. Then R_k(C_{2l+1}) ≤ e·k!·S + 1, where e = 2.718... .

**Theorem C.** Let k ≥ 2, l ≥ 3, 1 ≤ r ≤ k and l² > 2^{r+3} - 16. Then

R_k(C_{2l+1}) - 1 ≤ (k!/r!)·S·( 2^r/(1 - (2^{r+3}-16)/l²) + Σ_{i=r+1}^{k} r!/i! ).

*A and B follow from C.* For A take r = k; the sum is empty. The hypothesis gives l ≥ 8 and l² ≥ 2^{k+4}/eps, so (2^{k+3}-16)/l² < eps/2, and 1/(1 - eps/2) ≤ 1 + eps for 0 < eps ≤ 1. For B take r = 1. The condition reads l² > 0, and the bracket is 2 + Σ_{i=2}^{k} 1/i! < 2 + (e - 2) = e. ∎

The lower bound R_k(C_{2l+1}) ≥ 2^k·l + 1 is classical (Bondy and Erdős): start with K_{2l}, and k-1 times take two copies and join them by edges of a new colour. So for l as in Theorem A the upper bound is larger than the lower bound by a factor of about 2(k-1)(1+eps). For much longer cycles, l ≥ 2^{12k+182}, the lower bound is the exact value; this is proved on the companion page proof-cycles-odd-exact.md. The theorems here are for shorter cycles.

**Plan.** A colour without C_{2l+1} has few edges inside every layer of a breadth-first search tree (Lemma 3). Some early layer is thin (Lemma 4), so the graph can be cut into two sides with few edges inside the sides, apart from edges inside layers (Lemma 5). We do this for one colour after the other, always inside the parts we already have, for all but one of the colours. In a small part, the last colour can have only about half of all pairs, and the others have few edges there (Lemma 6). If l is too small for so many cuts, we first pass to neighbourhoods; each such step costs a factor of at most the number of colours still left (Section 6).

## 2. Three tools about cycles

A *cycle with a chord* is a cycle together with one edge joining two points that are not consecutive on it. Its length is the length of the cycle.

**Lemma 1.** Let c_0c_1...c_{m-1} be a cycle (indices modulo m) with the chord c_0c_a, 2 ≤ a ≤ m-2. Let its points be coloured red and blue, both colours being used. Let j be odd, 1 ≤ j ≤ m-1. Then the cycle with its chord contains a path with exactly j edges that has one red and one blue end.

*Proof.* Let f(i) be the colour of c_i, and suppose there is no such path.

*Step 1 (a period).* For each i, c_i, c_{i+1}, ..., c_{i+j} is a path with j edges, so f(i) = f(i+j). Hence f has the period g = gcd(j,m). As f is not constant, g ≥ 2. As g divides j and m-j, which are positive, j ≥ g and m-j ≥ g.

*Step 2 (symmetry).* Renaming c_i as c_{-i} turns the chord c_0c_a into c_0c_{m-a}. So we may assume a ≤ m-a.

*Step 3 (a period g_1 ≤ a).* We find g_1 ≥ 2 such that f has the period g_1, g_1 divides j and m, and g_1 ≤ a ≤ m-a. If g ≤ a, take g_1 = g. Now let a < g. Then j ≤ m-g < m-a. For 0 ≤ i ≤ j-1 consider

c_{-i}, ..., c_{-1}, c_0, c_a, c_{a+1}, ..., c_{a+j-1-i}.

This is a path, since a+j-1-i < m-i, and it has j edges. So f(-i) = f(a+j-1-i) = f(-i+a-1), as g divides j. Here -i runs over j ≥ g consecutive numbers, so f(i) = f(i+a-1) for all i. So f has the period g_1 = gcd(g, a-1) ≤ a-1, and g_1 ≥ 2, as f is not constant.

*Step 4 (two reflections).* Now g_1 ≤ min(j, m-j, a, m-a). Let φ be f as a function on the residues modulo g_1. Consider two families of paths; in both, i + i' = j-1.

First family: c_{-i}, ..., c_0, c_a, c_{a-1}, ..., c_{a-i'} with 0 ≤ i ≤ m-a-1 and 0 ≤ i' ≤ a-1.
Second family: c_i, ..., c_1, c_0, c_a, c_{a+1}, ..., c_{a+i'} with 0 ≤ i ≤ a-1 and 0 ≤ i' ≤ m-a-1.

All of these are paths with j edges. In the first family i runs over the integers from max(0, j-a) to min(m-a, j)-1. Their number is min(m-a, j) - max(0, j-a) = min(j, m-j, a, m-a) ≥ g_1. The same holds in the second family, with a and m-a exchanged. So in each family i takes every residue modulo g_1. The ends of a path in the first family have the indices -i and a-i' = a-j+1+i; in the second family they have the indices i and a+j-1-i. As g_1 divides j, for every residue y

φ(y) = φ(a+1-y) (first family) and φ(y) = φ(a-1-y) (second family).

Together φ(y) = φ(a+1-y) = φ(a-1-(a+1-y)) = φ(y-2). As g_1 divides the odd number j, it is odd, so φ is constant. This is a contradiction. ∎

A graph is *2-connected* if it has at least 3 points, is connected, and stays connected when any one point is deleted.

**Lemma 2.** Let F be a 2-connected graph with minimum degree at least d, where d ≥ 3. Then F contains a cycle with a chord of length at least min(|F|, 2d).

(Without the chord this is Dirac's theorem.) The letters in this proof are used only here.

*Proof of Lemma 2.* Let y_0 y_1 ... y_ω be a longest path in F. All neighbours of y_0 and of y_ω lie on it. Let I = {i : y_0y_i is an edge} and I' = {i : y_iy_ω is an edge}. So |I| ≥ d and |I'| ≥ d.

**Chord principle.** A cycle that contains y_0 and all neighbours of y_0 has a chord, for y_0 has at least 3 edges and only two of them are on the cycle.

*Case (a): i in I and i-1 in I' for some i.* Then y_0 ... y_{i-1} y_ω y_{ω-1} ... y_i y_0 is a cycle through all points of the path. If F had another point, then, F being connected, some point outside the cycle would have a neighbour on it, and this would give a path with more points than the longest one. So the cycle has length |F|, and it has a chord by the principle. If y_0y_ω is an edge, we are in this case, with i = ω.

*Case (b): not case (a), but there are i' in I' and i in I with i' < i.* Choose such a pair with i - i' smallest. Then no element of I ∪ I' lies strictly between i' and i, and i - i' ≥ 2. The cycle y_0 ... y_{i'} y_ω y_{ω-1} ... y_i y_0 consists of the points with index in [0,i'] ∪ [i,ω]. This set contains I, so there is a chord. The sets I and I'+1 = {i : i-1 in I'} are disjoint, as case (a) does not hold, and both lie in [1,i'+1] ∪ [i,ω]. The size of that set is the length of the cycle. So the length is at least 2d.

*Case (c): α ≤ β, where α = max I and β = min I'.* This is the remaining case. As y_0y_ω is not an edge, 0 < α ≤ β < ω.

*Ears.* An ear is a path in F from y_p to y_q, p < q, whose inner points are not on the path y_0...y_ω, and which is not an edge of that path. For each i with 0 < i < ω there is an ear with p < i < q: F - y_i is connected, so it contains a shortest path from {y_0, ..., y_{i-1}} to {y_{i+1}, ..., y_ω}, and this is an ear. If an ear starts at p = 0, its first step goes to a neighbour of y_0, which is on the path, so the ear is a single edge, q is in I, and q ≤ α. In the same way, an ear with q = ω has p in I' and p ≥ β.

*Choice of ears.* Let E_2 be an ear from p_2 to q_2 with p_2 < α < q_2 and with **q_2 as large as possible**. For i ≥ 2, as long as q_i ≤ β, let E_{i+1} be an ear from p_{i+1} to q_{i+1} with p_{i+1} < q_i < q_{i+1} and with **q_{i+1} as large as possible**. The numbers q_i increase, so the procedure ends. Let ν - 1 ≥ 2 be the first index with q_{ν-1} > β. So ν ≥ 3, and q_{ν-2} ≤ β if ν ≥ 4.

1. p_i > 0 for i ≥ 2, because q_i > α. Also q_{ν-1} < ω, because p_{ν-1} < β: we have p_{ν-1} < q_{ν-2} ≤ β if ν ≥ 4, and p_2 < α ≤ β if ν = 3.
2. If ν ≥ 4, then p_3 ≥ α, and p_{i+2} ≥ q_i for 2 ≤ i ≤ ν-3. Otherwise p_3 < α < q_3, or p_{i+2} < q_i < q_{i+2}, so E_{i+2} could have been chosen as E_{i+1} (with i = 1 in the first case), and q_{i+2} > q_{i+1}.
3. No two of the ears E_2, ..., E_{ν-1} have a common inner point. If E_i and E_{i'} with i < i' had one, then their union would contain an ear from p_i to q_{i'}. As p_i < q_{i-1} < q_{i'} (for i = 2, p_2 < α < q_{i'}) and q_{i'} > q_i, this contradicts the choice of E_i.

*Two edges at the ends.* Let α' = min{i in I : i > p_2}; it exists and is at most α, as p_2 < α. Let β' = max{i in I' : i < q_{ν-1}}; it exists and is at least β, as β < q_{ν-1}. We now have ν *jumps*: jump 1 is the edge y_0y_{α'}, jump i is E_i for 2 ≤ i ≤ ν-1, and jump ν is the edge y_{β'}y_ω. Put p_1 = 0, q_1 = α', p_ν = β' and q_ν = ω. Jump i goes from p_i to q_i, and

0 = p_1 < p_2 < q_1 ≤ p_3 < q_2 ≤ p_4 < q_3 ≤ ... < q_{ν-2} ≤ p_ν < q_{ν-1} < q_ν = ω.

Indeed p_{i+1} < q_i by the choices made, also for i = 1 and i = ν-1. Further, q_i ≤ p_{i+2} for i ≤ ν-3 by 2 (for i = 1, α' ≤ α ≤ p_3), and q_{ν-2} ≤ β ≤ β' = p_ν (for ν = 3, q_1 = α' ≤ α ≤ β).

*The cycle.* Take the following segments of the path, given by their indices: Seg_0 = [0, p_2], Seg_i = [q_i, p_{i+2}] for 1 ≤ i ≤ ν-2, and Seg_{ν-1} = [q_{ν-1}, ω]. By the order above they are disjoint; some may be single points. Each of the two ends of each segment is the end of exactly one jump (for a one-point segment, the point is the end of two jumps). Jump 1 joins Seg_0 to Seg_1, jump i joins Seg_{i-2} to Seg_i for 2 ≤ i ≤ ν-1, and jump ν joins Seg_{ν-2} to Seg_{ν-1}. So the segments are arranged in one ring,

... Seg_4, Seg_2, Seg_0, Seg_1, Seg_3, Seg_5, ...,

which is closed by jump ν. By 3 the jumps have no common inner points. So all segments and all jumps together form one cycle.

*It contains all neighbours of y_0 and of y_ω.* By the choice of α', I lies in [1,p_2] ∪ [α',α], and [α',α] lies in Seg_1 = [α', p_3], as α ≤ p_3 (by 2 if ν ≥ 4, and as α ≤ β ≤ β' = p_3 if ν = 3). By the choice of β', I' lies in [β,β'] ∪ [q_{ν-1}, ω-1], and [β,β'] lies in Seg_{ν-2} = [q_{ν-2}, β'].

So the cycle has a chord by the principle. I and I' have at most one common element, since α ≤ β, and neither 0 nor ω is in I ∪ I'. So the length is at least 2 + 2d - 1 = 2d + 1. ∎

**Theorem T (Woodall; see also Bondy).** Let G be a graph with w ≥ 3 points and at least ⌊w²/4⌋ + 1 edges, and let 3 ≤ t ≤ (w+3)/2. Then G contains a cycle of length d for every d with 3 ≤ d ≤ t.

This is the only result we quote without proof. The form (T') that we use is contained in Theorem 1 of Z. Füredi and D. S. Gunderson, Extremal numbers for odd cycles, arXiv 1310.6766, which gives the largest number of edges as ⌊w²/4⌋ for all w ≥ 4l-2. The original source is D. R. Woodall, Sufficient conditions for circuits in graphs, Proc. London Math. Soc. (3) 24 (1972), 739–755, Corollary 11; we have seen it only as quoted by later authors. (There the number of edges for t = (w+3)/2 is given as 2·(t-1)(t-2)/2 + 1, which is the same number.) We use it for t = 2l+1. The condition t ≤ (w+3)/2 then reads w ≥ 4l-1. So

(T') a graph with w ≥ 4l-1 points and without C_{2l+1} has at most w²/4 edges.

## 3. Layers are sparse

Fix l ≥ 3. *Free* means: without C_{2l+1}. Call a graph *sparse* if every nonempty set F of its points spans at most (l - 1/2)(|F|-1) edges. Subgraphs of sparse graphs are sparse.

Let G be a graph and v a point. The *layer* L_h is the set of points at distance h from v; L_0 = {v}. An edge of G joins two points of one layer or of two consecutive layers. A breadth-first search tree with root v joins every point of L_h, h ≥ 1, to one of its neighbours in L_{h-1}, its parent.

**Lemma 3.** Let G be free and 1 ≤ h ≤ l. Then the graph G[L_h] is sparse.

*Proof.* Suppose not. Take a nonempty set F ⊆ L_h with the fewest points among those with e(F) > (l - 1/2)(|F|-1), where e(F) counts the edges of G inside F, and let v' = |F|. Then v' ≥ 2, since one point spans no edge.

(i) (l - 1/2)(v'-1) < e(F) ≤ v'(v'-1)/2, so v' > 2l-1, that is v' ≥ 2l.

(ii) If a point has degree at most l-1 in F, deleting it leaves more than (l - 1/2)(v'-2) edges on v'-1 ≥ 1 points, against the choice of F. So all degrees in F are at least l ≥ 3.

(iii) G[F] is 2-connected. Otherwise it is the union of two graphs Π_1, Π_2, both nonempty and with fewer than v' points, with no common edge and at most one common point. Then (|Π_1|-1) + (|Π_2|-1) ≤ v'-1 and e(Π_1) + e(Π_2) = e(F) > (l - 1/2)(v'-1). So e(Π_i) > (l - 1/2)(|Π_i|-1) for i = 1 or 2, against the choice of F.

By Lemma 2 with d = l, G[F] contains a cycle Q with a chord, of length m ≥ min(v', 2l) = 2l. Let z be the lowest common ancestor of the points of Q in the breadth-first search tree. The points of Q are several points at the same depth h, so z has depth h-g with 1 ≤ g ≤ h ≤ l, and the points of Q lie in at least two different branches at z (a branch consists of a child of z and all its descendants). Colour the points of Q in one of these branches red and the other points of Q blue. Both colours are used.

Let j = 2l+1-2g. Then j is odd and 1 ≤ j ≤ 2l-1 ≤ m-1. By Lemma 1 the cycle Q with its chord contains a path with j edges from a red to a blue point. The two tree paths from these two points up to z have g edges each. They lie in different branches, so they meet only in z. Apart from their first points they lie in layers before L_h, so they do not meet the path in Q otherwise. All three paths together form a cycle with j + 2g = 2l+1 edges in G, a contradiction. ∎

The bound is sharp: in K_{2l} the layer L_1 is a K_{2l-1}, with (2l-1)(l-1) = (l - 1/2)(2l-2) edges.

## 4. Cutting one colour

**Lemma 4 (growth).** Let a_0 = 1, let a_1, ..., a_l ≥ 0, b_t = a_0 + ... + a_t, and q > 0. If a_t·a_{t+1} > q·b_t for all t with 0 ≤ t ≤ l-1, then b_l > q·l²/4.

*Proof.* Let s_t = √b_t, c = √q and δ = √3/2. We show s_t ≥ ct/2 + δ for 0 ≤ t ≤ l; then b_l ≥ (cl/2 + δ)² > ql²/4.

t = 0: s_0 = 1 > δ. t = 1: a_1 > q, so s_1 > √(1+c²) ≥ c/2 + δ, because the function √(1+x²) - x/2 has its minimum at x = 1/√3, with value 2/√3 - 1/(2√3) = √3/2. Now let 1 ≤ t ≤ l-1 and let the claim hold for t-1 and t. Then b_{t+1} - b_{t-1} = a_t + a_{t+1} ≥ 2√(a_t·a_{t+1}) > 2c·s_t. So

b_{t+1} > (c(t-1)/2 + δ)² + 2c(ct/2 + δ) = (c(t+1)/2 + δ)². ∎

**Lemma 5 (cut).** Let G be a free graph on a set W of w ≥ 1 points. Then W can be split into two sides, and some edges of G can be called *cross edges*, so that

(i) at most 2w²/l² cross edges have both ends on the same side;
(ii) for every nonempty U contained in one side, at most (l - 1/2)|U| edges of G inside U are not cross edges.

*Proof.* We cut off pieces one after the other. Let W' ≠ ∅ be the set of points still left, v any point of W', and L_0, L_1, ... the layers from v in the graph G[W']; layers may be empty. Let B_t = L_0 ∪ ... ∪ L_t. With q = 4w/l², Lemma 4 for a_t = |L_t| gives a t ≤ l-1 with

|L_t|·|L_{t+1}| ≤ (4w/l²)·|B_t|,

as otherwise |B_l| > ql²/4 = w. Take the first such t, make B_t a piece, remove it from W', and go on until no point is left.

The edges of G[W'] with exactly one end in B_t go from L_t to L_{t+1}. We call them cross edges. The pieces are disjoint, so there are at most (4w/l²)·w = 4w²/l² cross edges altogether, and they are exactly the edges of G between different pieces.

In each piece put the layers with even index on one side and those with odd index on the other. For each piece there are two ways to do this; choose one of them by tossing a fair coin, independently for the pieces. A cross edge joins two different pieces, so its ends are on the same side with probability 1/2. So for some choice at most 2w²/l² cross edges have both ends on the same side. This is (i).

An edge that is not a cross edge lies inside a piece. If its ends are on the same side, they lie in one layer L_h of this piece, with h ≤ t ≤ l-1, and h ≥ 1, as L_0 is one point. The graph G[W'] at the time of this piece is free, so by Lemma 3 every nonempty F ⊆ L_h spans at most (l - 1/2)(|F|-1) edges. Now let U be contained in one side. Its edges that are not cross edges lie in the disjoint sets U ∩ L_h, over all pieces and layers. So there are at most (l - 1/2)|U| of them. ∎

## 5. Free and sparse colours together

**Lemma 6.** Let l ≥ 3, k ≥ 2, 1 ≤ r ≤ k and l² > 2^{r+3} - 16. Let the edges of K_N be coloured with k colours so that r colours are free and the other k-r colours are sparse. Then N ≤ 2^r·S/(1 - (2^{r+3}-16)/l²).

*Proof.* Start with one cell, the set of all N points. For j = 1, ..., r-1 split every nonempty cell W into two by Lemma 5, applied to the j-th free colour inside W. Let A_j be the sum of |W|² over all cells after step j; A_0 = N². Splitting a cell into parts with x and y points replaces (x+y)² by x² + y² ≥ (x+y)²/2, so A_j ≥ A_{j-1}/2. Write A = A_{r-1}. Then

A ≥ N²/2^{r-1} and A_{j-1} ≤ 2^{r-j}·A.

Let X be the number of edges that lie inside a final cell and are cross edges of the step j that belongs to their colour. By Lemma 5(i),

X ≤ Σ_{j=1}^{r-1} (2/l²)·A_{j-1} ≤ (2/l²)(2^{r-1} + ... + 2)·A = (2/l²)(2^r - 2)·A.

Let U be a nonempty final cell, u = |U|, and let x_U be the number of these cross edges inside U. We claim

(1) u(u-1)/2 ≤ u²/4 + (k-1)(l - 1/2)u + x_U.

If u ≤ 4l-2, then u(u-1)/2 - u²/4 = u(u-2)/4 ≤ (l-1)u, and (1) holds as k ≥ 2. Let u ≥ 4l-1. By Lemma 5(ii), each of the r-1 colours that were cut has at most (l - 1/2)u edges inside U besides its cross edges, because U lies in one side of the cell that was cut in step j. Each of the k-r sparse colours has at most (l - 1/2)u edges inside U. The one remaining free colour has at most u²/4 edges inside U, by (T'). Together these are all u(u-1)/2 pairs. This is (1).

As (k-1)(l - 1/2) + 1/2 = S/2, (1) says u²/4 ≤ (S/2)u + x_U. The sum over all final cells is

A/4 ≤ S·N/2 + X ≤ S·N/2 + (2^{r+1} - 4)·A/l².

So A·(1 - (2^{r+3}-16)/l²) ≤ 2S·N. The bracket is positive, and A ≥ N²/2^{r-1}. This gives the lemma. ∎

The case r = 1 needs no cut: the lemma then says N ≤ 2S.

## 6. Proof of Theorem C

For 0 ≤ m ≤ k let f(m) be the largest w such that the edges of K_w can be coloured with k colours, of which m are free and k-m are sparse. For m ≥ 1 we show that f(m) is finite, given that f(m-1) is finite, and that

(2) f(m) ≤ m·f(m-1) + (k-m)(2l-1) + 1 ≤ m·f(m-1) + S.

Take such a colouring of K_w. A sparse colour has at most (l - 1/2)(w-1) edges, so its average degree is less than 2l-1. So some point v is on at most (k-m)(2l-1) edges of sparse colours, and on at least w-1-(k-m)(2l-1) edges of free colours. If this number is not positive, (2) holds. Otherwise at least a share 1/m of these edges has the same free colour i. Let W be the set of the other ends of these edges of colour i. In the graph of colour i, W is the first layer from v, so inside W colour i is sparse, by Lemma 3 with h = 1. The other colours stay free or sparse inside W. So |W| ≤ f(m-1), and w-1-(k-m)(2l-1) ≤ m·f(m-1).

To start, f(0) is finite: if all k colours are sparse and w ≥ 2, then w(w-1)/2 ≤ k(l - 1/2)(w-1), so w ≤ k(2l-1). So

(3) f(0) ≤ k(2l-1).

Dividing (2) by m! and adding up for m = r+1, ..., k gives

f(k) ≤ (k!/r!)·( f(r) + S·Σ_{i=r+1}^{k} r!/i! ).

Lemma 6 bounds f(r). By definition R_k(C_{2l+1}) = f(k) + 1. This proves Theorem C. ∎

**A version without Theorem T.** Using (3) instead of Lemma 6, (2) gives f(1) ≤ k(2l-1) + S = 2S + 2l - 2 and then f(k) < k!·(e·S + 2l - 2). So R_k(C_{2l+1}) ≤ k!·(e·S + 2l - 2) + 1 for all k ≥ 2 and l ≥ 3. This is slightly weaker than Theorem B, and its proof is complete in this text.

## 7. Remarks

*A condition on l is needed in Theorem A.* Day and Johnson proved that for every fixed l there is δ = δ(l) > 0 with R_k(C_{2l+1}) > 2l·(2+δ)^{k-1} for all sufficiently large k. For fixed l the bound of Theorem A is only 2^k times a linear function of k, so without a condition on l it would be false for large k. More is now claimed: a recent preprint of R. Steiner (Locally bipartite subgraphs via multicolor Ramsey numbers, arXiv 2608.02522, version 2, which replaces the withdrawn arXiv 2608.02537) states that R_k(C_{2l+1})^{1/k} tends to infinity with k for every fixed l. We do not know the correct size of l in terms of k.

*Theorem B and fixed l.* For fixed l and large k, Theorem B is weaker than the known bounds of order C^k·(k!)^{1/l}, see Section 8. It is meant for l that is not small compared with k.

*The remaining factor.* Our final cells have up to about 4(k-1)l points: about 2(k-1)l because of the k-1 colours that are sparse there, and twice as many because the last colour may have half of all pairs. This is where the factor k-1 comes from. Without a relation between k and l such a factor cannot be avoided inside a cell: if there is an affine plane of order 2l, for example if 2l is a power of 2, its 2l+1 classes of parallel lines give a colouring of K_{4l²} with 2l+1 colours in which every colour consists of disjoint copies of K_{2l}. So every colour is free, and every nonempty set F of points spans at most l(|F|-1) edges of each colour. This is almost the condition "sparse", and there are about 2(k-1)l points, where k = 2l+1. This says nothing about k much smaller than l.

## 8. Related work and status

- **Bondy and Erdős** (Ramsey numbers for cycles in graphs, J. Combin. Theory Ser. B 14 (1973), 46–54) gave the bounds 2^k·l + 1 ≤ R_k(C_{2l+1}) ≤ 2l·(k+2)! and conjectured that the lower bound is the truth. Theorem B is smaller than their upper bound for all k ≥ 2 and l ≥ 3: as S ≤ 2(k-1)l, it is at most 2l·e(k-1)·k! + 1, while (k+2)! = (k+1)(k+2)·k!.
- **Few colours.** For k = 2 the exact value R_2(C_{2l+1}) = 4l+1 for l ≥ 2 is classical (Bondy and Erdős, Faudree and Schelp, Rosta). For k = 3, Kohayakawa, Simonovits and Skokan proved R_3(C_{2l+1}) = 8l+1 for all sufficiently large l, and an unrefereed formal proof by A. J. D. Russell (github.com/AlexxRussell/erdos-556), which we have not checked, claims it for all l ≥ 2. So the theorems here are of interest for k ≥ 4.
- **Łuczak, Simonovits and Skokan** (On the multi-colored Ramsey numbers of cycles, arXiv 1005.3926) proved R_k(C_n) ≤ k·2^k·n + o(n) for fixed k ≥ 4, n odd, n → ∞. With n = 2l+1 the main term is 2k·2^k·l; in Theorem A it is 2(k-1)·2^k·l·(1+eps). They use the regularity lemma, so no explicit range of n comes out. Their proof also cuts the points into 2^k cells and counts sparse edges inside a cell. Our proof follows the same general plan; what differs is that we cut the original graph directly, without the regularity lemma, and this gives the explicit range.
- **Jenssen and Skokan** (Exact Ramsey numbers of odd cycles via nonlinear optimisation, arXiv 1608.05705) proved R_k(C_{2l+1}) = 2^k·l + 1 for every fixed k and all sufficiently large l. There this is much better than Theorem A. Their proof gives no effective bound on how large l must be.
- **Day and Johnson** (Multicolour Ramsey numbers of odd cycles, arXiv 1602.07607): the lower bound quoted in Section 7. The preprint of Steiner quoted there goes further.
- **Many colours.** Lin and Chen (arXiv 1506.04348) proved that for each fixed l ≥ 2 there is c = c(l) with R_k(C_{2l+1}) < c^k·√(k!) for all sufficiently large k; for l = 2 such a bound is due to Li (2009), which we have seen only as quoted. Axenovich, Cames van Batenburg, Janzer, Michel and Rundström (arXiv 2510.17981) proved R_k(C_{2l+1}) ≤ (4l-2)^k·k^{k/l} + 1 for all k and l. Miyazaki, Mulrenin, Pohoata and Zheng (arXiv 2605.15147) improved this to (4l-2)^k·(k!)^{1/l} + 1. Huang, Yang and Chen (arXiv 2608.01921) replaced the main factor (4l-2)^k by (2l-1)^k, up to lower-order factors, for fixed l and large k. For fixed l and large k these bounds are much better than ours. When l is large compared with k, the factor l^k makes them much weaker than Theorems A and B, which are linear in l.

We have not found Theorems A, B and C in the literature, but our search was short, and we cannot exclude that they are known.

The program code/cycles_odd.py tests the lemmas and the constants on small graphs and colourings. These tests are not part of the proof, and they do not reach the range of l in Theorem A.

This text has not been peer reviewed, and no human expert has read it.

Worked out with the help of an AI assistant.
