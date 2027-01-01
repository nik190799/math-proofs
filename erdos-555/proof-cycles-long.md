# Cycles of length exactly 2n in graphs with more than (1+eps) n N edges

## 1. Results

Graphs are finite and simple. e(F) is the number of edges and |F| the number of points of a graph F. "log" is the natural logarithm. C_2n is the cycle with 2n edges.

**Theorem 1 (main theorem).** For every eps with 0 < eps ≤ 1 there is a constant C = C(eps) such that the following holds. If G is a graph with N ≥ 1 points, n is a positive integer, e(G) > (1+eps) n N, and n ≥ C · log N, then G contains a cycle of length exactly 2n. One may take C(eps) = 10^11 / eps^5.

R_k(C_2n) is the least N such that every colouring of the edges of the complete graph on N points with k colours contains a C_2n with all edges of one colour.

**Corollary 2.** For every eps with 0 < eps ≤ 1 there is a constant C' = C'(eps) such that R_k(C_2n) ≤ (2+eps) k n for all integers k ≥ 1 and n ≥ 2 with n ≥ C' · log k. One may take C'(eps) = 2·10^16 / eps^6.

For k = 1 the condition n ≥ C' log k is empty; the statement is then the trivial fact R_1(C_2n) = 2n, for every n ≥ 2.

**Proposition 3 (lower bound).** R_k(C_2n) ≥ 2(k-1)(n-1) + 1 for all k ≥ 2 and n ≥ 2.

**Corollary 4.** If k -> infinity and n/log k -> infinity, then R_k(C_2n) = (2+o(1)) k n.

For short cycles the linear bound fails. This follows from known facts; we include it in Section 11 for comparison: for every fixed c, R_k(C_2n) > c k n once k is large and 2 ≤ n ≤ (2/3 - o(1)) log k / log log k. So the range in Corollaries 2 and 4 is best possible up to a factor of order log log k.

*Must k go to infinity?* For the upper bound, no: Corollary 2 holds for every k ≥ 1. For the asymptotic equality our proof needs it: if k stays bounded, the lower bound is only about 2(k-1)n, and a gap of about 2n to the upper bound remains.

**Plan of the proof of Theorem 1.** A long cycle with one chord contains paths of nearly every length between two classes of its points (Lemma A). A nonempty graph F with more than q(|F|-1) edges, q ≥ 2 an integer, contains a cycle with a chord on at least 2q+1 points (Lemma B). So if a dense graph F hangs from a tree, with all its points at one depth, or with its two sides at two consecutive depths, then we can close a cycle of length exactly 2n (Lemma C). The rest of the proof finds such an F.

- Section 7 (Structure Theorem) finds a dense graph H whose points hang from a tree at depths that differ by at most 1 along every edge of H. The tree itself may have depth of order log N, but the number of different depths at which points of H hang is bounded in terms of eps only.
- Section 8 (Closing Theorem) uses another random colouring to rehang most of H so that only two consecutive depths remain, or one.

Two ideas keep the condition on n linear in log N.

- *Attempts may fail.* The tree of Section 7 is grown in stages, about log N of them, and each stage uses up a random colour. We do not ask that all stages succeed. A stage is tried again with a new colour until it succeeds; an attempt that fails costs its colour and very little else. So it is enough that each attempt fails with probability at most 1/8, and no union over the stages is needed.
- *Stages are short.* A stage puts layers around its start set. If the layers are still growing after b_0 layers, where b_0 depends on eps only, we stop there and start the next stage from the last layer. So every chain of dependent random events has a length bounded in terms of eps.

Section 9 puts the parts together. Sections 10 and 11 treat Ramsey numbers.

## 2. Notation

Letters that are used in more than one section have one meaning, given in the table; a few local letters are explained where they occur. The letters in the last part of the table have the meaning given there only in the section named there; some of them (a, c, d, f, q) occur in other sections with another meaning, explained there. P(...) with an event in the brackets is a probability; P alone is the set P = X ∩ Y. In the same way N alone is a number and N(v) is a set of points. E(...) is an expectation. i and i' are always running integers, and u, v, w are always points.

| symbol | meaning |
|---|---|
| G, N, n, eps | the given graph, its number of points, half the length of the cycle, the given number with 0 < eps ≤ 1 |
| C, C', C'' | C = 10^11/eps^5, C' = 2·10^16/eps^6, and C'' = 1.024·10^14/eps^5 is the value of C for eps/4 (Section 10) |
| Λ | Λ = log N |
| N(v), N_F(v), deg_F(v) | neighbours of v; neighbours and degree of v in the graph F |
| F[U], F[U,U'] | subgraph of F on the point set U; bipartite subgraph of the edges of F between the disjoint sets U and U' |
| meet_F(U) | number of edges of F with at least one end in U |
| s | number of an attempt and of its colour, 1 ≤ s ≤ M |
| col, W_s, W_{<s}, W | first random colouring; the points of colour s; those with a colour smaller than s; all points with a colour |
| p_s | conditional probability of colour s, see 7.2 |
| good, bad | a point of a layer is good if the parents chosen in the present attempt connect it to the start set, see 4.2, 7.4; bad = not good |
| ξ | bound for the probability that a point has no possible parent; in Section 7, ξ = e^{-K} |
| G_1, rho, x | densest subgraph of G; its ratio (edges divided by points); the root |
| Fr_s, U_s | frozen points before attempt s; the other points of G_1 |
| A_1, Orig_s | the start set in attempt s; the original start set of its stage |
| A_b, B_b, j | layer b of the attempt; B_b = A_1 ∪ ... ∪ A_b; the index at which the layers stop growing |
| GROW, FEW, MANY | the three types of an attempt, see 7.3 |
| O, low, in(u), out(w), w* | outer points, edges between B_j and O, numbers of these edges at a point; the hub; see 7.3, 7.4 |
| Cand, Par, A' | candidates for the new start set; possible parents of them; the new start set |
| Suc | number of successful attempts |
| pi(v), lab(v), D_s | current parent and label of v; base depth before attempt s |
| Res | second random choice: a random set of density p |
| H, T_0, D, b(v) | result of the Structure Theorem: dense graph, tree, base depth, label with values in 1, ..., R_0 |
| H_1, sigma, H_2, Del | densest subgraph of H; its ratio; H_1 after peeling; the points peeled off |
| V_b, heavy(U), Q_i | points of H_2 with label b; points of H_2 with at least theta neighbours in U; the i-th relabelled set |
| t, X, Y, P, X_0, Y_0, Bd | stopping index; X = Q_t; Y = Q_{t+1}; P = X ∩ Y; X_0 = X \ Y; Y_0 = Y \ X; the boundary part of Y_0 |
| Z | third random choice, a colouring; Z(w) = 0 means "no colour" |
| P', X', Y' | the points without a colour of Z in P, X_0 and Y_0 \ Bd |
| T_1, F | the enlarged tree; the dense graph given to Lemma C (in definitions and in Section 5, F is any graph) |
| **Section 4** | τ: number of trials; y: a probability; Φ: a function of random indicators; g_i: bound for the influence of one of them; Ψ_i: conditional expectations; Var: variance; r: number of layers; Al(v): the points that may be the parent of v |
| **Lemma A** | m, c_i, a, ℓ: length of the cycle, its points, position of the chord, number of edges of the path; f, g, g_1, phi: colouring, its periods, f as a function on residues |
| **Lemma B** | q, d: an integer and the minimum degree; F', v', Π_1, Π_2: a smallest nonempty dense subgraph, its number of points, its parts; y_0...y_ω: longest path; I, I', α, β: neighbours of its ends; α', β', E_i, l_i, r_i, ν, Seg_i: ears, their ends, number of jumps, segments |
| **Lemma C** | Γ: a cycle with a chord, of length m; dep: depth; h: depth of (one side of) F; z, ht: lowest common ancestor and height |
| **Section 7.4** | Φ^good: number of points that may enter A'; Thick: set of thick points; Φ_0: number of counted thin points; ζ_1: its expectation; ζ_0: lower bound for ζ_1; Fail_s: 1 if attempt s fails, 0 otherwise (Section 7.5) |
| **Sections 10, 11** | k: number of colours; λ: a colour; Blk_i, Blk'\_i: blocks of points; c: a constant; Bad_Γ: the event that the cycle Γ has one colour |

**The constants.** All of them depend on eps and N only.

| constant | value | role |
|---|---|---|
| gamma | eps/(4(1+eps)) | share of the edges that may be lost in Section 7 |
| p | gamma/16 | density of col and of Res |
| eta | gamma/8 | growth rate of the layers; shares of lost edges |
| delta | eps/20 | density of Z; shares of lost edges in Section 8 |
| M | ⌈5Λ⌉ | number of colours of col and of attempts |
| b_0 | ⌈(2/eta) log(64/eta^2)⌉ | largest number of layers in a stage |
| K | log(256 b_0) | so e^{-K} = 1/(256 b_0) |
| K_1 | log 64 < 4.16 | border between thick and thin points |
| kappa | K/p | layer thresholds, part for col |
| mu | 2Λ/p | layer thresholds, part for Res |
| thr | M kappa + b_0 mu | the largest layer threshold |
| R_0 | b_0 + 1 | largest label of points of H |
| J | R_0 + 2⌈1/delta⌉ + 1 | number of colours of Z |
| theta | 3JΛ/delta | threshold in Section 8 |

So b_0, K, K_1, R_0 and J do not depend on N, while M, mu, thr and theta are of order log N.

A *cycle with a chord* is a cycle together with one edge that joins two points of the cycle that are not consecutive on it. Its length is the length of the cycle.

## 3. Constants, and what each part hands to the next

### 3.1 The numbers

Assume 0 < eps ≤ 1, e(G) > (1+eps) n N, and n ≥ CΛ with C = 10^11/eps^5. As 1 + eps ≤ 2,

gamma ≥ eps/8,  p ≥ eps/128,  eta ≥ eps/64,  and  gamma ≤ 1/8,  p ≤ 1/128,  eta ≤ 1/64,  delta ≤ 1/20.

*N is large.* G has an edge, so N ≥ 2. As e(G) ≤ N(N-1)/2, we have n < N/2. So N > 2CΛ ≥ 2C log 2 > 1.38·10^11, and therefore Λ > 25. Hence 5Λ ≤ M ≤ 5Λ + 1 ≤ 6Λ.

*Sizes.* We use that eps(1 + log(1/eps)) ≤ 1, since 1 + log y ≤ y for y ≥ 1.

- log(64/eta^2) ≤ log(2^18) + 2 log(1/eps) ≤ 12.48 + 2 log(1/eps) ≤ 12.48/eps. So b_0 ≤ (128/eps)(12.48/eps) + 1 ≤ 1600/eps^2.
- K ≤ log 256 + log 1600 + 2 log(1/eps) ≤ 13 + 2 log(1/eps) ≤ 13/eps.
- J ≤ 1600/eps^2 + 1 + 2(20/eps + 1) + 1 ≤ 1650/eps^2.
- thr = (MK + 2b_0Λ)/p ≤ (128/eps)(78 + 3200)Λ/eps^2 < 420000 Λ/eps^3.
- theta = 60JΛ/eps ≤ 99000 Λ/eps^3.

The conditions used below are:

- (K1) pn ≥ 9Λ and delta n ≥ 9Λ.
- (K2) 32 thr ≤ eta^2 n. In particular thr ≤ eta n.
- (K3) M/2 + 1 ≤ eta n.
- (K4) p eta n ≥ 5120 K_1^2 M.
- (K5) p eta^2 n ≥ 32 K_1 M.
- (K6) theta ≤ eps n/100.
- (K7) M b_0/2 + J ≤ n. In particular J ≤ N.
- (K8) (1+eps)(1-gamma) = 1 + 3eps/4, and 8p + 4eta = gamma.
- (K9) (1+eta)^{b_0 - 1} ≥ 8b_0/eta.
- (K10) 8 b_0 e^{-K} = 1/32.

*Proof.* Insert the bounds above. It is enough that n is at least

- 1152Λ/eps and 180Λ/eps for (K1);
- 32·64^2·420000 Λ/eps^5 < 5.6·10^10 Λ/eps^5 for (K2);
- 64·4Λ/eps for (K3), as M/2 + 1 ≤ 4Λ;
- 5120·17.4·6·128·64 Λ/eps^2 < 5·10^9 Λ/eps^2 for (K4), as K_1^2 < 17.4;
- 32·4.16·6·128·64^2 Λ/eps^3 < 5·10^8 Λ/eps^3 for (K5);
- 10^7 Λ/eps^4 for (K6);
- 3Λ·1600/eps^2 + 1650/eps^2 < 5000Λ/eps^2 for (K7).

All of these are at most CΛ. (K8) holds since (1+eps)gamma = eps/4 and 8p = 4eta = gamma/2. (K10) is the definition of K. For (K9) let l = log(64/eta^2), so l ≥ log(2^18) > 12.4. As log(1+eta) ≥ eta - eta^2/2 ≥ 0.99 eta, the logarithm of the left side is at least (2l/eta - 1)·0.99 eta ≥ 1.98 l - 0.02 ≥ 1.9 l. On the right side b_0 ≤ 2l/eta + 1 ≤ 2.1 l/eta, so 8b_0/eta ≤ 16.8 l/eta^2, and the logarithm of this is l + log(16.8 l/64) ≤ l + 0.27 l. ∎

The largest demand is (K2). We have not tried to find the best constants. The proof gives C(eps) of order (1/eps^4) log(e/eps); we use the simpler and larger 10^11/eps^5.

### 3.2 The chain of the proof

1. **From G to the Structure Theorem.** Input: G and the inequalities of 3.1. Nothing else.
2. **From the Structure Theorem to the Closing Theorem.** The following is delivered as a list of fixed objects:
   - (S1) a nonempty subgraph H of G with e(H) > (1 + 3eps/4) n|H|;
   - (S2) one rooted tree T_0, a subgraph of G, with no point in H;
   - (S3) an integer D with 0 ≤ D ≤ M b_0/2, labels b(v) in {1, ..., R_0} for v in H, and for every v in H a neighbour pi(v) of v in G that lies in T_0 at depth exactly D + b(v) - 1;
   - (S4) |b(u) - b(v)| ≤ 1 for every edge uv of H.

   By (S3) and (K7), D + J ≤ n.
3. **From the Closing Theorem to Lemma C.** Delivered: a tree T_1 and a graph F in G, disjoint, with e(F) > n|F|, such that F hangs from T_1 at one depth or, with its two sides, at two consecutive depths, all at most n - 1.
4. **Lemma C** returns a cycle of length 2n.

**The three random choices.** They are made one after the other. Each is fixed before the next one is drawn, and each uses fresh randomness.

| order | choice | density | where it is used | fixed before it is drawn |
|---|---|---|---|---|
| 1 | col, colours 1, ..., M | p in all, p/M for each colour | 7.2–7.5: colour s gives parents in attempt s, if the attempt is of type GROW or MANY. The last attempt, of type FEW, takes no parents from col for its own layers; it uses only that few edges go to W_{<s} | G_1, x |
| 2 | Res, one random set | p | 7.6: parents in the last stage, so that each layer hangs at its exact depth | col, and with it the last attempt and its layers |
| 3 | Z, colours 1, ..., J | delta in all, delta/J for each colour | 8.5: colour i gives the points of T_1 at depth D + i | H, T_0, D, b, pi, and the sets Q_i and the index t made from them |

No object in the last column is chosen by looking at the random choice in its row.

Colour s of col has density only about p/M, which is of order 1/log N. We cannot hope that every point of the layers finds a parent of colour s; some points stay *bad*, and the Chain Lemma of 4.2 bounds their number. Res and Z are used only once, their colours have a density that depends on eps only, and with a threshold of order log N all points find a parent. So bad points occur only for col.

### 3.3 Passing to a densest subgraph, twice

A *densest subgraph* of a graph with an edge is a nonempty subgraph F for which e(F)/|F| is largest.

**Fact 5.** Let F be a densest subgraph, with ratio r_F = e(F)/|F|. For every set U of points of F:
(i) meet_F(U) ≥ r_F |U|;  (ii) e(F[U]) ≤ r_F |U|;  (iii) every degree in F is at least r_F;  (iv) the sum of deg_F(v) over v in U is at most 2 meet_F(U).

*Proof.* (ii) is the choice of F. It also gives e(F - U) ≤ r_F(|F| - |U|), which is (i); this also holds when U is everything. (iii) is (i) for one point. In (iv) each edge meeting U is counted at most twice. ∎

We use this step twice: G is replaced by G_1 in Section 7, and H by H_1 in Section 8. This is harmless.

- The number N, and with it Λ and every constant in 3.1, always refers to the original graph G. Smaller graphs have at most N points, and N enters only as an upper bound for numbers of points and in union bounds.
- The first step keeps the hypothesis, since the ratio of G_1 is at least e(G)/N > (1+eps)n. Every cycle in G_1 is a cycle in G.
- The second step keeps (S1)–(S4): the ratio does not go down; H_1 is a subgraph of H, so T_0 still misses it; labels and parents are inherited; and (S4) concerns fewer edges. The tree T_0 is not changed. Fact 5 for G_1 is not used after Section 7.

## 4. Tools from probability

### 4.1 Three estimates

Let Bin(τ,y) be the number of successes in τ independent trials with success probability y. We quote **Chernoff's bound**

P(Bin(τ,y) ≥ 2τy) ≤ e^{-τy/3},

and we use Markov's and Chebyshev's inequalities. Further,

(4.1)  P(Bin(τ,y) ≥ τ/4) ≤ 2^τ y^{τ/4} = (16y)^{τ/4},

because some set of at least τ/4 trials consists of successes only: there are at most 2^τ sets of ⌈τ/4⌉ trials, and each of them consists of successes with probability y^{⌈τ/4⌉} ≤ y^{τ/4}. The same bound holds if the trials are independent with success probabilities at most y.

**Variance.** Let I_1, ..., I_τ be independent, each equal to 1 with probability y and to 0 otherwise, and let Φ be a function of them. Suppose that changing the value of I_i alone changes Φ by at most g_i. Then

(4.2)  Var(Φ) ≤ y (g_1^2 + ... + g_τ^2).

*Proof.* Let Ψ_i be the conditional expectation of Φ given I_1, ..., I_i. So Ψ_0 = E(Φ) and Ψ_τ = Φ. The difference Ψ_i - Ψ_{i-1} equals (I_i - y) times the difference of the conditional expectations for I_i = 1 and I_i = 0, which is a number of absolute value at most g_i determined by I_1, ..., I_{i-1}. So its conditional expectation given I_1, ..., I_{i-1} is 0, and that of its square is at most y(1-y)g_i^2. By the first fact the products of two different differences have expectation 0. So Var(Φ) is the sum of the expectations of the squares. ∎

### 4.2 The Chain Lemma

**Setting.** Let A_1, ..., A_r be disjoint finite sets of points and B_b = A_1 ∪ ... ∪ A_b. Each point of B_r is *marked* or not, independently of the other points; the probabilities may differ from point to point. For every v in A_b with 2 ≤ b ≤ r let Al(v) be a set of points of B_{b-1}. (In Section 7 these are the neighbours of v that may become its parent.) We define good points layer by layer:

- every point of A_1 is good;
- a point v of A_b, b ≥ 2, is good if Al(v) contains a point that is both marked and good.

The other points are *bad*. The mark of v itself plays no role for v. By induction on b:

(4.3)  for v in A_b, whether v is good is determined by the marks of the points of B_{b-1}.

**Chain Lemma.** Let ξ ≥ 0 be such that for every v in A_2 ∪ ... ∪ A_r the probability that Al(v) contains no marked point is at most ξ.
(i) Every v in A_b, 1 ≤ b ≤ r, is bad with probability at most (b-1)ξ.
(ii) (Relative form.) Let U be any set of points of B_r. Then
P(U contains a marked point, but no marked good point) ≤ (r-1)ξ · P(U contains a marked point).

In (ii) nothing is assumed about the size of U. This is needed for points outside the layers, which may have very few neighbours in B_r.

*Proof.* Order the points of B_r by **decreasing** layer: the points of A_r come first, then those of A_{r-1}, and so on, with a fixed order inside each layer. Let U ⊆ B_r. If U contains a marked point, let first(U) be the first marked point of U in this order.

Let w be in U ∩ A_b. The event first(U) = w says that w is marked and that the points of U before w are not marked. So it is determined by marks of points in the layers b, b+1, ..., r. By (4.3) the event "w is bad" is determined by the marks of the points of B_{b-1}. These are two disjoint sets of independent marks, so the two events are independent. If U contains a marked point but no marked good point, then first(U) is bad. Hence

(4.4)  P(U contains a marked point, but no marked good point) ≤ the sum over w in U of P(first(U) = w and w is bad)
 = the sum over w in U of P(first(U) = w) P(w is bad) ≤ max_{w in U} P(w is bad) · P(U contains a marked point).

(i) Induction on b; b = 1 is clear. Let v be in A_b with b ≥ 2, and U = Al(v) ⊆ B_{b-1}. If v is bad, then either U contains no marked point, or it contains one but no marked good one. By (4.4) and the induction hypothesis the probability is at most ξ + (b-2)ξ. (ii) This is (4.4) together with (i). ∎

**The order is essential for this proof.** We look at one single point, first(U), and it is found by looking only at marks that say nothing about the question whether it is good. With increasing layers this is false. Example: let A_1 = {u}, A_2 = {w}, Al(w) = {u}, U = {u,w}, and let each point be marked with probability y, 0 < y < 1. In increasing order, first(U) = w means that u is not marked, and then w is bad with certainty, while P(w is bad) = 1-y < 1. In decreasing order first(U) = w only means that w is marked, and w is bad with probability 1-y as it should be.

## 5. Cycles with a chord

### 5.1 Paths of prescribed length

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

### 5.2 A long cycle with a chord

**Proposition 6.** Let F be a 2-connected graph with minimum degree at least d, where d ≥ 3. Then F contains a cycle with a chord of length at least min(|F|, 2d).

**Lemma B.** Let q ≥ 2 be an integer, and let F be a nonempty graph with e(F) > q(|F|-1). Then F contains a cycle with a chord of length at least 2q+1.

*Proof of Lemma B from Proposition 6.* Let F' be a subgraph of F with the fewest points among the nonempty subgraphs with e(F') > q(|F'|-1), and v' = |F'|. A graph with one point has no edges, so v' ≥ 2.
(i) q(v'-1) < e(F') ≤ v'(v'-1)/2, so v' ≥ 2q+1 ≥ 5.
(ii) If a point has degree at most q, deleting it leaves more than q(v'-2) edges on v'-1 ≥ 1 points, a contradiction. So all degrees are at least q+1 ≥ 3.
(iii) F' is 2-connected. Otherwise F' is the union of two nonempty subgraphs Π_1 and Π_2 with fewer points each and with at most one common point, and without common edges. Then (|Π_1|-1) + (|Π_2|-1) ≤ v'-1 and e(Π_1) + e(Π_2) = e(F') > q(v'-1), so e(Π_i) > q(|Π_i|-1) for i = 1 or i = 2, a contradiction.
Let d be the minimum degree of F', so d ≥ q+1. Proposition 6 gives a cycle with a chord of length at least min(v', 2d) ≥ 2q+1. ∎

*Proof of Proposition 6.* Let y_0 y_1 ... y_ω be a longest path in F. All neighbours of y_0 and of y_ω lie on it. Let I = {i : y_0y_i is an edge} and I' = {i : y_iy_ω is an edge}. So |I| ≥ d and |I'| ≥ d.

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

## 6. Closing a cycle of length exactly 2n

Let T_1 be a rooted tree that is a subgraph of G, and dep(w) the depth of w in T_1; the root has depth 0. We say that a point v of G outside T_1 *hangs at depth h* if v has a neighbour in G that lies in T_1 at depth h - 1.

**Lemma C.** Let n ≥ 3. Let T_1 be a rooted tree in G and F a nonempty subgraph of G with no point in T_1, with e(F) > (n-1)(|F|-1). Suppose that one of the following holds.
(a) All points of F hang at one depth h, with 1 ≤ h ≤ n-1.
(b) F is bipartite with sides F_0 and F_1, all points of F_0 hang at depth h, and all points of F_1 hang at depth h+1, with 1 ≤ h and h+1 ≤ n-1.
Then G contains a cycle of length 2n.

*Proof.* Join every point of F to one neighbour in T_1 at the depth given by the hypothesis. The points of F become leaves of a larger tree; dep(v) is h or h+1 for v in F. For two different points u, v of F let z be their lowest common ancestor. It lies in T_1. The tree paths from u and from v to z meet only in z, and their inner points are in T_1. So a path in F from u to v with ℓ edges, together with the two tree paths, is a cycle of length ℓ + (dep(u) - dep(z)) + (dep(v) - dep(z)).

By Lemma B with q = n-1 ≥ 2, F contains a cycle with a chord, Γ, of length m ≥ 2n-1. Let z be the lowest common ancestor of all points of Γ. The points of Γ lie in at least two branches at z (a branch consists of all points below one child of z). Two points in different branches have z as their lowest common ancestor. Colour the points of Γ in one of these branches red and the other points of Γ blue. Both colours are used.

*Case (a).* Let ht = h - dep(z), so 1 ≤ ht ≤ n-1. Let ℓ = 2n - 2ht. Then 2 ≤ ℓ ≤ 2n-2 ≤ m-1. If Lemma A gives a path in Γ with ℓ edges, one red and one blue end, then it closes to a cycle of length ℓ + 2ht = 2n.

Otherwise we are in the exceptional case: Γ is bipartite, and its sides are the red and the blue points. There are m/2 ≥ 2 red points. Let z' be their lowest common ancestor. All red points lie in one branch at z, so z' is strictly below z, and ht' = h - dep(z') satisfies 1 ≤ ht' < ht. The red points lie in at least two branches at z'. Colour Γ anew: the red points in one branch at z' are green, all other points of Γ are white. The green points are a nonempty proper subset of one side of Γ, so this is not the partition of Γ into its sides. Let ℓ' = 2n - 2ht'. Again 2 ≤ ℓ' ≤ 2n-2 ≤ m-1. By Lemma A there is a path in Γ with ℓ' edges from a green point to a white one. As ℓ' is even, both ends are on the same side of Γ, so the white end was red, and it lies in another branch at z'. The path closes to a cycle of length ℓ' + 2ht' = 2n.

*Case (b).* Γ has at least two points in F_0. Both are at depth h, so their common ancestors have depth at most h-1, and dep(z) ≤ h-1. Let ht = h - dep(z), so 1 ≤ ht ≤ h ≤ n-2. Let ℓ = 2n - 2ht - 1. This is odd, and 3 ≤ ℓ ≤ 2n-3 ≤ m-1. Lemma A gives a path in Γ with ℓ edges, one red and one blue end; for odd ℓ there is no exception. As ℓ is odd, one end is in F_0 and the other in F_1. They are ht and ht + 1 levels below z. The path closes to a cycle of length ℓ + ht + (ht+1) = 2n. ∎

## 7. The Structure Theorem

**Theorem 7.** Let 0 < eps ≤ 1, let G have N points and e(G) > (1+eps) n N, and let n ≥ CΛ with C = 10^11/eps^5. Then there are H, T_0, D, labels b(v) and parents pi(v) with the properties (S1)–(S4) of 3.2.

**Idea.** We grow a tree from a root in stages. A stage starts with a set of points that all hang at one depth, and puts layers around it. If the layers stop growing early and only few edges leave them, they contain the dense graph H, and this stage is the last one. Otherwise we find a start set for the next stage that is at least twice as large. For this we use one random colour. If the colour turns out to be bad, we throw away what it gave and try the same stage again with the next colour. In an attempt that is not the last one, a point of a layer only needs a parent somewhere in the earlier layers; its depth is not prescribed. Only in the last stage must every point hang exactly one step below the layer before its own. There we use a second random set, Res, which is dense because it serves this one stage only.

### 7.1 Densest subgraph

Let G_1 be a densest subgraph of G and rho = e(G_1)/|G_1|. So rho ≥ e(G)/N > (1+eps)n. We use Fact 5 for G_1. In this section all neighbours, degrees and edges are in G_1, and we write deg and meet for deg_{G_1} and meet_{G_1}. Fix a point x of G_1, the root, and an order of the points of G_1; "first" refers to this order.

### 7.2 The colouring col

Each point of G_1 independently gets the colour s with probability p/M, for each s = 1, ..., M, and no colour with probability 1 - p. The *history before attempt s* tells for every point whether it is in W_{<s}, and if so its colour.

**Fresh colours.** Given the history before attempt s, the points outside W_{<s} have colour s independently of each other, each with probability

p_s = (p/M) / (1 - (s-1)p/M),  and  p/M ≤ p_s ≤ 2p/M ≤ 1/1000.

This is conditioning in a product space, together with p ≤ 1/128 and M ≥ 125. In the same way, given this history, each point outside W_{<s} has one of the colours s, ..., M with probability at most p, independently of the others: with y = (M-s+1)p/M ≤ p this probability is y/(1-p+y) ≤ p.

**Event (W).** |N(v) ∩ W| ≤ 2p deg(v) for all points v of G_1. By the Chernoff bound, deg(v) ≥ rho > n and (K1), it fails with probability at most N e^{-pn/3} ≤ N^{-2}. We never condition on (W). By Fact 5 (iv), if (W) holds, then for every set U

(7.1)  the number of edges with one end in U and the other in W is at most 2p · 2 meet(U) = 4p meet(U).

### 7.3 Attempts, layers and types

**State before attempt s.** There are

- the set Fr_s of *frozen* points, which are x, the points of W_{<s}, and at most one *hub* for each earlier successful attempt; and the set U_s of all other points of G_1;
- an integer D_s ≥ 0;
- a set Orig_s, the *original start set* of the present stage, and the *start set* A_1 = Orig_s \ W_{<s}, with A_1 ⊆ U_s. Each v in A_1 has a parent pi(v), which is a neighbour of v in Fr_s with label lab(pi(v)) = D_s, and lab(v) = D_s + 1.

All of this is determined by the history before attempt s. For s = 1: Fr_1 = {x}, D_1 = 0, lab(x) = 0, Orig_1 = A_1 = N(x), and pi(v) = x for v in N(x). Here |N(x)| ≥ rho > n.

We call attempt s *regular* if |A_1| ≥ (3/4)|Orig_s|. If it is not regular, the process stops.

**Layers.** Let B_1 = A_1. For b ≥ 1, let A_{b+1} be the set of all points of U_s \ B_b with at least M kappa + b mu neighbours in B_b, and B_{b+1} = B_b ∪ A_{b+1}. We need these sets only for b ≤ b_0.

- (L1) For 2 ≤ b ≤ b_0 + 1, every v in A_b has at least M kappa neighbours in B_{b-1}, and at least mu neighbours in A_{b-1}. Indeed it has at least M kappa + (b-1)mu neighbours in B_{b-1}. For b = 2 we have B_1 = A_1. For b ≥ 3 it has fewer than M kappa + (b-2)mu neighbours in B_{b-2}, since it was not taken into A_{b-1}.
- (L2) For 3 ≤ b ≤ b_0 + 1, every v in A_b has fewer than M kappa + (b-2)mu ≤ thr neighbours in B_{b-2}.

**Types.** If |B_{b+1}| > (1+eta)|B_b| for all b = 1, ..., b_0, the attempt is of type GROW. Then

(7.2)  |A_{b_0+1}| > eta|B_{b_0}| ≥ eta(1+eta)^{b_0-1}|A_1|.

Otherwise let j ≤ b_0 be the least index with |B_{j+1}| ≤ (1+eta)|B_j|. So

(7.3)  |B_j| ≥ (1+eta)^{j-1}|A_1|.

Let O be the set of points of U_s \ B_{j+1} with a neighbour in B_j. For w in B_j let out(w) = |N(w) ∩ O|, and for u in O let in(u) = |N(u) ∩ B_j| ≥ 1. As u is not in A_{j+1},

(7.4)  in(u) < M kappa + j mu ≤ thr for all u in O.

Let low be the number of edges between B_j and O. So low is the sum of out(w) over B_j and the sum of in(u) over O. The attempt is of type FEW if low ≤ eta n|B_j|, and of type MANY otherwise. For type GROW, the sets O, the number low and hubs are not defined.

The layers and the type are determined by the history before attempt s. If the type is FEW, the process stops, and we go on in 7.6. For the types GROW and MANY we now look at colour s.

### 7.4 Types GROW and MANY: the search for a new start set

**Good points and parents.** For type GROW let Par = B_{b_0} and Cand = A_{b_0+1}. For type MANY let Par = B_j and Cand = O. We use 4.2 with the layers in Par, that is, with r = b_0 or r = j; a point is marked if it has colour s; and Al(v) = N(v) ∩ B_{b-1} for v in A_b, b ≥ 2. So the points of A_1 are good, and v in A_b with b ≥ 2 is good if it has a good neighbour of colour s in B_{b-1}. For b = 2, ..., r in this order let every good v in A_b get as parent pi(v) its first good neighbour of colour s in B_{b-1}, and lab(v) = lab(pi(v)) + 1. An older parent and label of v are overwritten. By induction on b,

(7.5)  D_s + 1 ≤ lab(v) ≤ D_s + b for all good v in A_b, 1 ≤ b ≤ r.

A bad point gets no new parent, and in this attempt nobody chooses it as a parent.

**The rule for A'.**

- *With a hub* (only for type MANY). Suppose out(w) ≥ 4|B_j| for some w in B_j. Let w* be the first such w; it is determined by the history before attempt s. If w* is good, let A' = (N(w*) ∩ O) \ W_s, and pi(v) = w* for all v in A'. If w* is bad, let A' be empty.
- *Without a hub* (type GROW, and type MANY if out(w) < 4|B_j| for all w in B_j). Let every point of Cand \ W_s that has a good neighbour of colour s in Par choose the first such neighbour. Let Φ^good be the number of these points. The labels of the chosen points are among the r numbers D_s + 1, ..., D_s + r. Let A' be a largest set of points of Cand \ W_s whose chosen points have one and the same label (among several, the one with the smallest label), and let pi(u) be the chosen point for u in A'. So |A'| ≥ Φ^good/r.

The attempt *succeeds* if |A'| ≥ 2|A_1|, and *fails* otherwise.

*After a success* the new parents and labels are kept. D_{s+1} is the common label of the parents of the points of A', and lab(v) = D_{s+1} + 1 for v in A'. Let Orig_{s+1} = A', and let Fr_{s+1} consist of Fr_s, W_s and the hub, if there is one. A' is disjoint from W_s, and it is disjoint from Par, which contains the hub; so A' ⊆ U_{s+1}. All parents of points of A' have colour s or are the hub, so they are in Fr_{s+1}. By (7.5)

(7.6)  D_{s+1} ≤ D_s + b_0.

*After a failure* all parents and labels given in this attempt are deleted, and the former ones are valid again. Let D_{s+1} = D_s, Orig_{s+1} = Orig_s, Fr_{s+1} = Fr_s ∪ W_s. The start set loses only its points of colour s.

In both cases the state before attempt s+1 is as described in 7.3, and it is determined by the history before attempt s+1.

**Claim I.** Given any history before attempt s for which attempt s is reached, is regular and is of type GROW or MANY, it fails with probability at most 1/8.

*Proof.* All probabilities are conditional on this history. By (L1), for v in A_b with 2 ≤ b ≤ b_0 + 1 the probability that N(v) ∩ B_{b-1} contains no point of colour s is at most (1-p_s)^{M kappa} ≤ (1-p/M)^{M kappa} ≤ e^{-p kappa} = e^{-K}. So the Chain Lemma holds with ξ = e^{-K} and r ≤ b_0:

(7.7)  each point of Par is bad with probability at most b_0 e^{-K};

(7.8)  for every u in Cand, the probability that u has a neighbour of colour s in Par, but no good one, is at most b_0 e^{-K} times the probability that u has a neighbour of colour s in Par.

For type GROW we use the Chain Lemma also with r = b_0 + 1: a point v of A_{b_0+1} has no good neighbour of colour s in Par with probability at most b_0 e^{-K}. By (K10), b_0 e^{-K} = 1/256.

**(a) GROW.** By Markov's inequality, at least a quarter of the points of A_{b_0+1} have no good neighbour of colour s in Par with probability at most 4b_0e^{-K} = 1/64, and at least half of them have colour s with probability at most 2p_s ≤ 1/500. If neither happens, Φ^good ≥ |A_{b_0+1}|/4, and by (7.2) and (K9)

|A'| ≥ |A_{b_0+1}|/(4b_0) ≥ (eta/(4b_0))(1+eta)^{b_0-1}|A_1| ≥ 2|A_1|.

**(b) MANY with a hub.** The point w* is bad with probability at most 1/256 by (7.7). At least half of the out(w*) points of N(w*) ∩ O have colour s with probability at most 2p_s ≤ 1/500. If neither happens, |A'| ≥ out(w*)/2 ≥ 2|B_j| ≥ 2|A_1|. The colour of w* does not matter.

**(c) MANY without a hub.** We show that with probability at least 7/8

(7.9)  Φ^good ≥ (2/eta)|B_j|.

This is enough: by (7.3) and Bernoulli's inequality (1/eta)(1+eta)^{j-1} ≥ 1/eta + (j-1) ≥ j, so |A'| ≥ Φ^good/j ≥ (2/eta)(1+eta)^{j-1}|A_1|/j ≥ 2|A_1|. So the loss by the factor j is paid for by the growth of the layers.

Call u in O *thick* if p_s in(u) ≥ K_1, and *thin* otherwise.

*(c1) At least low/2 low edges end in thick points.* Let Thick be the set of thick points. By (7.4), low > eta n|B_j| and (K2), |Thick| ≥ low/(2 thr) ≥ eta n|B_j|/(2 thr) ≥ (16/eta)|B_j|. We bound three numbers with Markov's inequality.

- *No neighbour of colour s.* A given thick point has no neighbour of colour s in B_j with probability at most (1-p_s)^{in(u)} ≤ e^{-K_1} = 1/64. So there are at least |Thick|/4 such points with probability at most 1/16.
- *Only bad ones.* By (7.8) a given thick point has a neighbour of colour s in B_j, but no good one, with probability at most 1/256. So there are at least |Thick|/8 such points with probability at most 1/32.
- *Own colour.* At least |Thick|/2 thick points have colour s with probability at most 2p_s ≤ 1/500.

If none of the three happens, Φ^good ≥ (1 - 1/4 - 1/8 - 1/2)|Thick| = |Thick|/8 ≥ (2/eta)|B_j|. The three probabilities have sum at most 1/8.

*(c2) Fewer than low/2 low edges end in thick points.* Then more than low/2 low edges end in thin points. Let Φ_0 be the number of thin points outside W_s that have a neighbour of colour s in B_j, good or bad. A thin u is counted with probability (1-p_s)(1 - (1-p_s)^{in(u)}), since u is not in B_j. Let y = p_s in(u) < K_1. The function 1 - e^{-y} is concave, so 1 - (1-p_s)^{in(u)} ≥ 1 - e^{-y} ≥ y(1-e^{-K_1})/K_1 = (63/64) y/K_1. So u is counted with probability at least y/(2K_1), and the expectation ζ_1 of Φ_0 satisfies

ζ_1 ≥ the sum of p_s in(u)/(2K_1) over thin u ≥ p_s low/(4K_1) =: ζ_0.

Φ_0 is a function of the independent indicators "w has colour s" for w in B_j and for thin w. Changing the indicator of w in B_j changes Φ_0 by at most out(w) < 4|B_j|; changing that of a thin w changes it by at most 1. (This is why we estimate the variance of Φ_0 and not that of Φ^good: one point of B_j can decide whether many others are good.) By (4.2), and as |O| ≤ low ≤ |B_j| low,

Var(Φ_0) ≤ p_s( the sum of out(w)^2 over B_j + |O| ) ≤ p_s(4|B_j| low + |B_j| low) = 5p_s|B_j| low.

By Chebyshev's inequality, low > eta n|B_j|, p_s ≥ p/M and (K4),

P(Φ_0 ≤ ζ_1/2) ≤ 4 Var(Φ_0)/ζ_1^2 ≤ 20 p_s|B_j| low/ζ_0^2 = 320 K_1^2|B_j|/(p_s low) ≤ 320 K_1^2 M/(p eta n) ≤ 1/16.

Of the points counted by Φ_0, some may have only bad neighbours of colour s in B_j. For a thin u its own colour is independent of the colours in B_j. So by (7.8) the expected number of these points is at most ζ_1/256, and it is at least ζ_1/4 with probability at most 1/64. If neither exception occurs, by (K5)

Φ^good ≥ ζ_1/2 - ζ_1/4 ≥ ζ_0/4 = p_s low/(16K_1) ≥ p eta n|B_j|/(16K_1 M) ≥ (2/eta)|B_j|.

The two probabilities have sum less than 1/8. ∎

### 7.5 The colouring is fixed; the depth

**Event (Sh), "no start set shrinks much".** For every s such that a stage begins with attempt s (that is, s = 1, or attempt s-1 is successful), fewer than |Orig_s|/4 points of Orig_s have one of the colours s, ..., M.

*It fails with probability at most M N^{-3}.* Fix s. Whether a stage begins with attempt s, and its set Orig_s, are determined by the history before attempt s, and Orig_s is disjoint from W_{<s}. We have |Orig_s| ≥ n, since |Orig_1| > n, and since after a success |A'| ≥ 2|A_1| ≥ 2·(3/4)|Orig_{s-1}| ≥ |Orig_{s-1}|. Given this history, by 7.2 and (4.1) at least |Orig_s|/4 points of Orig_s have one of the colours s, ..., M with probability at most (16p)^{|Orig_s|/4} ≤ 8^{-n/4} ≤ e^{-n/2} ≤ N^{-3}, as p ≤ 1/128 and n ≥ 6Λ. Now sum over s ≤ M. We never condition on (Sh).

If (Sh) holds, every attempt that is reached is regular.

**Event (Fa), "few failures".** Let Fail_s = 1 if attempt s is reached, is regular, is of type GROW or MANY, and fails; let Fail_s = 0 otherwise. By Claim I the expectation of Fail_s is at most 1/8. So the expected number of failures is at most M/8, and by Markov's inequality at least M/2 of the numbers Fail_1, ..., Fail_M are 1 with probability at most 1/4. (Fa) is the event that fewer than M/2 of them are 1.

The probability that (W), (Sh) or (Fa) fails is at most N^{-2} + M N^{-3} + 1/4 < 1. **We fix an outcome of col for which all three hold.**

**Successes.** Let Suc be the number of successful attempts. By (Sh) each of them makes the original start set larger by a factor of at least 2·(3/4) = 3/2. The first one has more than n ≥ 1 points and the last one at most N. So (3/2)^{Suc} ≤ N, and Suc ≤ Λ/log(3/2) < 2.47Λ < M/2.

**The last attempt.** By (Fa) there are fewer than M/2 failures. So fewer than M attempts are of type GROW or MANY, and none is stopped for not being regular. Hence some attempt s ≤ M is of type FEW. From now on let s be the number of this attempt, and let Fr_s, U_s, D_s, the layers A_b, B_b, and j ≤ b_0 belong to it. Everything defined so far is now a fixed object. The points with colours s, ..., M play no special role any more; they may lie in H.

**The depth bound.** D changes only in successful attempts. By (7.6) and D_1 = 0,

(7.10)  D_s ≤ b_0 Suc ≤ M b_0/2.

### 7.6 Type FEW: low ≤ eta n |B_j|. The last stage.

There are meet(B_j) edges meeting B_j. By (7.1), at most 4p meet(B_j) of them have their other end in W_{<s}. At most (Suc + 1)|B_j| ≤ (M/2 + 1)|B_j| have an end that is x or a hub. Every other one has both ends in U_s, so it lies in G_1[B_{j+1}] or is low. By Fact 5 (i) and (K3), and since n < rho,

e(G_1[B_{j+1}]) ≥ (1-4p) rho|B_j| - (M/2+1)|B_j| - low ≥ (1 - 4p - 2eta) rho|B_j| ≥ (1 - 4p - 3eta) rho|B_{j+1}|.

In the last step |B_j| ≥ |B_{j+1}|/(1+eta) ≥ (1-eta)|B_{j+1}|.

**Now draw Res.** Every point of G_1 is put into the random set Res with probability p, independently of the other points. We need two events.

- *(Res1)* Every point of A_b, 2 ≤ b ≤ j+1, has a neighbour in A_{b-1} ∩ Res. By (L1) a given point has none with probability at most (1-p)^{mu} ≤ e^{-p mu} = N^{-2}. So (Res1) fails with probability at most 1/N.
- *(Res2)* At most 4p rho|B_{j+1}| edges of G_1[B_{j+1}] have an end in Res. The expected number is at most 2p e(G_1[B_{j+1}]) ≤ 2p rho|B_{j+1}| by Fact 5 (ii). By Markov's inequality (Res2) fails with probability at most 1/2.

As 1/N + 1/2 < 1, **we fix an outcome of Res for which both hold.**

*Parents.* For b = 2, ..., j+1 let every v in A_b get as parent pi(v) its first neighbour in A_{b-1} ∩ Res, and lab(v) = D_s + b. An older parent and label of v are overwritten. The points of A_1 keep parent and label.

*The graph H.* Let H have as points the points of B_{j+1} \ Res, and all edges of G_1 between these points, except the edges between A_b and A_{b'} with |b-b'| ≥ 2. By (L2), counting at the end in the later layer, there are at most thr|B_{j+1}| ≤ eta rho|B_{j+1}| such exceptional edges, by (K2). With (Res2),

e(H) ≥ (1 - 4p - 3eta - 4p - eta) rho|B_{j+1}| = (1 - 8p - 4eta) rho|B_{j+1}| = (1-gamma) rho|B_{j+1}|
 > (1-gamma)(1+eps) n|B_{j+1}| ≥ (1 + 3eps/4) n|H|,

by (K8). In particular H is not empty. Let D = D_s and b(v) = b for v in H ∩ A_b. Then 1 ≤ b(v) ≤ j+1 ≤ b_0 + 1 = R_0, and 0 ≤ D ≤ M b_0/2 by (7.10). This gives (S1) and (S4).

### 7.7 The tree

We now look only at the parents and labels that were kept, that is, those given in successful attempts and in the last stage, and at the start.

**Claim II.** Whenever a point v gets a parent w, then at that moment w = x, or w has a parent already; lab(v) = lab(w) + 1; and the parent and the label of w are never changed afterwards.

*Proof.* The point x never gets a parent. For the first start set the claim is clear. Let v get its parent w in a successful attempt s'. Then w is a *good* point of Par, and it has colour s' or is the hub. The point w has a parent: if w is in A_1, from before, and if w is in A_b with b ≥ 2, because it is good and so got a parent in this attempt. It got this parent before v got w as parent, since the layers are treated in increasing order and the new start set after them. The labels fit by definition. In attempt s' the parent of w does not change again, because each point of Par gets at most one new parent there, and the new start set is disjoint from Par. After attempt s', w is in Fr_{s'+1}, and later attempts and the last stage change parents only for points outside this set. In the last stage the parents are points of A_{b-1} ∩ Res with label D_s + b - 1; they got their parent before (for b = 2 in an earlier attempt, or at the start), and this is not changed again. ∎

Bad points may carry a parent and a label from an earlier attempt. This does no harm, because a parent chosen in an attempt is always a good point of the same attempt.

Every point of H has a parent. So from every point of H we can go to the parent again and again. The label drops by exactly 1 each time, and the way ends at x with lab(x) = 0. Let T_0 consist of all points that are reached from points of H by going to the parent one or more times, with the edges from each such point other than x to its parent. Every point except x has one parent and labels decrease strictly, so T_0 is a tree with root x, it is a subgraph of G, and the depth of a point in T_0 is its label.

The points of T_0 are of three kinds: points of B_{j+1} ∩ Res, the parents of points of A_1, and the ancestors of the latter. The parents of points of A_1 are in Fr_s. A point w ≠ x that is a parent of some point since the start or since a successful attempt s' got its own parent u in s' or before. If it got u at the start or in an earlier attempt, u is in Fr_{s'}; if in s', u has colour s' or is the hub. So u is in Fr_{s'+1} ⊆ Fr_s. Hence the second and third kind are in Fr_s. H lies in U_s \ Res and contains none of these points. This is (S2). For v in H ∩ A_b we have lab(v) = D_s + b, so pi(v) is in T_0 at depth D + b(v) - 1. This is (S3), and Theorem 7 is proved. ∎

## 8. The Closing Theorem

**Theorem 8.** In the setting of 3.1, let H, T_0, D, b, pi be fixed objects with (S1)–(S4), and let D + J ≤ n hold. Then there are a rooted tree T_1 in G, with T_0 contained in T_1, an integer t with R_0 + 1 ≤ t ≤ J - 2, and a nonempty subgraph F of H without points in T_1 such that e(F) > n|F| and one of the following holds.
(a) All points of F hang from T_1 at depth D + t.
(b) F is bipartite, the points of one side hang from T_1 at depth D + t, and those of the other side at depth D + t + 1.

We construct H_1, H_2, the sets Q_i and the index t first. These depend only on H, b and the constants. The colouring Z is drawn after that, in 8.5.

### 8.1 Densest subgraph

Let H_1 be a densest subgraph of H, with ratio sigma = e(H_1)/|H_1| > (1+3eps/4)n. By 3.3, H_1 with the same T_0, D, b, pi still satisfies (S1)–(S4).

### 8.2 Peeling

For a set U of points of H_1 and v in U with label b = b(v), call a neighbour u of v in H_1[U] *helpful for v in U* if

b(u) = b+1,  or u has at least theta neighbours with label b in H_1[U].

As long as the current set U contains a point v with fewer than theta helpful neighbours, delete one such point. Let H_2 = H_1[U] for the final set U, and let Del be the set of deleted points. Then every point v of H_2 has at least theta neighbours that are helpful for v in H_2.

**Claim III.** meet_{H_1}(Del) ≤ 3 theta|H_1|. Hence e(H_2) ≥ (sigma - 3theta)|H_1| > 0.

*Proof.* Count each edge that meets Del at the end that is deleted first. Let v be deleted from the current set U, and b = b(v). Fewer than theta of the neighbours of v in U are helpful for v. Let u be another one. Then b(u) ≠ b+1, so b(u) is b-1 or b by (S4), and u has fewer than theta neighbours with label b in U; v is one of these. Charge the edge vu to the pair (u,b). For a fixed pair (u,b), the number of neighbours of u with label b in the current set never increases. It is less than theta when the first charge is made, and every charge lowers it by 1. So each pair receives fewer than theta charges. For each u only b = b(u) and b = b(u)+1 are possible. So meet_{H_1}(Del) ≤ theta|Del| + 2theta|H_1| ≤ 3theta|H_1|. Finally sigma ≥ n > 3theta by (K6). ∎

### 8.3 New layers that return with period 2

From now on neighbours are in H_2 unless another graph is named. For a set U of points of H_2 let heavy(U) be the set of points of H_2 with at least theta neighbours in U. It grows with U, and heavy(∅) = ∅. Let V_b be the set of points of H_2 with label b; V_b = ∅ for b > R_0. Define

Q_0 = ∅,  Q_i = V_i ∪ heavy(Q_{i-1}) for i ≥ 1.

**Claim IV.** Q_i ⊆ Q_{i+2} for all i ≥ 1.

*Proof.* Induction on i. Let v be in V_i. Every neighbour u that is helpful for v in H_2 is in Q_{i+1}: either u is in V_{i+1}, or u is in heavy(V_i) ⊆ heavy(Q_i). There are at least theta such u, so v is in heavy(Q_{i+1}) ⊆ Q_{i+2}. This settles i = 1, since heavy(Q_0) = ∅. For i ≥ 2 let v be in heavy(Q_{i-1}). By induction Q_{i-1} ⊆ Q_{i+1}, so v is in heavy(Q_{i+1}) ⊆ Q_{i+2}. ∎

**Consequence.** v is in Q_{b(v)+2i} for all i ≥ 0. So for every i ≥ R_0, Q_i ∪ Q_{i+1} contains all points of H_2. For i > R_0 we have Q_i = heavy(Q_{i-1}).

### 8.4 The stopping index

For a set U of points of H_2 let vol(U) be the sum of the degrees in H_2 of its points. So 0 ≤ vol(U) ≤ 2e(H_2). Consider i = R_0+1, R_0+3, R_0+5, .... By Claim IV, vol(Q_i) does not decrease along this sequence. If it grew by more than 2 delta e(H_2) in each of the first ⌈1/delta⌉ steps, it would exceed 2e(H_2). So there is an index t = R_0 + 1 + 2i with 0 ≤ i ≤ ⌈1/delta⌉ - 1 and

(8.1)  vol(Q_{t+2}) - vol(Q_t) ≤ 2 delta e(H_2).

Here R_0 + 1 ≤ t ≤ R_0 + 2⌈1/delta⌉ - 1 = J - 2.

Let X = Q_t, Y = Q_{t+1}, P = X ∩ Y, X_0 = X \ Y, Y_0 = Y \ X. The sets P, X_0, Y_0 are a partition of the point set of H_2. Let Bd = Y_0 ∩ Q_{t+2}. As t > R_0, Q_{t+1} = heavy(Q_t) and Q_{t+2} = heavy(Q_{t+1}). So:

- a point of X_0 is not in heavy(X), so it has fewer than theta neighbours in X = P ∪ X_0;
- a point of Y_0 \ Bd is not in heavy(Y), so it has fewer than theta neighbours in Y = P ∪ Y_0;
- Bd ⊆ Q_{t+2} \ Q_t, so at most vol(Bd) ≤ 2 delta e(H_2) edges of H_2 meet Bd, by Claim IV and (8.1).

Call an edge of H_2 *useful* if it has no end in Bd and lies inside P or joins X_0 to Y_0. An edge that neither meets Bd nor is useful joins X_0 to X, or Y_0 \ Bd to Y. So there are at most theta(|X_0| + |Y_0|) ≤ theta|H_1| such edges.

### 8.5 The colouring Z and the larger tree

**Now draw Z.** H, T_0, D, b, pi have been fixed in Section 7, and H_1, H_2, all Q_i, t, X, Y, Bd have been determined from them. Each point w of H_1 independently gets Z(w) = i with probability delta/J, for each i = 1, ..., J, and no colour, written Z(w) = 0, with probability 1 - delta. In this section "coloured" refers to Z only; col and Res are not used any more.

**Event (Z1).** For every i with 2 ≤ i ≤ J, every point v of Q_i \ V_i has a neighbour w in Q_{i-1} with Z(w) = i-1. Such a v is in heavy(Q_{i-1}), so it has at least theta neighbours in Q_{i-1}. A given pair (i,v) fails with probability at most (1 - delta/J)^{theta} ≤ e^{-delta theta/J} = e^{-3Λ} = N^{-3}. There are at most JN ≤ N^2 pairs by (K7). So (Z1) fails with probability at most 1/N.

**Event (Z2).** Every v in H_1 has at most 2 delta deg_{H_1}(v) coloured neighbours in H_1. By Fact 5 (iii), deg_{H_1}(v) ≥ sigma ≥ n. By the Chernoff bound and (K1) this fails with probability at most N e^{-delta n/3} ≤ N^{-2}.

As 1/N + N^{-2} < 1, **we fix an outcome of Z for which both hold.**

*The tree T_1.* For i = 1, 2, ..., J in this order, place each point w in Q_i with Z(w) = i at depth D + i, as follows. If w is in V_i, let its parent be pi(w), which lies in T_0 at depth D + i - 1 by (S3). Otherwise i ≥ 2, since Q_1 = V_1, and by (Z1) w has a neighbour in Q_{i-1} of colour i-1. This neighbour has been placed at depth D + i - 1; make it the parent of w (the first one, if there are several). Each w has only one colour, so it is placed at most once. The placed points are in H, so they are not in T_0. Hence T_0 with all placed points is a tree T_1 in G, and every point of T_1 outside T_0 is coloured. A coloured point w with w not in Q_{Z(w)} is not placed; it belongs neither to T_1 nor to the graph F below.

*Hanging.* As t > R_0, the sets V_t and V_{t+1} are empty. So by (Z1) a point v of X has a neighbour in Q_{t-1} of colour t-1. This neighbour was placed at depth D + t - 1, so v hangs from T_1 at depth D + t if it is uncoloured. In the same way, every uncoloured point of Y hangs from T_1 at depth D + t + 1.

### 8.6 Counting

Let P', X', Y' be the sets of the uncoloured points of P, X_0 and Y_0 \ Bd. They are disjoint and contain no point of T_1. Every useful edge without a coloured end lies in H_2[P'] or in H_2[X',Y']. By (Z2) at most the sum of 2 delta deg_{H_1}(v) over v in H_1, which is 4 delta e(H_1), edges of H_1 have a coloured end. With e(H_1) = sigma|H_1|, Claim III, 8.4 and e(H_2) ≤ e(H_1),

e(H_2[P']) + e(H_2[X',Y']) ≥ (sigma - 3theta)|H_1| - 2 delta e(H_1) - theta|H_1| - 4 delta e(H_1) = ((1 - 6delta) sigma - 4theta)|H_1|.

Here (1-6delta) sigma ≥ (1 - 0.3 eps)(1 + 0.75 eps) n ≥ (1 + 0.225 eps) n, since eps ≤ 1, and 4theta ≤ 0.04 eps n by (K6). So the right side is greater than n|H_1| ≥ n|P'| + n(|X'| + |Y'|). Hence e(H_2[P']) > n|P'| or e(H_2[X',Y']) > n(|X'| + |Y'|). In the first case let F = H_2[P']. All its points are in X, so they hang at depth D + t, and (a) holds. In the second case let F = H_2[X',Y']. The points of X' hang at depth D + t and those of Y' at depth D + t + 1, and (b) holds. F has an edge, so it is not empty. ∎

## 9. Proof of Theorem 1

Let 0 < eps ≤ 1, C = 10^11/eps^5, e(G) > (1+eps) n N and n ≥ C log N. Then all inequalities of 3.1 hold. Theorem 7 gives fixed H, T_0, D, b, pi with (S1)–(S4). By (S3) and (K7), D + J ≤ M b_0/2 + J ≤ n. So Theorem 8 applies and gives T_1, t and F, with e(F) > n|F| > (n-1)(|F|-1). Let h = D + t ≥ 1. Then h + 1 ≤ D + J - 1 ≤ n - 1. Also n ≥ 3. So Lemma C applies, with its case (a) or (b), and G contains a cycle of length 2n. ∎

## 10. Ramsey numbers

**Proof of Corollary 2.** For k = 1 we have R_1(C_2n) = 2n ≤ (2+eps)n for all n ≥ 2. Let k ≥ 2. Let C'' = 10^11/(eps/4)^5 = 1.024·10^14/eps^5 be the constant of Theorem 1 for eps/4, and let C' = 2·10^16/eps^6. Suppose n ≥ C' log k, and let N = ⌊(2+eps) k n⌋. We show that every colouring of the edges of the complete graph on N points with k colours contains a C_2n of one colour.

*Edges.* We have n ≥ n_1 := C' log 2 > 1.38·10^16/eps^6, so eps k n/2 ≥ 2. Some colour has at least N(N-1)/(2k) edges. Now N - 1 > (2+eps)kn - 2 ≥ (2 + eps/2) k n. So this colour has more than (1 + eps/4) n N edges.

*Size of n against log N.* N itself depends on n, so log N must be compared with log k and with log n. We have N ≤ 3kn, so log N ≤ log 3 + log k + log n ≤ 3y, where y is the largest of the three numbers log 3, log k, log n. So it is enough that 3C'' y ≤ n for each of the three possible values of y.

- 3C'' log k ≤ C' log k ≤ n.
- 3C'' log 3 < 3.4·10^14/eps^5 < n_1 ≤ n.
- 3C'' log n ≤ n. Indeed (log n)/n decreases for n ≥ 3, so it is enough to check this for n_1. As n_1 < 1.4·10^16/eps^6, log n_1 ≤ 37.2 + 6 log(1/eps) ≤ 37.2/eps, and 3C'' log n_1 ≤ 3·37.2·1.024·10^14/eps^6 < 1.2·10^16/eps^6 < n_1.

So n ≥ C'' log N. Theorem 1 with eps/4, applied to the graph of the edges of this colour on all N points, gives a C_2n of this colour. ∎

For k ≥ 2 the condition of Corollary 2 already forces n > 1.38·10^16, so n is large. There is no upper limit on n.

**Proof of Proposition 3.** Take disjoint blocks Blk_1, Blk'\_1, ..., Blk_{k-1}, Blk'\_{k-1} of n-1 points each, 2(k-1)(n-1) points in all. Edges inside Blk_i ∪ Blk'\_i get colour k. For i < i', the edges between Blk_i and Blk_{i'} and those between Blk'\_i and Blk'\_{i'} get colour i, and the edges between Blk_i and Blk'\_{i'} and those between Blk'\_i and Blk_{i'} get colour i'.

The edges of colour k form disjoint complete graphs on 2n-2 points, which contain no C_2n. Let λ < k. Every edge of colour λ has exactly one end in Blk_λ ∪ Blk'\_λ. The neighbours of Blk_λ in colour λ form the union of Blk_i for i > λ and Blk'\_i for i < λ. The neighbours of Blk'\_λ in colour λ form the union of Blk'\_i for i > λ and Blk_i for i < λ. These two sets are disjoint. So the edges of colour λ form two disjoint complete bipartite graphs, each with a side of n-1 points, and every cycle in them has at most 2(n-1) points. There is no C_2n of one colour, so R_k(C_2n) > 2(k-1)(n-1). ∎

**Proof of Corollary 4.** Let k -> infinity and n/log k -> infinity. Then n -> infinity too. For every fixed eps with 0 < eps ≤ 1 the condition of Corollary 2 holds from some point on, and so the upper limit of R_k(C_2n)/(kn) is at most 2 + eps. By Proposition 3, R_k(C_2n)/(kn) ≥ 2(1-1/k)(1-1/n) -> 2. ∎

The first condition is used for the lower bound, the second for the upper bound.

## 11. Short cycles: the linear bound fails

Some condition of the kind n ≥ (log k)^{1-o(1)} is necessary in Corollary 2. This follows from the usual random colouring and the local lemma. The argument is standard, and we claim no novelty for it.

**Local lemma (symmetric form).** Let 𝒜 be a finite set of events in a probability space, let 0 ≤ y < 1, and let d ≥ 0 be an integer. Suppose that every event in 𝒜 has probability at most y, and that for every event A in 𝒜 there is a set 𝒜_A of at most d other events in 𝒜 such that A is mutually independent of the family of all events in 𝒜 \ (𝒜_A ∪ {A}); that is, A is independent of every event that can be formed from this family by intersections, unions and complements. If e·y·(d+1) ≤ 1, where e = 2.718..., then with positive probability no event in 𝒜 occurs.

**Proposition 11.** (i) Let c ≥ 1 be a real number, and let n ≥ 2 and k be integers with k ≥ 2e n (cn)^{2n-2}. Then R_k(C_2n) > c k n.
(ii) For every fixed c ≥ 1 and every fixed y in (0,1/2) there is k_0 such that R_k(C_2n) > c k n for all k ≥ k_0 and all integers n with 2 ≤ n ≤ (1/2 - y) log k / log log k.

*Proof.* (i) Let N = ⌊ckn⌋ + 1. So N > ckn and N - 1 ≤ ckn. We colour the edges of the complete graph on N points so that there is no C_2n of one colour; this gives R_k(C_2n) > N > ckn. If N < 2n, there is no C_2n at all. Let N ≥ 2n.

Give each edge one of the k colours, uniformly and independently. For every cycle Γ of length 2n let Bad_Γ be the event that all edges of Γ have the same colour. Its probability is k·k^{-2n} = k^{-(2n-1)}. Bad_Γ is determined by the colours of the 2n edges of Γ. The events of all cycles that have no edge in common with Γ are determined by the colours of the other edges. So Bad_Γ is mutually independent of the family of all these events.

It remains to count the cycles of length 2n that have an edge in common with Γ. A cycle of length 2n through a given edge uv corresponds to exactly one sequence of 2n-2 different points other than u and v, namely the inner points of the path from u to v that remains when uv is removed. So there are (N-2)(N-3)...(N-2n+1) ≤ (ckn)^{2n-2} such cycles. Γ has 2n edges, so at most 2n (ckn)^{2n-2} cycles have an edge in common with Γ, where Γ itself is included. So the lemma can be applied with a number d for which d + 1 ≤ 2n (ckn)^{2n-2}, and

e · k^{-(2n-1)} · 2n (ckn)^{2n-2} = 2e n (cn)^{2n-2} / k ≤ 1.

With positive probability no event Bad_Γ occurs.

(ii) Let k be so large that log log k ≥ 1 and c ≤ log log k. Then cn ≤ log k and 2n ≤ log k, so

log( 2e n (cn)^{2n-2} ) ≤ 1 + log log k + 2n log log k ≤ 1 + log log k + (1 - 2y) log k ≤ log k

for all sufficiently large k. So (i) applies. ∎

**A slightly larger range.** A known graph without short cycles gives 2/3 in place of 1/2. The argument is a routine combination of known facts: we cover the complete graph by copies of that graph and split the few remaining edges into forests. We claim no novelty for it.

**Quoted theorem** (Lazebnik, Ustimenko, Woldar, Bull. Amer. Math. Soc. 32 (1995), 73–79, Theorem 3.2). For every odd m ≥ 1 and every prime power q there is a q-regular graph with at most 2q^{m-t+1} points, where t = ⌊(m+2)/4⌋, in which every cycle has length at least m+5.

For n ≥ 2 take m = 2n-3. Then every cycle has length at least 2n+2. For n = 2r we have t = r-1 and m-t+1 = 3r-1. For n = 2r+1 we have t = r and m-t+1 = 3r. In both cases m-t+1 = s := ⌊(3n-2)/2⌋, and s ≤ 3n/2. So:

(11.1) For every n ≥ 2 and every prime power q there is a q-regular graph with at most 2q^s points and without cycles of length ≤ 2n.

**Covering lemma.** Let β ≥ 1, and let H be a graph with N ≥ 2 points and at least βN edges that contains no C_2n. Then R_k(C_2n) > N for every integer k ≥ 1 + N(1+log β)/β.

*Proof.* We colour the edges of the complete graph K on the N points of H. Let p = 2e(H)/(N(N-1)), so p ≥ 2β/N.

*Copies of H.* Let U_0 be the set of all edges of K. Suppose U_i is given. For a uniformly random permutation π of the points, each edge of K lies in the copy π(H) with probability p, so the expected number of edges of U_i in π(H) is p|U_i|. Choose a π for which this number is at least p|U_i|, give these edges colour i+1, and let U_{i+1} be the set of the other edges of U_i. Then |U_{i+1}| ≤ (1-p)|U_i|. Do this t = ⌈(N log β)/β⌉ times. Each of the t colours lies in a copy of H, so it contains no C_2n. As pt ≥ 2 log β,

|U_t| ≤ e^{-pt} N²/2 ≤ N²/(2β²).

*The rest.* Remove the points one by one, each time a point of smallest degree in the graph that the edges of U_t form on the remaining points. Let d be the largest of these smallest degrees. At the moment when d occurs, all remaining points have degree at least d; so there are at least d+1 of them, and |U_t| ≥ d(d+1)/2 ≥ d²/2. Hence d ≤ (2|U_t|)^{1/2} ≤ N/β. Every point x has at most d edges of U_t to points removed later than x; give these edges different colours from a set of d new colours. In every cycle formed by edges of U_t, the point removed first has two edges to points removed later, and these have different colours. So no new colour contains a cycle.

We have used t + d ≤ 1 + (N log β)/β + N/β ≤ k colours, and there is no C_2n of one colour. ∎

**Proposition 12.** For every fixed c ≥ 1 and every fixed y in (0,2/3) there is k_0 such that R_k(C_2n) > c k n for all k ≥ k_0 and all integers n with 2 ≤ n ≤ (2/3 - y) log k / log log k.

*Proof.* We may assume c ≥ 2, since the statement for a larger c is stronger. Write l = log k, and let k be so large that log l ≥ 1; then n ≤ l. Let N = ⌊ckn⌋ + 1. So ckn < N ≤ 2ckn, and N/4 > k.

*Choice of q.* Let Q = (N/4)^{1/s}. As s ≤ 3n/2 and n ≤ (2/3 - y) l/log l,

log Q > l/s ≥ 2l/(3n) ≥ (log l)/(1 - 3y/2) ≥ (1 + 3y/2) log l.

So Q > l^{1+3y/2} > 2. Let q be the largest power of 2 with q ≤ Q. Then q > Q/2.

*The graph H.* Let F be the graph of (11.1) for n and q, and let v be its number of points. Then v ≤ 2q^s ≤ 2Q^s = N/2. Let H consist of ⌊N/v⌋ disjoint copies of F and of fewer than v ≤ N/2 further points without edges. So H has N points, more than N/2 of them have degree q, and

e(H) > qN/4 > QN/8 > βN with β := l^{1+3y/2}/8.

H contains no C_2n.

*Number of colours.* Let k be so large that β ≥ 1. As 1 + 3y/2 < 2, we have log β ≤ 2 log l. With N ≤ 2ckn and n ≤ l,

1 + N(1+log β)/β ≤ 1 + 2ckl(1+2 log l)·8/l^{1+3y/2} = 1 + k·16c(1+2 log l)/l^{3y/2} ≤ k

for all k ≥ k_0(c,y), because the factor after k tends to 0 as l -> infinity. By the covering lemma, R_k(C_2n) > N > ckn. ∎

**Comparison.** For c > 2, Proposition 12 excludes the bound of Corollary 2 (with 2 + eps < c) for n up to (2/3 - o(1)) log k / log log k, and Corollary 2 proves it from C' log k on. For fixed eps the two ranges are a factor of order log log k apart. The page [proof-cycles-middle.md](proof-cycles-middle.md) (1 January 2027) narrows this gap: the bound (2+eps) k n holds for n ≥ (2+δ) log k / log log k and large k, and fails for n ≤ (4/3 - δ) log k / log log k. That the order is kn in this range was proved earlier by Liu, Yu and Zeng, arXiv 2612.43706 (27 December 2026).

The colouring of Proposition 11 shows that Theorem 1 also needs a condition of this kind. For c = 5 some colour has at least N(N-1)/(2k) = 5nN/2 > 2nN (here N - 1 = 5kn) edges and contains no C_2n, and here log N = (1+o(1)) log k. So for every eps with 0 < eps ≤ 1 the conclusion of Theorem 1 is false for some graphs with n = (1/2 - o(1)) log N / log log N.

## 12. Related work and what has been checked

**Turán numbers.** Explicit upper bounds for the largest number ex(N, C_2n) of edges in a graph with N points and without C_2n were given, among others, by Pikhurko, who proved ex(N, C_2n) ≤ (n-1)N^{1+1/n} + 16(n-1)N, and by Bukh and Jiang. For n/log N -> infinity Pikhurko's bound is (17+o(1)) nN. An Erdős–Gallai type bound for cycles of consecutive even lengths is proved in arXiv 2608.27404 (Chen, Liu, Wang, Wei and Yang, 2026). Theorem 1 is not stated there, but the paper has related lemmas for longer cycles, and combining these with parts of their proofs appears to give Theorem 1 for n at least about (log N)^7.

**Ramsey numbers, order of magnitude.** That R_k(C_2n) is of order kn for n at least a constant times log k is not new. It already follows from the proof of Theorem 1.1 in arXiv 2608.30481 (L. Wang and X. Wang, 2026), a paper on size-Ramsey numbers: for n at least about 100 log k, every colouring with k colours of a certain graph, which lies in a complete bipartite graph with two sides of about 10^5 · k · 2n points, contains a C_2n of one colour. This gives a constant of the order 10^5. Pikhurko's bound, applied to the colour with the most edges, also gives the order, with (34+o(1)) kn for n/log k -> infinity. An early bound of this kind, 201kn for k up to about 10^n/(201n), is quoted in the literature from a paper of Erdős and Graham of 1973; we have not been able to check the range in the original.

**Ramsey numbers, constants.** The lower bound is known in the slightly better form R_k(C_2n) ≥ 2(k-1)(n-1) + 2, due to Sun, Yang, Xu and Li, as quoted in arXiv 1606.00762. Proposition 3 is included only to keep the text self-contained. For a fixed number k ≥ 4 of colours and n -> infinity, better upper bounds than Corollary 2 are known: (2k - 1/2)n + o(n) by Davies, Jenssen and Roberts, and (2k - 1 + o(1))n by Knierim and Su (arXiv 1801.04128). Corollaries 2 and 4 are about the case where k grows together with n. Proposition 11 is a routine use of the local lemma.

**What is new.** As far as we could find, two things are new: the constant 2 in Corollaries 2 and 4 for all n of order at least log k, and the edge condition e(G) > (1+eps) n N of Theorem 1 in the range n ≥ C(eps) log N. Our search of the literature may have missed something.

**What has been checked.** Chernoff's bound and the local lemma are quoted. Apart from these and elementary facts, the proofs above are meant to be complete. The program code/cycles_long.py, which uses only the standard library of Python, does the following.

- It tests Lemma A on all cycles with a chord on at most 12 points, Lemma B and Proposition 6 on small graphs, and the closing step of Lemma C, from a cycle with a chord, on random trees.
- It tests (4.2) and the Chain Lemma by exact enumeration on small cases, and Claims III and IV, the stopping index and the edge count of 8.4 on small random graphs.
- It evaluates the conditions (K1)–(K10), the bounds of 3.1, the failure probabilities and the constant of Corollary 2 on a grid of values of eps and N. This is a check of the arithmetic, not a proof for the values in between.
- It carries out the whole construction on graphs with up to about 4000 points, with attempts of all three types, with failed attempts (some of them declared failed at random, to test the repetition; all failures of type MANY are of this kind), and with stages cut at b_0 = 2 or 3 layers. For a number n fixed in advance it looks for a cycle of length exactly 2n, and a separate routine that sees only the edges, the length and the cycle checks the result. Some of the runs stop without a cycle.
- It repeats many of these tests with a planted fault and requires that the fault is noticed.

The runs of the whole construction use small constants that do not satisfy the conditions of 3.1; an attempt counts as successful there if the start set grows by a factor 1.3 instead of 2, and the condition "regular" is not used. So they test how the parts fit together. They do not test the probability estimates or the numbers of lost edges in Sections 7 and 8, and they say nothing about the range of the theorem. In most of these runs points without a parent in Res or Z are deleted, while in the proof there are none; the densest subgraphs are replaced by subgraphs of large minimum degree.

This text has not been peer reviewed, and no human expert has read it.

Worked out with the help of an AI assistant.
