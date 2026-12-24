# Ramsey numbers of several disjoint even cycles

## 1. Results

Graphs are finite and simple. e(F) is the number of edges and |F| the number of points of a graph F. G[U] is the subgraph of G on the point set U. C_2a is the cycle with 2a edges. "log" is the natural logarithm, and e = 2.718... when it stands alone. R_k(H) is the least N such that every colouring of the edges of the complete graph on N points with k colours contains a copy of H (not necessarily induced) with all edges of one colour. ex(N, C_2a) is the largest number of edges of a graph with N points that contains no C_2a.

Throughout, k ≥ 1 and m ≥ 1 are integers, a_1 ≥ a_2 ≥ ... ≥ a_m ≥ 2 are integers, and

- H is the disjoint union of m cycles, of lengths 2a_1, ..., 2a_m;
- S_j = a_1 + ... + a_j, S_0 = 0, and n = S_m, so H has 2n points;
- f = max over 1 ≤ j ≤ m of (S_j + a_j).

We have n < f ≤ n + a_1 and f ≥ 2a_1.

Letters introduced inside Sections 2, 3, 5 and 6 are used only in that section, with two exceptions: rho = 10^-6·eps^11 keeps its meaning throughout, and the values Y(v) of Lemma 1 are also used in Section 4. The labels (T) and (E) below are names of quoted theorems, not numbers.

There are two ways to avoid H. One can cover each colour by few points; this leads to about (k+1)n points. Or one can keep the long cycles out of each colour; this leads to about kf points. The results say that nothing better is possible in two ranges: when no cycle is long compared with n (Theorem A, any number of colours), and when there are many colours and no cycle is short compared with a logarithm (Theorem B, any number of cycles).

**Theorem A.** Let 0 < eps ≤ 1/10, k ≥ 1, and N = ⌊(1+10 eps)(k+1)n⌋ + 1. If

(1.1)  a_1 + max over 1 ≤ i ≤ m of ex(N, C_{2a_i})/N ≤ 10^-6 · eps^11 · n,

then (k+1)(n-1) + 2 ≤ R_k(H) ≤ N.

**Corollary A.** For m disjoint copies mC_2a of one cycle, R_k(mC_2a) = (k+1+o(1))·ma whenever (kma)^{1/a} = o(m); here k and a may be fixed or may vary with m. In particular:
- for each fixed k this holds for m → ∞, uniformly in all a ≥ 2;
- for each fixed a it holds for m → ∞ as long as k = o(m^{a-1}).

*What is known here.* For a fixed number k of colours and a fixed length 2a this asymptotic formula is not new. It is contained in a theorem of Liu, Turevskii, Wang and Yan (arXiv 2606.24863) on many copies of a fixed balanced bipartite graph with a perfect matching. Closely related results on many copies of a fixed graph, for a fixed number of colours, are due to Freschi, Martin and Treglown (arXiv 2605.22395). The case of two colours goes back to Burr, Erdős and Spencer. What Theorem A adds is an explicit error bound, lengths that grow or are mixed, and a number of colours that grows. See Section 7.

**Theorem B.** Let k → ∞ and a_m/log(k a_1) → ∞. Then R_k(H) = (1+o(1)) k f, for any number m of cycles.

*Examples for Theorem B.*
- One cycle: f = 2a_1, and we get back R_k(C_2a) = (2+o(1))ka.
- m equal cycles C_2a: f = (m+1)a, so R_k(mC_2a) = (m+1+o(1))ka.
- Two cycles: f = max(2a_1, a_1 + 2a_2). So the shorter cycle costs nothing, up to the error term, as long as a_2 ≤ a_1/2.

**Theorem C (explicit form for few or comparable cycles).** Let 0 < eps ≤ 1/100, μ = n/a_1 (so 1 ≤ μ ≤ m), k ≥ 512 μ^4/eps^3 and a_m ≥ (10^11/eps^5)·log(4(μ+1) k a_1). Then

R_k(H) ≤ (1 + 3√eps) k f + 1.

**Theorem D (lower bounds).**
(a) R_k(H) ≥ (k+1)(n-1) + 2 for every k ≥ 1.
(b) Let r = ⌈(f-2)/(a_1-1)⌉; then r ≤ 2m. If k > r, then R_k(H) ≥ (k-r)(f-2) + 1.
(c) If k > 2√k + 3, then R_k(H) ≥ (k - 2√k - 3)(f-2) + 1.

None of these needs a condition on the lengths or on the number of cycles.

**What we use from elsewhere.** Two companion pages:

(T) (proof-cycles-long.md, "Cycles of length exactly 2n in graphs with more than (1+eps) n N edges", Theorem 1.) If 0 < eps ≤ 1, G is a graph with N points, a ≥ 2, e(G) > (1+eps)aN and a ≥ C(eps)·log N with C(eps) = 10^11/eps^5, then G contains a C_2a.

(E) For all a ≥ 2 and N ≥ 1, ex(N, C_2a) ≤ (a-1)N^{1+1/a} + 2(a-1)N, and so ex(N, C_2a)/N ≤ 3a·N^{1/a}. For a ≥ 3 this is (1.1) of proof-cycles-explicit.md, "An explicit upper bound for graphs without a cycle of length 2n". For a = 2 it follows from the classical bound ex(N, C_4) ≤ (N/4)(1 + √(4N-3)). (Pikhurko's earlier bound, which has 16(a-1)N in place of 2(a-1)N, would also do, with larger constants here and in Section 6.)

Theorem A and Theorem D use neither of them. Corollary A uses (E). Theorem C uses (T). Theorem B uses both.

**Conditions.** Some condition on ex(N, C_{2a_i}) is needed in Theorem A: if k is much larger than m, then R_k(mC_4) ≥ R_k(C_4), which is of order k² and so much larger than 2(k+1)m. This does not show that (1.1) is the right condition in general. In Theorem B some condition on the lengths is needed already for one cycle: the companion page proof-cycles-long.md shows R_k(C_2a) > cka for every fixed c, large k and 2 ≤ a ≤ (1/2-o(1))·log k/log log k. When k stays bounded, kf is not the right answer in general: for n/a_1 → ∞ it is close to kn, while (k+1)(n-1)+2 is a lower bound. For k bounded and n/a_1 bounded we claim nothing; the case of one cycle is open there.

## 2. The lower bounds

**Proof of Theorem D(a).** Take disjoint sets D_1, ..., D_{k-1} of n-1 points each and a set Q of 2n-1 points. These are (k+1)(n-1)+1 points. An edge that meets some D_i gets the least such i as its colour. The edges inside Q get colour k. Every edge of colour i < k meets D_i, which has n-1 points; but H has n disjoint edges, so no n-1 points meet all edges of H. Colour k has edges only on 2n-1 < |H| points. So no colour contains H. ∎

**Proof of Theorem D(b).** Choose j with S_j + a_j = f. Let p = S_j - 1 and q = a_j - 1, so p + q = f - 2, and let k' = k - r ≥ 1. We have f - 2 ≤ (m+1)a_1 - 2 = (m+1)(a_1-1) + (m-1) ≤ 2m(a_1-1), so r ≤ 2m. Take disjoint sets D_1, ..., D_{k'} of p points each and U_1, ..., U_{k'} of q points each. These are k'(f-2) points. The set D_i ∪ U_i is called block i.

*Edges between blocks.* Let i < i'. The edges between D_i and D_{i'} and those between U_i and U_{i'} get colour i. The edges between D_i and U_{i'} and those between U_i and D_{i'} get colour i'.

*Colour i ≤ k'.* Every edge of colour i has exactly one end in block i. The points joined to D_i in colour i form the set X, the union of the D_{i'} with i' > i and the U_{i'} with i' < i. The points joined to U_i form the set Y, the union of the U_{i'} with i' > i and the D_{i'} with i' < i. The sets X and Y are disjoint. So colour i consists of two disjoint complete bipartite graphs, one between D_i and X and one between U_i and Y. A cycle C_2a in the first one uses exactly a points of D_i, and one in the second uses exactly a points of U_i. Suppose that colour i contains H. The cycles of lengths 2a_1, ..., 2a_j have a_1 ≥ ... ≥ a_j > q, so none of them is in the second graph. So all of them are in the first one, and being disjoint they use S_j > p points of D_i, a contradiction.

*Edges inside blocks.* Cut each block into parts Part_1, ..., Part_r of at most a_1 - 1 points. We use r further colours, the same ones in every block. For t < t' the edges between Part_t and Part_{t'} get the extra colour t; here t ≤ r-1. The edges inside parts get one more extra colour. The components of an extra colour lie inside blocks. In the extra colour t ≤ r-1, every edge of a block has exactly one end in Part_t, so a C_{2a_1} would use a_1 > |Part_t| points of Part_t. The last extra colour consists of disjoint complete graphs on at most a_1 - 1 points. So no extra colour contains a C_{2a_1}, and none contains H.

At most k colours are used and no colour contains H, so R_k(H) > k'(f-2). ∎

**Proof of Theorem D(c).** *Case n ≥ √k·a_1.* As f ≤ n + a_1 ≤ n + n/√k, we have f - 2 ≤ (n-1) + (n/√k - 1) ≤ (n-1)(1 + 1/√k). So (k-√k)(f-2) ≤ (k-√k)(1+1/√k)(n-1) = (k-1)(n-1), and (a) is stronger than (c).

*Case n < √k·a_1.* Then f - 2 < (√k+1)a_1 ≤ 2(√k+1)(a_1-1), as a_1 ≥ 2. So the number r of (b) is less than 2√k + 3, and (b) gives (c). ∎

## 3. One colour: a cover with values 0, 1/2 and 1

This section is the main step for Theorem A. In it, G is a graph with N points; later it will be the graph of one colour.

**Lemma 1.** Let 0 < eps ≤ 1/10 and rho = 10^-6·eps^11. Let G be a graph with N points that does not contain H, let E = max_i ex(N, C_{2a_i})/N, and suppose a_1 + E ≤ rho·n. Then every point v of G can be given a value Y(v) in {0, 1/2, 1} such that the sum of all values is at most (1+4eps)n and at most eps²·nN edges uv of G have Y(u) + Y(v) < 1.

*Idea.* If the edges of G can be given weights with total a little more than n, at most 1 at each point and spread thinly, then we find the cycles one after the other at random, in such a way that every point is used up at the same rate; what is left of the weights shows that the next cycle can still be chosen. Otherwise duality gives the cover Y.

*Proof.* Let K = 2/eps³ and kappa = K/N. Consider all ways to give each edge xy of G a weight w(xy) with 0 ≤ w(xy) ≤ kappa, such that the weights of the edges at each point add up to at most 1. Let val be the largest possible total weight. By the duality of linear programming, val is also the least value of

Σ_v y_v + kappa·Σ_{uv} z_uv

over all y_v ≥ 0 (for the points) and z_uv ≥ 0 (for the edges) with y_u + y_v + z_uv ≥ 1 for each edge uv.

**Case I: val ≤ (1+2eps)n.** Take y and z where the least value is attained. An edge with y_u + y_v < 1 - eps has z_uv > eps, so there are at most (1+2eps)n/(kappa·eps) = (1+2eps)·eps²·nN/2 ≤ eps²·nN such edges. For the graph of all other edges, the numbers y_v/(1-eps) form a fractional point cover (the two ends of each edge have sum at least 1), with total at most (1+2eps)n/(1-eps) ≤ (1+4eps)n. It is a standard fact that a fractional point cover of least total can be found with values 0, 1/2 and 1 only. This is Y.

**Case II: val > (1+2eps)n.** We show that G contains H, against the assumption.

*Set-up.* Multiply an optimal w by a number less than 1 such that the total becomes W = (1+2eps)n. Let d(v) be the sum of the weights at v, so d(v) ≤ 1 and Σ_v d(v) = 2W. Hence N ≥ 2W ≥ 2n, and kappa·a_1 = 2a_1/(eps³N) ≤ rho/eps³. Put

P_i = 1 - S_i/((1-eps)W), and q_i = 1 - P_i/P_{i-1} = a_i/((1-eps)·W·P_{i-1}) for 1 ≤ i ≤ m.

Since (1-eps)(1+2eps) ≥ 1 + 0.8eps, we have P_i ≥ P_m ≥ 0.8eps/(1+0.8eps) ≥ eps/2 for all i. So q_i ≤ 2rho/eps ≤ 1/2 and a_i ≤ q_i·W. Further

Σ_i q_i ≤ Σ_i log(P_{i-1}/P_i) = log(1/P_m) ≤ ℓ, where ℓ = log(2/eps) ≤ 1/eps.

*The random process.* Let V_0 be the set of all points of G. In step i = 1, ..., m consider all ways to give each cycle C of length 2a_i in G[V_{i-1}] a weight x_C ≥ 0 such that the weights of the cycles through each point add up to at most 1. Let ν_i be the largest possible total weight, and take weights x_C with this total, chosen by a fixed rule that depends only on V_{i-1}.

- If ν_i ≥ 1/q_i, choose one of these cycles at random, C with probability x_C/ν_i, and call it C_i. Then each point is in C_i with probability at most 1/ν_i ≤ q_i.
- If ν_i < 1/q_i, we say that step i *fails*, and let C_i be empty.

After that, delete each point u of V_{i-1} that is not in C_i with probability r_i(u), independently of everything else, where r_i(u) = (q_i - c)/(1 - c) and c is the probability that u is in C_i. Then 0 ≤ r_i(u) ≤ q_i. Let Del_i be the set consisting of the points of C_i and the points deleted in this way. Given the past, each point of V_{i-1} is in Del_i with probability exactly q_i. Put V_i = V_{i-1} \ Del_i. The process runs through all m steps, also after a failure.

If no step fails, then C_1, ..., C_m are disjoint cycles of lengths 2a_1, ..., 2a_m, so G contains H. We show that with positive probability no step fails.

*Notation for one step.* Let ξ_i(u) = 1/P_i if u is in V_i, and ξ_i(u) = 0 otherwise. For each u this is a martingale with ξ_0(u) = 1 and 0 ≤ ξ_i(u) ≤ 2/eps. Let Δ_u = ξ_i(u) - ξ_{i-1}(u). For u in V_{i-1}, Δ_u = (q_i - 1)/P_i if u is in Del_i and Δ_u = q_i/P_i otherwise; for all other u, Δ_u = 0. For u ≠ u' let c(u,u') be the probability, given the past, that both are in C_i. Both are in Del_i with probability at most c(u,u') + 3q_i². So, given the past,

(3.1)  the expectation of Δ_u·Δ_{u'} is at most (4/eps²)(c(u,u') + 3q_i²) for u ≠ u', and that of Δ_u² is at most (4/eps²)q_i;
(3.2)  the expectation of |Δ_u·Δ_{u'}| is at most (4/eps²)(c(u,u') + 6q_i²) for u ≠ u';
(3.3)  Σ_{u' ≠ u} c(u,u') ≤ 2a_i·q_i, as a cycle through u has 2a_i - 1 other points.

For (3.2) note that |Δ_u·Δ_{u'}|·P_i² is at most 1 if both points are in Del_i, at most q_i if exactly one is, and q_i² if none is. Together this gives at most c(u,u') + 3q_i² + 2q_i² + q_i².

*First event: the weights at the points.* For every point v of G let D_i(v) = Σ_u w(uv)·ξ_i(u), the sum over the neighbours u of v. This is defined whether v itself survives or not. It is a martingale in i, with D_0(v) = d(v) ≤ 1 and D_i(v) ≤ (2/eps)·d(v). By (3.1) and (3.3), and because all weights are at most kappa and add up to at most 1 at v, the conditional variance of step i is at most

(4/eps²)·q_i·(kappa + 2a_1·kappa + 3q_i) ≤ (4/eps²)·q_i·(3rho/eps³ + 6rho/eps) ≤ 16·rho·q_i/eps^5.

The sum over i is at most 16·rho·ℓ/eps^5. Let B be the set of the points v with D_i(v) > 1 + eps/10 for some i. By Doob's inequality v is in B with probability at most β = 1600·rho·ℓ/eps^7. So the expectation of Σ_{v in B} d(v) is at most 2βW, and by Markov's inequality

Σ_{v in B} d(v) > eps³·W/40 has probability at most 80β/eps³ = 128000·rho·ℓ/eps^10.

*Second and third event: the total weight.* Let T_i = Σ_{uv} w(uv)·ξ_i(u)·ξ_i(v), the sum over all edges. So T_0 = W. Expanding the products we get T_i - T_{i-1} = L_i + M_i with

L_i = Σ_u Δ_u·D_{i-1}(u), M_i = Σ_{uv} w(uv)·Δ_u·Δ_v.

Given the past, L_i has expectation 0. As D_{i-1}(u) ≤ (2/eps)d(u), d(u) ≤ 1 and Σ_u d(u) = 2W, (3.1) and (3.3) give that the expectation of L_i² is at most

(16/eps^4)·( q_i·2W + 2W·2a_1·q_i + 3q_i²·4W² ) ≤ (16/eps^4)·(6a_1·W + 12q_i·W²)·q_i ≤ (16/eps^4)·(6 + 24/eps)·rho·q_i·W² ≤ 400·rho·q_i·W²/eps^5,

because a_1 ≤ rho·n ≤ rho·W and q_i ≤ 2rho/eps. By Doob's inequality,

|L_1 + ... + L_i| > eps·W/10 for some i has probability at most 40000·rho·ℓ/eps^7.

For M_i we use (3.2). The sum of w(uv)·c(u,v) over all edges is at most kappa·a_i(2a_i - 1) ≤ 2·kappa·a_1·q_i·W, since the cycle C_i has a_i(2a_i - 1) pairs of points and a_i ≤ q_i·W. So the expectation of |M_i| is at most (4/eps²)(2·rho·q_i·W/eps³ + 12·rho·q_i·W/eps) ≤ 12·rho·q_i·W/eps^5, and by Markov's inequality

|M_1| + ... + |M_m| > eps·W/10 has probability at most 120·rho·ℓ/eps^6.

As rho = 10^-6·eps^11 and ℓ ≤ 1/eps, the three probabilities add up to at most 0.2. So with positive probability none of the three events happens. Suppose from now on that none happens.

*Then no step fails.* Let 0 ≤ i < m. We show that step i+1 does not fail. Give each edge uv inside V_i the weight w(uv)/P_i. The total is P_i·T_i ≥ (1 - 0.2eps)·P_i·W. The sum of these weights at a point v of V_i is D_i(v). The edges that meet B have together at most the weight

Σ_{v in B ∩ V_i} D_i(v) ≤ (2/eps)·eps³·W/40 = eps²·W/20 ≤ 0.1·eps·P_i·W.

Leave these edges out, and divide the remaining weights by 1 + eps/10. The result is a weight function w' on edges inside V_i with sum at most 1 at each point, total at least (1 - 0.3eps)·P_i·W/(1 + 0.1eps) ≥ (1 - 0.4eps)·P_i·W, and all values at most 2kappa/eps.

Put a = a_{i+1}. By duality, ν_{i+1} is also the least total Σ_v y_v over all y_v ≥ 0, v in V_i, such that Σ_{v in C} y_v ≥ 1 for every cycle C of length 2a in G[V_i]. Take such y with total ν_{i+1}.

**Key step.** The edges uv inside V_i with y_u + y_v < 1/a contain no C_2a. For such a cycle would have a perfect matching with a edges, and adding over these edges we would get Σ_{v in C} y_v < 1. So there are at most ex(N, C_2a) ≤ E·N such edges. For all other edges 1 ≤ a(y_u + y_v). So

(1 - 0.4eps)·P_i·W ≤ Σ w'(uv) ≤ Σ w'(uv)·a(y_u + y_v) + (2kappa/eps)·E·N ≤ a·ν_{i+1} + 4E/eps^4.

Here 4E/eps^4 ≤ 4·rho·n/eps^4 ≤ 0.6·eps·P_i·W. So ν_{i+1} ≥ (1-eps)·P_i·W/a = 1/q_{i+1}, and step i+1 does not fail. ∎

## 4. Proof of Theorem A and Corollary A

**Proof of Theorem A.** The lower bound is Theorem D(a). Suppose that the complete graph on N points has a colouring with k colours in which no colour contains H. By (1.1), Lemma 1 applies to the graph of each colour c; let Y_c be the result. Let Z(v) = Σ_c Y_c(v), so Σ_v Z(v) ≤ (1+4eps)kn. Call a pair uv of points *bad* if its colour c has Y_c(u) + Y_c(v) < 1. There are at most k·eps²·nN bad pairs. Let s = (2k·eps²·nN)^{1/2}. As kn ≤ N, s ≤ √2·eps·N.

- Let X_0 be the set of points with Z = 0. All pairs inside X_0 are bad, so |X_0|(|X_0| - 1) ≤ s² and |X_0| ≤ 1 + s.
- Let X_1 be the set of points with Z = 1/2. Each of them has exactly one colour c with Y_c = 1/2, and Y is 0 for its other colours; call c its type. A pair inside X_1 is bad unless both points have the same type. A type c has at most A = 2(1+4eps)n points, as they contribute at least half their number to Σ_v Y_c(v). So |X_1|(|X_1| - 1) ≤ |X_1|(A - 1) + s², hence |X_1|² ≤ A·|X_1| + s² and |X_1| ≤ A + s.
- All other points have Z ≥ 1.

So N ≤ Σ_v Z(v) + |X_1|/2 + |X_0| ≤ (1+4eps)(k+1)n + 1 + 1.5s, and, as 1.5·√2 < 2.13,

N(1 - 2.13eps) ≤ (1+4eps)(k+1)n + 1.

On the other hand N > (1+10eps)(k+1)n, and (1+10eps)(1-2.13eps) ≥ 1 + 5.7eps for eps ≤ 1/10. So 1.7·eps·(k+1)n < 1. But n ≥ a_1/rho ≥ 2·10^6/eps^11, a contradiction. ∎

**Proof of Corollary A.** Here a_i = a and n = ma. As (kma)^{1/a} ≥ 1, the assumption forces m → ∞. Fix eps in (0, 1/10]. We have N ≤ 2(k+1)ma + 1 ≤ 5kma, so by (E)

ex(N, C_2a)/N ≤ 3a·(5kma)^{1/a} ≤ 7a·(kma)^{1/a} = o(ma),

as 5^{1/a} ≤ √5. Also a_1 = a = o(ma). So (1.1) holds from some point on. The lower bound (k+1)(ma-1)+2 is (1-o(1))(k+1)ma. As eps was arbitrary, the first statement follows. For fixed k use (kma)^{1/a} ≤ k·√m·a^{1/a} ≤ 1.5·k·√m, which is o(m) uniformly in a. For fixed a the condition (kma)^{1/a} = o(m) is the same as k = o(m^{a-1}). ∎

## 5. Proof of Theorem C

**Lemma 2.** Let 0 < eps ≤ 1, let G be a graph with N points that does not contain H, and suppose

(5.1)  a_m ≥ C(eps)·log N and N ≥ 1024·n^4/(eps³·a_1³).

Then there are an index j in {1, ..., m} and a set D of at most S_{j-1} points of G such that for every set U of points of G outside D

(5.2)  e(G[U]) ≤ (1+eps)·a_j·|U| + eps·a_1·N.

*Proof.* We use (T) only for subgraphs of G. They have at most N points, so by (5.1) the condition of (T) holds for each of the lengths 2a_i.

*Step 1: e(G) ≤ 4nN.* Suppose e(G) > 4nN. We find disjoint cycles of lengths 2a_1, ..., 2a_m one after the other. As long as fewer than m of them have been found, they have fewer than 2n points. Deleting these points removes at most 2nN edges. So more than 2nN ≥ (1+eps)·a_i·N edges remain, and (T) gives the next cycle, disjoint from the earlier ones. In the end G contains H, a contradiction.

*Step 2: heavy points.* Let delta = eps·a_1/(4n). A point of G is *heavy* if its degree in G is at least delta·N, and *light* otherwise. Let h be the number of heavy points. By Step 1, h·delta·N ≤ 2e(G) ≤ 8nN, so h ≤ 8n/delta = 32n²/(eps·a_1). The number of edges between two heavy points is at most

h²/2 ≤ 512·n^4/(eps²·a_1²) ≤ eps·a_1·N/2,

by the second condition in (5.1). Let G_0 be the graph G without these edges.

*Step 3.* No two heavy points are adjacent in G_0. So a cycle C_2a in G_0 has at most a heavy points.

*Step 4: greedy choice.* Suppose that for some i, 1 ≤ i ≤ m, we have disjoint cycles of lengths 2a_1, ..., 2a_{i-1} in G_0 (none for i = 1). Let D be the set of their heavy points and Li the set of their light points. By Step 3, |D| ≤ S_{i-1}; also |Li| ≤ 2n. Suppose that there is a set U outside D with e(G[U]) > (1+eps)·a_i·|U| + eps·a_1·N. Consider G_0[U \ Li]. Leaving out the edges between heavy points costs at most eps·a_1·N/2 edges. Leaving out the points of Li costs at most 2n·delta·N = eps·a_1·N/2 edges, as these points are light. So G_0[U \ Li] has more than (1+eps)·a_i·|U| edges, and by (T) it contains a cycle of length 2a_i. This cycle avoids Li, and it avoids D because U does. So we have i disjoint cycles in G_0.

This cannot succeed for every i = 1, ..., m, since G does not contain H. Let j be the first index for which there is no such set U. Then |D| ≤ S_{j-1}, and (5.2) holds for all U outside D. ∎

**Proof of Theorem C.** Let σ = √eps ≤ 1/10 and N = ⌊(1+3σ)kf⌋ + 1. Suppose that the edges of the complete graph on N points are coloured with k colours without a copy of H of one colour.

*The conditions of Lemma 2.* As f ≤ n + a_1 = (μ+1)a_1, N ≤ 1.3(μ+1)k·a_1 + 1 ≤ 4(μ+1)k·a_1, so a_m ≥ C(eps)·log N. Further N ≥ kf ≥ 2k·a_1 ≥ 1024·μ^4·a_1/eps³ = 1024·n^4/(eps³·a_1³). So (5.1) holds, and Lemma 2 applies to the graph of each colour c. It gives an index j_c and a set D_c with |D_c| ≤ S_{j_c - 1}.

*Counting.* Let U be the set of points outside all the sets D_c, and u = |U|. So

(5.3)  N ≤ u + Σ_c S_{j_c - 1}.

Every edge inside U has a colour, and U is outside every D_c. By (5.2),

(5.4)  u(u-1)/2 ≤ Σ_c (1+eps)·a_{j_c}·u + k·eps·a_1·N.

*Case 1: u ≤ σk·a_1.* We have S_{j-1} ≤ f for every j, and a_1 ≤ f. So (5.3) gives N ≤ (1+σ)kf, a contradiction to N > (1+3σ)kf.

*Case 2: u > σk·a_1.* Divide (5.4) by u/2. As 2k·eps·a_1·N/u < 2σN,

u ≤ 1 + 2(1+eps)·Σ_c a_{j_c} + 2σN.

With (5.3), and with S_{j-1} + 2a_j = S_j + a_j ≤ f for every j,

N ≤ 1 + 2σN + (1+eps)·Σ_c (S_{j_c - 1} + 2a_{j_c}) ≤ 1 + 2σN + (1+eps)kf.

So (1-2σ)N ≤ (1+σ²)kf + 1. On the other hand N > (1+3σ)kf, and

(1-2σ)(1+3σ) = 1 + σ - 6σ² = (1+σ²) + σ(1-7σ) ≥ 1 + σ² + 0.3σ.

So 0.3·σ·kf < 1. But μ ≥ 1, so kf ≥ 2k ≥ 1024/σ^6, a contradiction. ∎

## 6. Proof of Theorem B

*Lower bound.* As k·a_1 → ∞ and a_m/log(k·a_1) → ∞, we have a_m → ∞, so f → ∞, and Theorem D(c) gives R_k(H) ≥ (1-o(1))kf.

*Upper bound.* Fix eps in (0, 1/100], let rho = 10^-6·eps^11, and fix M = 100/rho. Every H belongs to one of two cases.

*Case n ≤ M·a_1.* Here μ = n/a_1 ≤ M is bounded. For large k we have k ≥ 512·M^4/eps³ and 4(M+1) ≤ k ≤ k·a_1. So log(4(μ+1)k·a_1) ≤ 2·log(k·a_1), and a_m ≥ 2C(eps)·log(k·a_1) from some point on. Theorem C gives R_k(H) ≤ (1+3√eps)kf + 1.

*Case n > M·a_1.* We check (1.1). Here N ≤ 2(k+1)n + 1 ≤ 5kn ≤ 5k·a_1·m. Put ω = a_m/log(k·a_1), so ω → ∞ and k·a_1 = e^{a_m/ω}. We may assume ω ≥ 1.

- If m ≤ e^{a_m}, then N ≤ 5e^{2a_m}, so N^{1/a_i} ≤ N^{1/a_m} ≤ √5·e² < 17 for every i. By (E), a_1 + ex(N, C_{2a_i})/N ≤ a_1 + 51a_i ≤ 52a_1 ≤ rho·n, since n > (100/rho)·a_1.
- If m > e^{a_m}, then k·a_1 ≤ m^{1/ω} and m → ∞. By (E), ex(N, C_{2a_i})/N ≤ 3a_1·(5k·a_1·m)^{1/a_m} ≤ 3·m^{1/ω}·√5·m^{2/a_m}, and the exponents 1/ω and 2/a_m tend to 0. As n ≥ m, a_1 + ex(N, C_{2a_i})/N ≤ rho·n from some point on.

So Theorem A gives R_k(H) ≤ (1+10eps)(k+1)n + 1 ≤ (1+11eps)kf for large k, as n ≤ f.

In both cases R_k(H) ≤ (1+3√eps+11eps)kf + 1 from some point on, that is, whenever k and a_m/log(k·a_1) are large enough in terms of eps; m plays no part. As eps was arbitrary, R_k(H) ≤ (1+o(1))kf. ∎

## 7. Related work and what has been checked

**Related work.** For one cycle Theorem B is the result of the companion page. For matchings, that is for unions of single edges, the Ramsey numbers are known exactly, by Cockayne and Lorimer; the construction of Theorem D(a) is theirs in spirit. For two colours and many copies of a fixed graph the numbers were found by Burr, Erdős and Spencer up to a bounded error; for even cycles this agrees with 3ma up to a bounded error, that is with k+1 = 3.

For a fixed number k of colours and a fixed graph F, Liu, Turevskii, Wang and Yan (arXiv 2606.24863) treat the numbers R_k(mF) for m → ∞. For a connected bipartite F with two sides of a points each and with a perfect matching their result is R_k(mF) = (k+1+o(1))·am. This includes F = C_2a, so for fixed k and a Corollary A is known. Freschi, Martin and Treglown (arXiv 2605.22395) determine R_k(mF) for k = 3 and every fixed graph F with an edge up to a bounded error, in terms of an extremal quantity, and for every fixed k up to a factor 1+o(1) for a class of graphs F that contains all complete bipartite graphs, and so C_4, through an extremal quantity, again for fixed k and F. For fixed k, mixed lengths with a_1 small compared with n can probably also be reached from such results with the regularity method; we have not carried this out, and we do not claim that this part of Theorem A is out of reach of known methods.

We did not find Theorem A with a growing number of colours, or Theorem B, in the literature. Our search was limited.

**What has been checked.** The proofs are complete apart from (T) and (E), which are proved on the companion pages, and apart from standard facts (duality of linear programming, covers with values 0, 1/2 and 1, the inequalities of Doob and Markov, the bound for C_4).

The program code/cycles_side.py builds the colourings of Theorem D(a) and (b) completely for some small cases and searches every colour for a copy of H by exact search; for Theorem D(c) it compares the numbers with those of (a) and (b), for k from 10 to 399 and seven lists of lengths. For Section 3 it tests, with exact fractions, the key step on random small graphs, the passage to covers with values 0, 1/2 and 1, and the probabilities in one step of the process, the last by listing all outcomes; it also checks the constants on a grid of values of eps. For Section 4 it finds, for a few small k, the largest number of points that covers without bad pairs allow. For Section 5 it tests the arithmetic on random parameters. Each of these tests is also run with a planted fault, which must be found. The program does not test Lemma 1 or Lemma 2 as a whole, and the small cases are far from the range of the theorems.

The text has not been peer reviewed, and no human expert has read it. Worked out with the help of an AI assistant.
