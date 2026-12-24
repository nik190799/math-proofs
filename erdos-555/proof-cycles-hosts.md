# One-colour cycles of length 2n in complete bipartite and complete multipartite graphs of any shape

## 1. Results

Graphs are finite and simple. For a graph H write e(H) for its number of edges and |H| for its number of points. "log" is the natural logarithm, and e = 2.718... when it stands alone. C_2n is the cycle with 2n edges. K_{A,B} is the complete bipartite graph with sides of A and B points. A *complete multipartite graph* is given by a partition of its points into parts; two points are joined if and only if they lie in different parts. R_k(C_2n) is the least N such that every colouring of the edges of the complete graph on N points with k colours contains a C_2n of one colour, that is, with all edges of the same colour.

Throughout, k is the number of colours, n ≥ 2 is an integer, and m = n-1. Other letters that are introduced inside a numbered subsection are used only there; K and T keep their meaning throughout Section 2. The number T of Section 2 has nothing to do with the label (T).

We ask: which of these host graphs can be coloured with k colours without a C_2n of one colour? The answer, for many colours and not too short cycles, depends only on the number of edges per point of the host.

**The tool.** The upper sides rest on one theorem, which is proved on the companion page "Cycles of length exactly 2n in graphs with more than (1+eps) n N edges" (proof-cycles-long.md, Theorem 1). We use it as a black box:

(T) Let 0 < ε ≤ 1, let G be a graph with N points, n ≥ 2, e(G) > (1+ε)nN and n ≥ C(ε)·log N, where C(ε) = 10^11/ε^5. Then G contains a cycle of length exactly 2n.

In the condition on n, N may be replaced by any upper bound for N.

**Theorem A (two parts).** Let 1 ≤ A ≤ B, k ≥ 1, n ≥ 2, and let the edges of K_{A,B} be coloured with k colours.

(a) *Forced.* Let k ≥ 2, 0 < ε ≤ 1 and n ≥ C'(ε)·log k, where C'(ε) = 10^16/ε^6. If AB/(A+B) > (1+ε)kn, then every such colouring has a C_2n of one colour.

(b) *Avoidable.* If A ≤ k(n-1), or if AB/(A+B) ≤ (k - 4√k)(n-1), then some such colouring has no C_2n of one colour. This holds for all k ≥ 1 and n ≥ 2, long cycles or short. (The second condition says something only for k > 16.)

(c) *Very long second side.* If A ≥ k(n-1)+1 and B > (n-1)·k·binom(k(n-1)+1, n), then every such colouring has a C_2n of one colour. This holds for all k ≥ 1 and n ≥ 2. So, with B unbounded, the least A that forces a C_2n is exactly k(n-1)+1.

**Corollary A.** Let k → ∞ and n/log k → ∞. Then the threshold is AB/(A+B) = (1+o(1))kn, uniformly in the shape: for every fixed ε in (0,1) and all large k, a C_2n of one colour is forced if AB/(A+B) ≥ (1+ε)kn, and can be avoided if AB/(A+B) ≤ (1-ε)kn. In other words, for A = (1+x)kn with x > 0 fixed, the least B is (1+o(1))·((1+x)/x)·kn (for x > 1 this B is smaller than A; here A ≤ B is not assumed). For A = B the threshold is A = (2+o(1))kn.

**Theorem B (many parts).** Let H be a complete multipartite graph with at least two parts, of any number and any sizes (parts of size 1 are allowed, so complete graphs are included), and let ρ = e(H)/|H|. Let k ≥ 2 and n ≥ 2.

(a) If 0 < ε ≤ 1, n ≥ C'(ε)·log k with C'(ε) = 10^16/ε^6, and ρ > (1+ε)kn, then every colouring of the edges of H with k colours has a C_2n of one colour.

(b) If ρ ≤ (1 - 20·(log k/k)^{1/3})·k(n-1), then some colouring of the edges of H with k colours has no C_2n of one colour. (This says something only for k > 8000·log k.)

So for k → ∞ and n/log k → ∞ the threshold is e(H)/|H| = (1+o(1))kn. For the complete graph K_N this number is (N-1)/2, which gives R_k(C_2n) = (2+o(1))kn, the result of the companion page. For K_{A,B} it is AB/(A+B).

**Theorem C (blow-ups).** For a graph F and an integer t ≥ 1 let F[t] be the *t-blow-up* of F: every point of F becomes a set of t points, called a *block*, without edges inside, and every edge of F becomes a complete bipartite graph between the two blocks. Let F have f ≥ 2 points and at least one edge, let ρ(F) be the maximum of e(F')/|F'| over the nonempty subgraphs F' of F, and let χ be the least number of colours for the edges of F[n-1] without a C_2n of one colour.

(a) If 0 < ε ≤ 1 and n ≥ C(ε)·log(nf), then χ ≥ (1 - 1/n)·ρ(F)/(1+ε).

(b) If r ≥ ρ(F) is an integer with r ≥ 64·log f, then χ ≤ r·(1 + 9·(log f/r)^{1/3}). This holds for all n ≥ 2.

So χ = (1+o(1))·ρ(F) if ρ(F)/log f → ∞ and n/log f → ∞.

**Remarks.**

- *Fixed number of colours.* Corollary A uses k → ∞. For k = 1 its statement is false: with A = B the least A is n, not 2n. For a fixed number k ≥ 2 of colours, A = B and n → ∞, better bounds than ours are known. Bucic, Letzter and Sudakov (arXiv 1901.05834) proved that the least A = B is (5+o(1))n for k = 4 and at most (2k-3+o(1))n for every fixed k ≥ 4, with a slightly better bound for larger k; they quote the lower bound (2k-4)n for k ≥ 5 from DeBiasio, Gyárfás, Krueger, Ruszinkó and Sárközy. Our contribution is about k growing together with n, and about shapes that are not balanced. For comparison, 3.1 and 3.2 below (with g = k-2, s = 1, p = q = 2) avoid a C_2n at A = B = max(k, 2k-4)·(n-1), while Theorem A(a) needs A > (2+2ε)kn.
- *Short cycles.* Some condition on n is needed for balanced shapes: if 2e·n·(AB/k²)^{n-1} ≤ k, then a colouring without a C_2n of one colour exists (Section 5). For A = B = ckn with a fixed c > 2 this holds for n ≤ (1/2-o(1))·log k/log log k. So for balanced shapes the condition of Corollary A is best possible up to a factor of order log log k. For B unbounded no condition is needed, by (c).
- *The window k(n-1) < A ≤ (1+o(1))kn.* If A/(kn) → 1, the least B is so large that B/(kn) → ∞; more is not said here. We do not know the size of the least B; (c) is a crude upper bound.

## 2. Upper sides

Put K = kn and T = ⌈4K/ε⌉.

**2.1 Cutting down.** *If AB/(A+B) > (1+ε)K and A' = min(A,T), B' = min(B,T), then A'B'/(A'+B') > (1+ε/3)K.*

*Proof.* For positive x and y, xy/(x+y) increases in x and in y, and it is less than min(x,y). Let A ≤ B. If B ≤ T, nothing is changed. If A ≥ T, the new value is T/2 ≥ 2K/ε > (1+ε/3)K. Let A < T < B. Then 1/A < 1/((1+ε)K), so

1/A' + 1/B' < (1/K)·(1/(1+ε) + ε/4).

And 1/(1+ε/3) - 1/(1+ε) = (2ε/3)/((1+ε/3)(1+ε)) ≥ (2ε/3)/(8/3) = ε/4. So 1/A' + 1/B' < 1/((1+ε/3)K). ∎

**2.2 The size of n.** *Let k ≥ 2 and n ≥ C'(ε)·log k. Then a graph G with |G| ≤ 2T and e(G) > (1+ε/3)n|G| contains a C_2n.*

*Proof.* Let C'' = C(ε/3) = 243·10^11/ε^5. By (T) it is enough that C''·log(2T) ≤ n. We have 2T ≤ 8K/ε + 2 ≤ (10/ε)kn, so log(2T) ≤ log(10/ε) + log k + log n. We show that C'' times each of the three terms is at most n/3.

- *log k.* 3C'' < 10^14/ε^5 < C'(ε), and n ≥ C'(ε)·log k.
- *log(10/ε).* The function ε·log(10/ε) increases on (0,1], so it is at most log 10 < 2.4. So 3C''·log(10/ε) < 2·10^14/ε^6. And n ≥ C'(ε)·log 2 > 6·10^15/ε^6.
- *log n.* The function y/log y increases for y ≥ e, and n ≥ y_0 = 6·10^15/ε^6. Here log y_0 < 37 + 6·log(1/ε), and ε·log y_0 < 37ε + 6/e < 40, since ε·log(1/ε) ≤ 1/e. So n/log n ≥ y_0/log y_0 > 6·10^15/(40·ε^5) = 1.5·10^14/ε^5 > 3C''. ∎

**Proof of Theorem A(a).** Keep only A' points of the first side and B' points of the second. Some colour has at least A'B'/k > (1+ε/3)n(A'+B') edges on these A'+B' ≤ 2T points. Use 2.2. ∎

**Proof of Theorem A(c).** Take k(n-1)+1 points of the first side. Each point y of the second side sends them at least n edges of one colour; choose such a colour and n ends of such edges. There are at most k·binom(k(n-1)+1, n) possible choices, so some n points y have made the same choice. They give a complete bipartite graph K_{n,n} of one colour, and this contains a C_2n. By 3.1 below, A = k(n-1) is not enough for any B. ∎

**Proof of Theorem B(a).** If |H| ≤ 2T, some colour has more than (1+ε)n|H| edges, and 2.2 applies. So let N = |H| > 2T. By 2.2 and the pigeonhole principle it is enough to find in H a complete bipartite graph K_{x,y} with x, y ≤ T and xy/(x+y) > (1+ε/3)K. Let N_1 be the size of a largest part V_1, and R = N - N_1.

- *N_1 ≥ T.* We have e(H) ≤ N_1R + R²/2 ≤ NR, so R ≥ ρ > (1+ε)K. H contains K_{N_1,R}. If R ≥ T, take K_{T,T}; its value is T/2 > (1+ε/3)K. If R < T, take K_{T,R}; then 1/T + 1/R < (1/K)(ε/4 + 1/(1+ε)), and the calculation in 2.1 applies.
- *N_1 < T.* All parts are smaller than N/2. The parts can be divided into two groups with at least N/3 points each: if a part has at least N/3 points, take it against the rest; otherwise add parts one by one until the sum is at least N/3, and it is then below 2N/3. Both groups have more than 2T/3 ≥ 8K/(3ε) points. Cut each of them to at most T points; both sizes still exceed 8K/(3ε), and so xy/(x+y) > 4K/(3ε) ≥ (1+ε/3)K. ∎

**Proof of Theorem C(a).** Let F' be a subgraph of F with e(F') = ρ(F)·|F'|. F'[m] has N = m|F'| < nf points and ρ(F)·m²·|F'| = ρ(F)·mN edges. If χ < ρ(F)·m/((1+ε)n), then in a colouring with χ colours some colour has more than (1+ε)nN edges, and (T) gives a C_2n. ∎

## 3. Lower side for two parts

A *star forest* is a graph all of whose components are stars; single points and single edges count as stars.

**3.0 From star forests to colourings.** *If the edges of F are divided into c star forests, then the edges of F[m] have a colouring with c colours and without a C_2n of one colour. If all edges inside the blocks are added to F[m], one more colour is enough.*

*Proof.* Each star becomes a complete bipartite graph one side of which is a single block of m = n-1 points, and different stars of one forest stay disjoint. A C_2n in a bipartite graph has n points on each side. The extra colour has components with m < 2n points. ∎

The same holds for every subgraph, so blocks may be smaller and edges may be missing.

**3.1 The case A ≤ km.** Cut the first side into at most k blocks of at most m points. An edge gets the number of the block of its first end. Every colour is a bipartite graph with a side of at most n-1 points, so there is no C_2n of one colour. ∎

**3.2 Construction.** *Let g, s, p, q ≥ 1 be integers with pq ≤ s(p+q). Then the edges of K_{gp,gq} can be divided into gs + min(p,q) star forests. So K_{A,B} has a colouring with gs + min(p,q) colours and without a C_2n of one colour whenever A ≤ gpm and B ≤ gqm.*

*Proof. Orientation.* K_{p,q} has an orientation in which all outdegrees are at most s. If q ≤ s, direct all edges from the p-side to the q-side; if p ≤ s, in the other direction. Let p, q > s. Read the points 0, ..., q-1 of the q-side cyclically, and let point i of the p-side, 0 ≤ i < p, send its edges to is, is+1, ..., is+s-1 (mod q). These ps heads are consecutive in the cyclic order, so every point of the q-side gets at least ⌊ps/q⌋ of them. All other edges are directed from the q-side to the p-side. The outdegrees there are at most p - ⌊ps/q⌋ = ⌈p - ps/q⌉ ≤ s, because p - ps/q ≤ s is the same as pq ≤ s(p+q).

*Colours.* Divide the gp points of the first side into groups P_1, ..., P_g of p points, and the other side into groups Q_1, ..., Q_g of q points. The colours are the pairs (d,i) with 1 ≤ d ≤ g and 1 ≤ i ≤ s, and min(p,q) extra ones.

For c ≠ d orient the edges between P_c and Q_d as above. An edge directed from u to v gets a colour (d,i), where d is the number of the group of its head v; the edges from u to heads in the same group get different values i. This is possible, as there are at most s of them.

Consider the colour (d,i). All its heads are in P_d ∪ Q_d, and all its tails are outside P_d ∪ Q_d, since c ≠ d. A tail lies on one of the two sides, so its heads in P_d ∪ Q_d all lie in one group, Q_d or P_d. So each tail has only one edge of colour (d,i), and this colour is a star forest with centres among the heads.

The edges between P_c and Q_c, c = 1, ..., g, form g disjoint copies of K_{p,q}. Each is the union of min(p,q) stars; use the min(p,q) extra colours for all copies together. The second sentence follows from 3.0. ∎

*Example.* s = 1 and p = q = 2 give A = B = 2g(n-1) with g+2 colours.

**3.3 Proof of Theorem A(b).** By 3.1 let A > km. Put δ = 4/√k and suppose AB/(A+B) ≤ (1-δ)km. As the left side is positive, k > 16. Let

g = ⌈√k⌉ - 2 ≥ 3, s = ⌊k/(g+2)⌋ ≥ 1, p = ⌈A/(gm)⌉, q = ⌈B/(gm)⌉.

So p ≤ q, A ≤ gpm and B ≤ gqm. Since B ≥ A > km, we have p < A/(gm) + 1 < (A/(gm))(1+g/k), and the same for q and B. So

1/p + 1/q > (gm/(1+g/k))·(A+B)/(AB) ≥ (gmk/(k+g))·1/((1-δ)km) = g/((1-δ)(k+g)).

On the other hand s ≥ (k-g-1)/(g+2), and so

gs ≥ g(k-g-1)/(g+2) = k - 2k/(g+2) - g(g+1)/(g+2) ≥ k - 2k/(g+2) - g.

With h = g+2 = ⌈√k⌉ we have 2g + 2k/h ≤ 2(√k+1) - 4 + 2√k < 4√k = δk. So gs ≥ k + g - δk ≥ (1-δ)(k+g). Together, 1/p + 1/q ≥ 1/s, that is, pq ≤ s(p+q).

Finally p ≤ q gives pq ≤ 2sq, so p ≤ 2s, and 3.2 uses gs + p ≤ (g+2)s ≤ k colours. ∎

**Proof of Corollary A.** As n/log k → ∞, we have n → ∞, so (k-4√k)(n-1) = (1-o(1))kn; and for each fixed ε, n ≥ C'(ε/2)·log k from some point on. Now use Theorem A(a) with ε/2 in place of ε, and (b). For A = (1+x)kn, AB/(A+B) = λkn means B = λ(1+x)kn/(1+x-λ), which tends to ((1+x)/x)·kn when λ → 1. ∎

## 4. Lower side for blow-ups and for many parts

**4.1 Proposition.** *Let F be a graph with f ≥ 2 points, and let r ≥ ρ(F) be an integer with r ≥ 64·log f. Then the edges of F can be divided into at most r·(1 + 9·(log f/r)^{1/3}) star forests.*

*Proof.* If r ≥ f-1, order the points and give each edge the number of its first end: these are f-1 star forests. So let r ≤ f-2.

*Orientation.* F has an orientation with all outdegrees at most r. Each edge has to choose one of its ends as tail, and each point may be chosen r times. A set of edges whose ends form the set U has at most e(F[U]) ≤ ρ(F)|U| ≤ r|U| members, where F[U] is the subgraph of F on U. So this is Hall's condition.

*Groups.* Let L = log f, u = (L/r)^{1/3} ≤ 1/4, g = ⌈1/u⌉ ≤ 1.25/u, ζ = 3·(gL/r)^{1/2} ≤ 3·(1.25)^{1/2}·u ≤ 3.36u < 1, and s = ⌊(1+ζ)r/g⌋. As 64L ≤ r < f, g ≤ 1.25·(f/L)^{1/3} < f. Put every point into one of g groups, independently and uniformly. For a point v and a group d, the number of heads of v in group d is binomial with at most r trials and success probability 1/g. By Chernoff's bound, a binomial variable with r trials and success probability 1/g, whose mean is r/g, is at least (1+ζ)r/g with probability at most exp(-ζ²r/(3g)); with fewer trials the probability is not larger. This bound is exp(-3L) = f^{-3}. There are gf < f² pairs (v,d), so for some choice of the groups every point has at most s heads in every group. Fix this choice.

*Colours.* Edges between different groups: an edge directed from v to w gets a colour (d,i), where d is the group of w and i ≤ s is different for the different heads of v in group d. As in 3.2, the heads of colour (d,i) are in group d, its tails are not, and each tail has one edge of this colour. So this is a star forest. Together these are gs colours.

Edges inside the groups: the outdegrees are at most s, so these edges split into s graphs F_1, ..., F_s with outdegrees at most 1. Every subgraph of F_i has at most as many edges as points, so it has a point of degree at most 2. So the points of F_i can be coloured with 3 auxiliary colours such that adjacent points differ. Give the edge from v to w in F_i the colour (i, auxiliary colour of w). In such a class no head is a tail, and each tail has one edge: a star forest. Together these are 3s colours.

*Sum.* (g+3)s ≤ r(1+3/g)(1+ζ) ≤ r(1+3u)(1+3.36u) ≤ r(1+9u), as u ≤ 1/4. ∎

**Proof of Theorem C(b).** This is 4.1 with 3.0. For the last sentence of Theorem C take r = ⌈ρ(F)⌉. As f ≥ 2, the condition ρ(F)/log f → ∞ forces ρ(F) → ∞, so r = (1+o(1))ρ(F), and r ≥ 64·log f from some point on; this gives the upper side. As ρ(F) < f, also f → ∞, so n → ∞ and log n/n → 0. Hence n ≥ C(ε)·log(nf) from some point on for every fixed ε, and (a) gives the lower side. ∎

**4.2 Proof of Theorem B(b).** Let δ = 20·(log k/k)^{1/3} and ρ ≤ (1-δ)km. As ρ > 0, δ < 1, so k > 8000·log k. Let N = |H|, V_1 a largest part, N_1 its size, and R = N - N_1.

*Case 1: R ≤ (k-1)m.* Cut the points outside V_1 into at most k-1 sets D_1, D_2, ... of at most m points. The edges from D_i to V_1 and to later sets get colour i: this is a bipartite graph with a side D_i of at most m points. The edges inside the sets D_i get colour k; the components of this colour have at most m points. No colour has a C_2n.

*Case 2: R > (k-1)m.* First, N is not too large. H has at least N_1R edges, so ρ ≥ R(1-R/N) and 1 - R/N ≤ ρ/R < (1-δ)k/(k-1). So R/N > (δk-1)/(k-1) ≥ δ/2. Every degree in H is at least R, so ρ ≥ R/2. Together N < 2R/δ ≤ 4ρ/δ < 4km/δ.

Add fewer than m points to V_1, so that the number of points becomes fm with an integer f. Call the new graph H'; it contains H. The new points have degree R ≤ N, so e(H')/N ≤ (e(H) + mR)/N ≤ ρ + m, and all the more e(H')/|H'| ≤ ρ + m. Further f ≥ 2, because fm ≥ N > (k-1)m, and f < 4k/δ + 1 < k², since δk > 20·k^{2/3}.

Order the points of H' so that each part is an interval, and cut this order into f blocks of m consecutive points. Let F be the graph on the blocks in which two blocks are joined if H' has an edge between them.

*Claim: ρ(F) ≤ ρ/m + 3.* Let S be a set of σ ≥ 1 blocks, and let x_i·m be the number of points of the i-th part of H' in the blocks of S; the sum of the x_i is σ. At most two blocks meet the i-th part without lying inside it, so t_i ≥ x_i - 2 blocks of S lie inside it. These are pairwise not joined in F. We have t_i(t_i-1) ≥ x_i² - 5x_i: for x_i ≤ 5 the right side is not positive, and for x_i > 5, t_i(t_i-1) ≥ (x_i-2)(x_i-3). So the number of edges of F inside S is at most

½(σ² - σ - Σ_i(x_i² - 5x_i)) = ½(σ² - Σ_i x_i²) + 2σ = e(H'_S)/m² + 2σ,

where H'_S is the part of H' on the blocks of S; it has σm points.

Deleting points from H' does not raise the number of edges per point. Indeed, let J be a complete multipartite graph (or a graph without edges) and J_1 the size of its largest part. The least degree of J is |J| - J_1, and e(J) ≤ J_1(|J|-J_1) + (|J|-J_1)²/2 ≤ |J|(|J|-J_1). So every degree is at least e(J)/|J|, and deleting any point does not raise e(J)/|J|. Hence e(H'_S)/(σm) ≤ e(H')/|H'| ≤ ρ + m, and S spans at most σ·((ρ+m)/m + 2) edges of F. This is the claim.

Let X = k^{2/3}(log k)^{1/3}, so δk = 20X. Let r = ⌈(1-δ)k + 3 + 128·log k⌉. Then r ≥ ρ(F), and r ≥ 128·log k ≥ 64·log f. As k/log k > 8000, 128·log k ≤ 0.32X. So r ≤ k - 20X + 0.32X + 4 < k, and by 4.1 F splits into at most

r + 9·(log f)^{1/3}·r^{2/3} ≤ k - 19.68X + 4 + 9·2^{1/3}·X < k - 1

star forests. By 3.0, F[m] together with all edges inside the blocks has a colouring with k colours and without a C_2n of one colour. This graph contains H. ∎

## 5. Short cycles

*If 2e·n·(AB/k²)^{n-1} ≤ k, then K_{A,B} has a colouring with k colours and without a C_2n of one colour.*

*Proof.* Colour the edges at random, uniformly and independently. A given C_2n has one colour with probability k^{1-2n}. An edge lies in at most (AB)^{n-1} cycles C_2n, so at most 2n(AB)^{n-1} cycles C_2n share an edge with a given one, itself included; the event for a given cycle is mutually independent of the events of all the others. The symmetric local lemma needs e·k^{1-2n}·2n(AB)^{n-1} ≤ 1, which is the hypothesis. ∎

For A = B = ckn the condition is 2e·n·(cn)^{2n-2} ≤ k. The argument is standard, and we claim no novelty for it.

## 6. What has been checked

The proofs are complete apart from (T), which is proved on the companion page, and from the quoted facts: Hall's theorem, Chernoff's bound and the local lemma. We did not find Theorem A(a), the second condition in Theorem A(b), Theorem B or Theorem C in the literature, but our search was limited. The colouring of 3.1 and the counting in Theorem A(c) are standard arguments, and we claim no novelty for them.

The program code/cycles_hosts.py builds the colourings of 3.1, 3.2 and both cases of 4.2 for small cases and searches every colour completely for a C_2n; it tests the choice of g, s, p, q in 3.3 and the cutting down in 2.1 and in the proof of Theorem B(a) on many shapes with exact arithmetic; it compares both sides of the claim in 4.2 for all sets of blocks of small random hosts; it splits random graphs into star forests in the way of 4.1; it checks Theorem A(c) for n = 2 and k = 2, where it says that K_{3,7} is forced, and finds a colouring for K_{3,6}; and it checks the constants of 2.2 and 4.2 at sample values. Each test is also run with a planted fault, which must be found. For case 2 of 4.2 it chooses the numbers r, g and s by search, not by the formulas of the proof, and tests only that no colour contains a C_2n, not that k colours are enough. The program does not test (T), Theorem A(a) or Theorem B(a) for real graphs, the probability estimate in 4.1, or Theorem B(b) for the real range k > 8000·log k; there everything rests on the proofs.

The text has not been peer reviewed, and no human expert has read it. Worked out with the help of an AI assistant.
