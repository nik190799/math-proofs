# R_k(C₄) ≤ k²+k+1-t for every t and all large k

R_k(C₄) is the least N such that every colouring of the edges of K_N with k colours has a one-coloured 4-cycle C₄.  
Previous upper bounds known to us: k²+k+1 for every k ≥ 2 (Chung 1974, Irving 1974), and k²+k-1 for even k ≥ 6  
(T. Li, Q. Lin, Acta Math. Appl. Sin. Engl. Ser. 41 (2025), 286-294).  

The proof gives no explicit value for k0(t). For an explicit range see [proof-quadrilaterals-all-k.md](proof-quadrilaterals-all-k.md).  

**Earlier work.** The bound on this page is not new. It follows, by averaging over the colours, from earlier and stronger bounds on the  
number of edges of a single C₄-free graph on q²+q+1-r points, for fixed r and all sufficiently large q: [derekblair/math-proofs, pull request 276](https://github.com/derekblair/math-proofs/pull/276)  
(merged 4 December 2026, filed under Erdős problem 552). We learned of that work after this page was first posted. The proof below is a separate one.  

**Theorem.** For each t ≥ 1 there is k0(t) such that for k ≥ k0(t) (any parity) every C₄-free graph on n = k²+k+1-t points has sum (k+1-d(v)) > t(k+1). Hence R_k(C₄) ≤ k²+k+1-t.  

*Proof of the last sentence.* In a k-colouring of K_n without monochromatic C₄ the numbers k+1-d_c(v), summed over the colours c, give k(k+1)-(n-1) = t at each v. So the mean over colours of the total is tn/k = t(k+1) - t(t-1)/k ≤ t(k+1), and some colour violates the first statement.  

**External results.** (Baer) a polarity of a projective plane of order k has at least k+1 absolute points. (de Bruijn-Erdős) if s ≥ 2 points are not all on one line and each pair is on exactly one line, there are at least s lines.  

**Notation.** δ(v) = k+1-d(v). L, F, H: δ > 0, = 0, < 0 ("low", "full", "high"). P = Σ_L δ, Q = Σ_H |δ|, a = P-Q, X = Σ_L δ².  
S(v) = sum of δ over N(v). M(v) = set of w ≠ v with no common neighbour with v; m(v) = |M(v)|. "Codegree ≤ 1": two points have at most one common neighbour (C₄-free).  
Suppose a = t(k+1)-b with b ≥ 0. O(.) depends only on t; k is large.  

## Tools
**T1.** m(v) = k δ(v) + S(v) - t. *Proof.* sum over u in N(v) of (d(u)-1) = k d(v) - S(v) counts the points sharing a neighbour with v, i.e. n-1-m(v).  
**T2.** For u ≠ v: |N(v) ∩ M(u)| - |N(u) ∩ M(v)| = δ(u)-δ(v) if u,v are not adjacent, and 0 if they are.  
*Proof.* A² = J - I + Deg - M (A adjacency, Deg the degree matrix, M the matrix of "in M"). A commutes with A², so AM-MA = (AJ-JA) + (A Deg - Deg A); the (v,u) entry is d(v)-d(u) + A_vu (d(u)-d(v)).  
**T3.** With B = sum of m over F ∪ H, S_LL = sum over u in L of the δ-sum of its low neighbours, f(h) = number of non-low neighbours of h:  
 B + S_LL + Σ_L (δ²-t) + Σ_H |δ(h)| f(h) = t(k+t) - (k+1)b + Q.  
*Proof.* By T1, Σ_V m = ka + sum δ d - tn = (2k+1)a - Σ_V δ² - tn (‡), and Σ_L m = kP + Σ_L S - t|L|, where Σ_L S = S_LL - Σ_H |δ(h)|(k+1+|δ(h)|-f(h)).  
Subtract, use P = a+Q, (k+1)a = t(k+1)²-(k+1)b and t(k+1)² - tn = t(k+t).  

## Step 1: Q = O(1); P, X, |L|, B = O(k)
All terms on the left of T3 except -t|L| are ≥ 0 and |L| ≤ P, so X ≤ t(k+t) + Q + tP. Also P = a+Q ≤ t(k+1)+Q. From (‡) ≥ 0: a > 0 and sum δ² ≤ (2k+1)a ≤ 2t(k+1)².  
For h in H, m(h) ≥ 0 gives k|δ(h)| ≤ s(h) := δ-sum of the low neighbours of h. Squaring and adding, with codegree ≤ 1 and low degrees ≤ k: k² Σ_H δ² ≤ P² + kX. So  
 Q ≤ Σ_H δ² ≤ P²/k² + X/k. (1)  
Suppose Q ≥ Ck. With η = 2t/C: P ≤ (1+η)Q and X = O(Q), so (1) gives 1 ≤ (1+η)² Q/k² + O(1/k), i.e. Q ≥ (1-η')k², η' small when C and k are large.  
By Cauchy and (1), |H| ≥ Q²/Σ_H δ² ≥ 1/((1+η)²/k² + O(1/(kQ))) ≥ (1-η')k². So |L| ≤ 2η'k² and X ≥ P²/|L| ≥ Q²/|L| ≥ (1-η')² k²/(2η') > 2t(k+1)² for η' small in terms of t: contradiction.  
So Q < Ck, hence P, X, |L| = O(k), by (1) Q = O(1), and by T3 B ≤ t(k+t)+Q+t|L| = O(k).  

## Step 2: H is empty; the good points V0
V0 = {v : δ = 0, m = 0}, W = V minus V0. W lies in L ∪ H ∪ {full, m ≥ 1}, so |W| ≤ |L|+Q+B = O(k).  
For v in V0, u ≠ v, T2 gives |N(v) ∩ M(u)| = δ(u) if u is not adjacent to v, 0 if it is. (2)  
A high u has degree k+1+O(1) < |V0|-1, so it has a non-neighbour v in V0 and (2) gives a negative size. So **H is empty**, all degrees are ≤ k+1, P = a ≤ t(k+1). By T1, S(v) = t for v in V0.  

## Step 3: bounded junk Z
ε = 1/(10t). Z = points with ≥ ε k neighbours in W, or with S ≥ ε k. max δ ≤ √X = O(√k).  
|Z| = O(1): r points of the first kind have r ε k - r² ≤ |W| = O(k); r points of the second kind have r ε k ≤ P + r² O(√k). Take r a large constant: contradiction.  
If x in M(u), u full, then x has no neighbour v in V0 (v = u: M(u) is empty; v ~ u: common neighbour; v not ~ u: (2) gives 0). So N(x) lies in W, and d(x) ≥ k-O(√k) ≥ ε k gives x in Z. Thus  
 M(u) is inside Z for u full; hence M(u) is inside L for every u outside Z. (3)  
For u low, outside Z, take v in V0 not adjacent to u: δ(u) = |N(v) ∩ M(u)| ≤ |N(v) ∩ L| ≤ S(v) = t.  

## Step 4: almost all low points have δ = 1
L1 = L minus Z, V1 = V0 minus Z minus N(Z), so |V1| = k²-O(k). For v in V1, T(v) := N(v) ∩ L lies in L1. For x in L1, g(x) := |N(x) ∩ V1| ≤ k.  
(i) For u in L1, by (2) and (3) each of the ≥ |V1|-k points v of V1 not adjacent to u has exactly δ(u) neighbours in M(u) ∩ L1. So k|M(u) ∩ L1| ≥ δ(u)(|V1|-k), |M(u) ∩ L1| ≥ δ(u)k - O(1).  
(ii) t|V1| = Σ_{V1} S = Σ_{L1} δ g and Σ_{L1} δ ≤ t(k+1): so Σ_{L1} δ = tk+O(1) and Σ_{L1} δ(k-g) = O(k), so Σ_{V1}|T(v)| = Σ_{L1} g = k|L1|-O(k).  
(iii) Ordered pairs of L1 having no common neighbour, or both lying in one T(v), are disjoint kinds:  
 |L1|² ≥ Σ_{L1}|M(u) ∩ L1| + Σ_{V1}(|T|²-|T|) ≥ tk² - O(k) + (k|L1|-O(k))²/|V1| - k|L1| ≥ tk² + |L1|² - k|L1| - O(k), as |V1| ≤ k²+k and |L1| = O(k).  
So |L1| ≥ tk-O(1), Σ_{L1}(δ-1) = O(1): only O(1) points outside Z have δ ≥ 2. **Add them to Z**, redefine L1, V1, T, g by the same formulas.  
Now, with new O(1): |Z| = O(1); (3) holds; δ is 0 or 1 outside Z; |T(v)| = S(v) = t for v in V1; k-O(1) ≤ |M(u) ∩ L1| ≤ m(u) = k+S(u)-t ≤ (1+ε)k for u in L1;  
and for x in L1, g(x) ≥ k - ε k - 2|Z| ≥ (1-2ε)k (discard neighbours in W, in Z, in N(Z)).  

## Step 5: t classes
For u in L1, C_u = (M(u) ∩ L1) ∪ {u}; k-O(1) ≤ |C_u| ≤ (1+ε)k+1; x in C_u iff u in C_x.  
**|T(v) ∩ C_u| = 1 for all v in V1**: by (2), (3) if v is not adjacent to u; if adjacent, u in T(v) and N(v) ∩ M(u) is empty.  
If C_u ≠ C_w then |C_u ∩ C_w| ≤ 4 ε k: say x in C_u minus C_w (else swap). For each of the g(x) points v in V1 adjacent to x, T(v) meets C_u only in x, so it meets C_w in a point y of C_w minus C_u. Different v give different y (codegree of x,y).  
So |C_w minus C_u| ≥ (1-2ε)k and |C_u ∩ C_w| ≤ 3 ε k+1.  
Let w in C_u, w ≠ u. Take v in V1 adjacent to u, T(v) = {l_1 = u,...,l_t}. Each x in L1 has exactly one l_i in C_x, i.e. lies in exactly one C_{l_i}. So some |C_w ∩ C_{l_i}| ≥ (k-O(1))/t > 4 ε k, C_w = C_{l_i}. As w lies in C_w and in C_{l_1}, i = 1: C_w = C_u.  
So the sets C_u are the classes X_1,...,X_s of a partition; each T(v) meets each class exactly once and |T(v)| = t, so s = t. Two points of L1 lack a common neighbour iff they are in the same class.  

## Step 6: near-plane
Points: V′ = V minus Z. Lines (indexed family): N(x) ∩ V′ for x in V, and X_1..X_t: k²+k+1 lines. Put c = t+|Z| = O(1), c ≥ 1; |V′| = k²+k+1-c.  
*Two points of V′ lie on exactly one line:* the N(x) through both number 1 or 0; if 0, by (3) both are low, so both in L1 and in one class; if 1 they are in no common class.  
*Each point of V′ is on exactly k+1 lines:* k+1-δ(v) sets N(x), plus one class iff δ(v) = 1.  
A line l misses some point p (sizes ≤ (1+ε)k+1), and the lines from p to l are distinct, so |l| ≤ k+1. Put def(l) = k+1-|l| ≥ 0, D(l) = set of lines disjoint from l.  
(a) |D(l)| = k²+k-k|l| = k def(l). (b) A point off l is on exactly k+1-|l| = def(l) lines of D(l).  
(c) sum of def over the lines on p is c, since sum (|l|-1) = |V′|-1 there. (d) sum of def over all lines is (k+1)(k²+k+1)-(k+1)|V′| = c(k+1).  
By (d) some line has def 0; by (a) it meets every line; so no line is empty, and by (c) def ≤ c for all lines. By (a) a line of def 0 is in no D(l).  

## Step 7: classes of deficient lines
Let Lam = lines with def ≥ 1, N = |Lam| ≤ c(k+1), T(p) = lines of Lam on p. Then D(l) lies in Lam, sum |D(l)| = ck(k+1), Σ_p |T(p)| = Σ_Lam |l| = (k+1)N-c(k+1) = kN+O(k). Ordered pairs of distinct lines of Lam:  
 N²-N = ck(k+1) + Σ_p (|T|²-|T|) ≥ ck² + N² - kN - O(k), so N ≥ ck-O(1) and by (d) Σ_Lam (def-1) = O(1). Let Lam1 = lines of def 1 and Lam2 = lines of def ≥ 2, |Lam2| = O(1).  
For l in Lam1, C_l = (D(l) ∩ Lam1) ∪ {l}; k+1-O(1) ≤ |C_l| ≤ k+1. P1 = points on no line of Lam2. For p in P1, T(p) consists of c lines of Lam1 (by (c)) and meets each C_l exactly once (by (b) if p is off l; if p is on l only l counts).  
A line of Lam1 has ≥ k-O(1) points in P1. As in Step 5 (two lines now share at most one point): C_l ≠ C_l' implies |C_l ∩ C_l'| = O(1); and as (k-O(1))/c > O(1), the C_l form a partition Y_1..Y_c of Lam1, each T(p), p in P1, having one line in each. Two lines of Lam1 are disjoint iff they are in one class.  

## Step 8: completion to a projective plane
For l in Y_i, by (a),(b) {l} ∪ D(l) is a partition of V′ into k+1 lines. It contains Y_i. For l, l' in Y_i the two partitions agree: y in D(l') is l, or is disjoint from the member l of the same partition. Call it P_i (k+1 lines, all in Lam). Its def-1 lines are exactly Y_i.  
*A line y is in exactly def(y) of the P_i.* def 0: none. def 1: only its own. def ≥ 2: take p in P1 off y; T(p) = {l_1,...,l_c}, l_i in Y_i; exactly def(y) of these miss y (by (b); all lines of D(y) are in Lam), and l_i misses y iff y in P_i.  
*|P_i ∩ P_j| = 1 for i ≠ j.* Take l in Y_i. It is not in P_j. Its k points lie on k different lines of the partition P_j, so exactly one line of P_j misses l. The lines of P_j in P_i are those (all differ from l) that miss l.  
Add points z_1..z_c, z_i on exactly the lines of P_i. Now there are k²+k+1 points; every line has |l|+def(l) = k+1 points; two points are on exactly one line (old-old: Step 6; z_i-old: P_i is a partition; z_i-z_j: just shown).  
So each point is on (k²+k)/k = k+1 lines, and a line l meets (k+1)k = all other lines, each once: a projective plane of order k.  

## Step 9: symmetry
Order the lines as N(x), x in V′, then the other c. Incidence matrix I = [A0 E; G D]: A0 is the adjacency matrix on V′, symmetric with zero diagonal; E, G, D have sizes |V′| x c, c x |V′|, c x c. I I^T = I^T I = kI+J, so A0² + E E^T = kI+J = A0² + G^T G.  
So the pairs of V′ not covered by a column of A0 are covered exactly once by the columns of E, and also exactly once by the rows of G. As a line has at most c new points and a new point is on at most c of the last c lines, each such set has size ≥ k+1-c > c.  
Let K be a column set of E. The c rows of G cover each pair in K exactly once; if K were in no single row set, de Bruijn-Erdős would give ≥ |K| > c rows. So K lies in a row set K' and likewise K' lies in a column set K''. K and K'' share ≥ 2 points, so K = K'' = K'. Distinct columns are distinct sets, so after renumbering the z_i, G = E^T.  
Top right blocks: A0 E + E D^T = J = A0 E + E D, so E(D-D^T) = 0. E^T E has diagonal > c and off-diagonal entries in {0,1}, so it is diagonally dominant and nonsingular. So D = D^T.  
So I is symmetric: "i-th point <-> i-th line" is a polarity. Its absolute points are the 1s on the diagonal of I; none in V′, so at most c = O(1). Baer gives ≥ k+1 > c. Contradiction. QED  

This is a proof by hand; no computer check is needed. Not peer reviewed. Not formalised in Lean.  
