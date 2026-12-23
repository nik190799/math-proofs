# R_k(C₄) ≤ k²+k-1 for every odd k ≥ 7

R_k(C₄) is the least N such that every colouring of the edges of K_N with k colours has a one-coloured 4-cycle C₄.  
Upper bounds by others known to us: k²+k+1 for every k ≥ 2 (Chung 1974, Irving 1974), and k²+k-1 for even k ≥ 6  
(T. Li, Q. Lin, Acta Math. Appl. Sin. Engl. Ser. 41 (2025), 286-294).  
For k ≥ 36 the bound below also follows from Theorem 5 of J. Davies, [Completing rectangle-free arrays to projective planes](https://hexagonmath.org/pdf/2612.04037) (preprint, 18 December 2026), together with Baer's theorem. That work is earlier; the part not covered by it is odd k from 7 to 35.  

**Theorem.** Let k ≥ 7 be odd, n = k²+k-1. Every C₄-free graph on n points has σ := Σ_v (k+1-d(v)) ≥ 2k+2. Hence R_k(C₄) ≤ k²+k-1.  

*Proof of the last sentence.* In a k-colouring of K_n without a one-coloured C₄, Σ_c (k+1-d_c(v)) = k(k+1)-(n-1) = 2 for each v. So the k totals add to 2n = 2k²+2k-2 < k(2k+2), and some colour has total ≤ 2k+1.  
A total is n(k+1)-2e, which is even as k+1 is even. So that colour has total ≤ 2k, against the theorem.  

## Notation
δ(v) = k+1-d(v). L, F, H: δ > 0, = 0, < 0. P = Σ_L δ, Q = Σ_H |δ|, l = |L|, r = |H|. S(v) = sum of δ over N(v). M(v) = {w ≠ v : v, w have no common neighbour}, m = |M|. T(v) = |N(v) ∩ L|.  
V0 = {v : δ = 0, m = 0}, g0(x) = |N(x) ∩ V0|. f(h) = number of non-low neighbours of h, F' = Σ_H f. B = sum of m over F ∪ H. S_LL = sum over u in L of the δ-sum of its low neighbours.  
Two points have at most one common neighbour ("codegree ≤ 1"). **Suppose σ = P-Q ≤ 2k.** σ is even, so P-Q = 2k+2-b with b ≥ 2 even.  

**T1.** m(v) = k δ(v)+S(v)-2. [sum over N(v) of (d(u)-1) = k d(v)-S(v) = n-1-m(v).]  
**T2.** For u ≠ v, |N(v) ∩ M(u)|-|N(u) ∩ M(v)| is δ(u)-δ(v) if u, v are not adjacent, 0 if they are. [A commutes with A² = J-I+Deg-M; take entry (v,u).]  
**T3.** B+S_LL+Σ_L δ²+Σ_H |δ|f = 2(k+2)-(k+1)b+Q+2l.  
[T1: Σ_V m = (2k+1)(P-Q)-Σ_V δ²-2n, and Σ_L m = kP+S_LL-Σ_H |δ|(k+1+|δ|-f)-2l. Subtract; 2(k+1)²-2n = 2(k+2).]  

## Step 0: parity
Let u in L with δ(u) odd. Then d(u) is odd. N(u) spans a matching, so some x in N(u) is unmatched, that is x in M(u). If x is low, it gives ≥ 1 to the term of u in S_LL; if not, u in M(x) gives the entry (x,u) of B. Different u give different contributions.  
So W := B+S_LL-#{u in L : δ(u) odd} ≥ 0. Put c(δ) = δ²-2+[δ odd], so c = 0, 2, 8, 14, ... for δ = 1, 2, 3, 4, ... T3 becomes  
 **(K)** Σ_L c(δ)+Σ_H |δ|f+W = 2k+4-(k+1)b+Q ≤ 2+Q.  
Note c(δ) ≥ 2(δ-1).  

## Step 1: Q ≤ 4
Suppose r ≥ 1. For h in H let j = |δ(h)|, e(h) = sum of (δ-1) over its low neighbours. Its low neighbours have δ-sum k+1+j-f(h)+e(h), so T1 gives 0 ≤ m(h) ≤ e(h)-f(h)-(k-1)(j-1).  
For u in L let x_u be the number of its high neighbours; if δ(u) ≥ 2 then x_u ≤ d(u) ≤ k-1. Put E = Σ_L (δ-1) = P-l. Summing over H,  
 (k-1)(Q-r)+F' ≤ Σ_L (δ-1)x_u ≤ (k-1)E. By (K), 2E ≤ Σ_L c ≤ 2+Q-F'. This gives  
 (i) E ≥ Q-r, so l = P-E ≤ 2k+Q-(Q-r) = 2k+r; also l ≤ 2k+Q and l ≤ n-r;  
 (ii) F'(k+1)/(k-1) ≤ 2r+2-Q. With Q ≥ r: Q ≤ 2r+2, F' ≤ r+1, and Q-F' ≥ 2Q-2r-2 ≥ -2.  
Let X = Σ_L x_u = Σ_H (d-f) = r(k+1)+Q-F'. By codegree ≤ 1, Σ_L x_u(x_u-1) ≤ r(r-1).  
*r = 1:* Q ≤ 4 by (ii).  
*2 ≤ r ≤ 2k-2:* x(x-1) ≥ 2x-2 gives r(r-1) ≥ 2X-2l ≥ 2r(k+1)-2F'-4k, so F' ≥ r(k+1)-2k-r(r-1)/2.  
 r = 2: F' ≥ 1, so (ii) gives Q < 5. r ≥ 3: with F' ≤ r+1 we get r(r-1)/2+1-(r-2)k ≥ 0. This is convex in r and equals 4-k < 0 at r = 3 and at r = 2k-2. Contradiction.  
*r ≥ 2k-1:* X ≥ r(k+1)-2 ≥ rk. Cauchy: X² ≤ l(X+r(r-1)). As x²/(x+const) increases, rk² ≤ (r+k-1)l.  
 With l ≤ n-r: r² ≤ (k-1)(k²+k-1) < k³. With l ≤ 2k+r: q(r) := r²-(k²-3k+1)r+2k(k-1) ≥ 0. But q is convex, q(2k-1) = -2k³+13k²-11k+2 < 0,  
 and q(k √k) = k(k²+2k-2-(k²-3k+1)√k) < 0, since √k > 2.6 and 2.6(k²-3k+1)-(k²+2k-2) = 1.6k²-9.8k+4.6 > 0 for k ≥ 7. Contradiction.  
So r ≥ 1 implies r ≤ Q ≤ 4.  

## Step 2: H is empty
Suppose h in H. V minus V0 is in L ∪ H ∪ {v in F : m ≥ 1}, the last set has at most B points, and B ≤ W+l ≤ 2+Q+l by (K). Also f(h) ≤ F' ≤ 2+Q and l ≤ 2k+Q.  
So (V minus V0) ∪ N(h) has at most l+Q+(2+Q+l)+(2+Q) = 2l+3Q+4 ≤ 4k+5Q+4 ≤ 4k+24 points, and 4k+24 < n as k²-3k-25 > 0 for k ≥ 7.  
So there is v in V0, v ≠ h, not adjacent to h. M(v) is empty, so T2 gives |N(v) ∩ M(h)| = δ(h) < 0. Contradiction.  

## Step 3: b = 2 and the count (†)
Now Q = 0 and (K) reads Σ_L c+W = 2k+4-(k+1)b ≥ 0. As b is even, b = 2, P = 2k, and Σ_L c+W = 2. So E ≤ 1: all low points have δ = 1, except at most one point x_0 with δ(x_0) = 2 (E = 1 iff it exists). l = 2k-E.  
S(v) = 2+m(v) on F, S(v) = 2 on V0. T3 and Σ_L δ² = l+3E give (B1) B+S_LL = 2k+2-4E.  
 **(†)** 2B+Σ_L (T²-T) ≤ 2k+E²-3E = 2k-2E.  
*Proof.* Ordered pairs of distinct low points: l²-l = Σ_{u in L} |M(u) ∩ L|+Σ_V (T²-T). By T1 Σ_L m = kP+S_LL-2l, and at most B of this is pairs (u,v) with v in F. So the first sum is ≥ kP+S_LL-2l-B.  
Let τ = Σ_L T ≤ S_LL. Then Σ_F T = l(k+1)-P-τ. On F: T²-T = 2T-2+(T-1)(T-2), and T = 2+j with j = m-(1 if v is adjacent to x_0, else 0). (T-1)(T-2) = j²+j ≥ 2j, and Σ_F 2j ≥ 2B-2(k-1)E.  
Adding up, with P = 2k, l = 2k-E: -2+E+E² ≥ S_LL-2τ+B+Σ_L (T²-T). Add (B1) and use 2τ ≤ 2S_LL. QED  
So B ≤ k, |V minus V0| ≤ l+B ≤ 3k, **|V0| ≥ k²-2k-1**.  

## Step 4: two classes
For v in V0 and u ≠ v, T2 gives (2) |N(v) ∩ M(u)| = δ(u) if u, v are not adjacent, 0 if they are.  
**(4)** If u in F and x in M(u), then g0(x) = 0. [Let v in N(x) ∩ V0. v ≠ u, as M(v) is empty. v adjacent to u would be a common neighbour of u and x. v not adjacent to u contradicts (2).] So if u is low and g0(u) > 0, then M(u) is in L.  
**(5)** If δ(u) = 1, g0(u) > 0 and D_u := M(u) ∪ {u}, then D_u is in L and every v in V0 has exactly one neighbour in D_u.  
A point of V0 has S = 2: its low neighbours are two points with δ = 1, or x_0 alone. Let L' = {δ = 1, g0 > 0}, N = |L'| ≤ 2k.  
**Graph Γ on L':** join the two low neighbours of v, for each v in V0 with two of them (both are in L'). Different v give different edges (codegree), and x has degree g0(x) ≥ 1.  
By (5), for u in L' every edge of Γ has exactly one end in D_u. So Γ is bipartite, and in the component K of u the set D_u ∩ K is the side of u. Hence for x ≠ x' in one component:  
 (6) x' in M(x) iff x, x' are on the same side.  
Let K be a largest component, X_1, X_2 its sides, n1 = |K|, y = N-n1. At most d(x_0) = k-1 points of V0 give no edge, so e(Γ) ≥ k²-3k > 0. A bipartite graph on n_i points has ≤ n_i²/4 edges, so e(Γ) ≤ n1 N/4 ≤ n1 k/2. So n1 ≥ 2k-6 and **y ≤ 6**.  

## Step 5: |Z| ≤ 1
Z := {x in V : g0(x) = 0} ∪ (L' minus K), V′ := V minus Z. So V′ consists of K, the full points with g0 > 0, and x_0 if it exists and g0(x_0) > 0. Let F1 = {v in F : m(v) ≥ 1}; every neighbour of a point is in exactly one of L, F1, V0.  
**Suppose |Z| ≥ 2.** Take Z' with L' minus K inside Z' inside Z and z = |Z'| = max(2, y). Let φ ≤ z-y be the number of full points of Z', f_x = |N(x) ∩ F1|, so T(x)+f_x+g0(x) = d(x). Let e = number of edges of Γ inside L' minus K.  
This set is a union of components, so Σ_{Z'} g0 = 2e, and e ≤ y²/4.  
*Overlaps.* For w in F1 let d'(w) = |N(w) ∩ Z'|, so Σ_{Z'} f_x = Σ_{F1} d'. Let U be the set of w in F1 minus Z' with d'(w) ≥ 1. For w in F1 minus Z': [w in U] ≥ d'-C(d',2). For w in F1 ∩ Z' (at most φ points): d' ≤ C(d',2)+1.  
Also Σ_{F1} C(d',2) ≤ z(z-1)/2-e: each pair of Z' has at most one common neighbour, and e pairs have theirs in V0. So |U| ≥ Σ_{Z'} f_x-φ-(z(z-1)/2-e).  
*Cost.* m ≥ 1 on U, m(x) = S(x)-2 ≥ T(x)-2 for full x in Z', and these points are different; T²-T ≥ 2(T-1) for low x in Z'. So  
 B+(1/2)Σ_L (T²-T) ≥ |U|+Σ_{Z'} T-2φ-(z-φ) ≥ Σ_{Z'} (d-g0)-2φ-z-z(z-1)/2+e.  
With Σ_{Z'} d ≥ zk+φ-E the right side is ≥ z(k-1)-E-φ-e-z(z-1)/2. By (†) the left side is ≤ k-E. So  
 z(k-1)-z(z-1)/2-(z-y)-floor(y²/4) ≤ k.  
z = 2, y = 0, 1, 2: k ≤ 5, 4, 4. z = y = 3, 4, 5, 6: k ≤ 4, 4, 5, 6. False for k ≥ 7. So **|Z| ≤ 1**.  

## Step 6: near-plane
Y_i = X_i ∪ ({x_0} ∩ V′). Points: V′. Lines (indexed family): N(x) ∩ V′ for x in V, and Y_1, Y_2; k²+k+1 lines. Let **c = 2+|Z|, so 2 ≤ c ≤ 3**, |V′| = k²+k+1-c.  
*Two points are on exactly one line.* If one, u, is full: it is in no Y_i, and M(u) is in Z by (4), so they have exactly one common neighbour. Both in K: by (6), same side: no common neighbour, one Y_i; different sides: one common neighbour, no Y_i.  
x_0 and x in K: take v in N(x_0) ∩ V0; its only low neighbour is x_0, so by (5) x_0 is in D_x, so in M(x): no common neighbour, and exactly one Y_i. *Each point is on k+1 lines:* k+1-δ(x) sets N(.), δ(x) sets Y_i.  
Each line y has a point p off it (|N(x)| ≤ k+1 < |V′|; Y_i contains no full point, and |V0| ≥ k²-2k-1 > |Z|). The lines from p to the points of y are different, so |y| ≤ k+1. Let def(y) = k+1-|y| and D(y) = set of lines disjoint from y.  
(a) |D(y)| = k²+k-k|y| = k def(y). (b) A point off y is on exactly def(y) lines of D(y). (c) The defs of the lines on a point add to c. (d) All defs add to (k+1)(k²+k+1)-(k+1)|V′| = c(k+1).  
As 3(k+1) < k²+k+1, some line has def 0. By (a) it meets every line, so no line is empty, and by (c) all defs are ≤ c. By (a) a line of def 0 is in no D(y).  

## Step 7: parallel classes
Λ = lines of def ≥ 1, N = |Λ|, s = Σ_Λ (def-1) = c(k+1)-N, τ(p) = number of lines of Λ on p. Then sum τ = Σ_Λ |y| = (k+1)(N-c). All D(y) are in Λ, so counting ordered pairs of different lines of Λ, N²-N = ck(k+1)+sum(τ²-τ).  
By Cauchy and |V′| ≤ k²+k, sum τ² ≥ (1+1/k)(N-c)². With N-c = ck-s this becomes (7) ks+s²/k ≤ D(k+1), D = c²-c. If s ≥ D+1, then k+(D+1)²/k ≤ D, against k+(D+1)²/k ≥ 2(D+1). So s ≤ D ≤ 6.  
**(8) s(k-1) < k²-c**, as k²-3-6(k-1) = k²-6k+3 > 0 for k ≥ 7.  
P1 = set of points on no line of def ≥ 2. **For each line y there is p in P1 off y:** at most s lines have def ≥ 2, each has ≤ k-1 points, and s(k-1)+(k+1) < |V′| by (8).  
Λ₁ = lines of def 1. For y in Λ₁ let Pi(y) = {y} ∪ D(y): by (a), (b) a partition of V′ into k+1 lines, all in Λ. If y' in Λ₁ is in Pi(y), then all other members of Pi(y) are disjoint from y', so Pi(y) is in Pi(y'); both have k+1 members, so they are equal. So "equal or disjoint" is an equivalence on Λ₁.  
A point p in P1 is by (c) on exactly c lines of Λ, all in Λ₁; they meet, so they are in different classes. For y in Λ₁ the member of Pi(y) on p is in Λ, so in Λ₁, so in the class of y. So **there are exactly c classes, and each p in P1 is on exactly one line of each.** Let P_i = Pi(y) for y in class i.  
*A line y is in exactly def(y) of P_1..P_c.* def 0: none. def 1: only that of its class. def ≥ 2: take p in P1 off y, on l_1..l_c with l_i in class i. By (b) exactly def(y) lines on p miss y; they are in Λ, so among the l_i; and l_i misses y iff y is in P_i.  
*|P_i ∩ P_j| = 1 for i ≠ j.* Take y in class i; it is not in P_j. Its k points are on k different members of P_j, so exactly one member misses y; and a member of P_j is in P_i = {y} ∪ D(y) iff it misses y.  
Add new points z_1..z_c, z_i on exactly the lines of P_i. Now there are k²+k+1 points and k²+k+1 lines, each line has k+1 points, two points are on exactly one line. So each point is on k+1 lines, and a line meets (k+1)k = all other lines, once each: a projective plane of order k.  

## Step 8: symmetry
Order the lines as N(x), x in V′, then the other c. The incidence matrix (rows = points) is I = [A0 E0; G D], A0 the adjacency matrix on V′. I I^T = I^T I = kI+J gives E0 E0^T = G^T G. So the columns of E0 and the rows of G cover the same pairs of V′, each exactly once.  
These sets have size ≥ k+1-c ≥ 5 > 3 ≥ c (a line has ≤ c new points; a new point is on ≤ c of the last c lines).  
*Each column set K is inside a row set.* If not, let R be the matrix of the c rows restricted to K. Each pair of K is in exactly one row, and each point p of K is in r_p ≥ 2 rows (one row only would contain K). So R^T R = J+diag(r_p-1) is positive definite, and c ≥ rank R = |K| > c, false.  
Likewise each row set is inside a column set. So K ⊆ K' ⊆ K'' with K' a row and K'' a column set; K and K'' share two points, so they are the same column and K = K'. Different columns are different sets, so after renumbering the z_i, G = E0^T.  
The top right blocks give A0E0+E0D^T = J = A0E0+E0D, so E0(D-D^T) = 0. E0^T E0 has diagonal > c and off-diagonal entries 0 or 1, so it is nonsingular, and D = D^T.  
So I is symmetric: "i-th point <-> i-th line" is a polarity. Its absolute points are the 1s on the diagonal of I; A0 has none, so there are at most c ≤ 3 < k+1. This contradicts:  

**Baer's theorem (k odd).** A polarity of a projective plane of odd order k has at least k+1 absolute points. *Proof.* Write p' for the polar line of p.  
An absolute line p' has p as its only absolute point: if q on p' is absolute, then p and q are both on p' and on q'; if p ≠ q then p' = q', so p = q. On a non-absolute line y, p → (p' ∩ y) is an involution whose fixed points are the absolute points of y, so their number is = k+1 = 0 mod 2.  
The symmetric incidence matrix I has I² = kI+J, so its eigenvalues are k+1 once and ±√k, and the number of absolute points is A = trace I = k+1+m √k with m an integer. A = 0 is impossible (√k irrational forces m = 0; if √k is an integer it would divide k+1). So there is an absolute p.  
It lies on only one absolute line (if p is on q', q absolute, then p = q). Each of the other k lines on p has an even number of absolute points, hence one besides p. So A ≥ k+1. **QED**  

This is a proof by hand; no computer check is needed. Not peer reviewed. Not formalised in Lean.  
