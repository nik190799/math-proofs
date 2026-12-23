# R_k(C₄) ≤ k²+k+1-⌊√k/4⌋ for every k ≥ 25

R_k(C₄) is the least N such that every colouring of the edges of K_N with k colours has a one-coloured 4-cycle C₄.  
Upper bounds by others known to us: k²+k+1 for every k ≥ 2 (Chung 1974, Irving 1974), and k²+k-1 for even k ≥ 6  
(T. Li, Q. Lin, Acta Math. Appl. Sin. Engl. Ser. 41 (2025), 286-294).  
A slightly stronger bound, with √k/3 for k ≥ 9, follows from Theorem 5 of J. Davies, [Completing rectangle-free arrays to projective planes](https://hexagonmath.org/pdf/2612.04037) (preprint, 18 December 2026), and Baer's theorem. That work is earlier; the proof below is different.  
For even k ≥ 54 the bound in [proof-quadrilaterals-even.md](proof-quadrilaterals-even.md) is stronger. The result here is for all k, odd or even.  

**Theorem.** Let t ≥ 1 and k be integers with k ≥ 16t² and t ≥ 2, or t = 1 and k ≥ 24. Then every C₄-free graph on n = k²+k+1-t points has Σ_v (k+1-d(v)) > t(k+1).  
Sharper ranges: the same holds if  
k ≥ 14t², t ≥ 3; k ≥ 12t², t ≥ 5; k ≥ 10t², t ≥ 9; k ≥ 8t², t ≥ 81; k ≥ 7t², t ≥ 625; k ≥ 6t², t ≥ 10^6;  
and for t = 1, 2, 3, 4, 5, 6, 7, 8 from k = 24, 62, 120, 193, 284, 392, 511, 651 on.  

**Corollary.** R_k(C₄) ≤ k²+k+1-t for all these pairs (t, k). In particular R_k(C₄) ≤ k²+k+1-⌊√k/4⌋ for every k ≥ 25,  
and R_k(C₄) ≤ k²+k+1-⌊√(k/C)⌋ with C = 14 for k ≥ 126, 12 for k ≥ 300, 10 for k ≥ 810, 8 for k ≥ 52488, 7 for k ≥ 2734375, 6 for k ≥ 6·10^12.  
*Proof.* In a k-colouring of K_n without a one-coloured C₄, Σ_c (k+1-d_c(v)) = k(k+1)-(n-1) = t at each v. So some colour has Σ_v (k+1-d_c(v)) ≤ tn/k = t(k+1)-t(t-1)/k ≤ t(k+1), against the Theorem.  

## Notation
G is C₄-free on n = k²+k+1-t points. K := k+1, T := tK, r := t^{3/2}, **M(s) := s²(1+3s/k)**. δ(v) = K-d(v). L, F, H: δ > 0, = 0, < 0 (low, full, high); l = |L|, P = Σ_L δ, Q = Σ_H |δ|, σ = P-Q, E = Σ_L(δ-1), X2 = Σ_L δ².  
N(v) neighbours; T(v) = N(v) ∩ L; S(v) = sum of δ over N(v); M(v) = {w ≠ v : no common neighbour with v}, m = |M|. Two points have at most one common neighbour ("codegree ≤ 1"). For u in L: a(u) = |T(u)|-t+1, e(u) = Σ_{T(u)}(δ-1).  
**Suppose σ = T-b with b ≥ 0.** Conditions (C1), (C2), ... are numeric and are checked at the end. Parameters (constants): θ, ρ₀, μ₀, ι, ε₁, ε₂, α, q0, J; ρ = ρ₀ k, μ = μ₀ k ≤ ρ, I1 = ι k.  

**T1.** m(v) = k δ(v)+S(v)-t. [Σ_{N(v)}(d(u)-1) = k d(v)-S(v) = n-1-m(v).]  
**T2.** For u ≠ v, |N(v) ∩ M(u)|-|N(u) ∩ M(v)| = δ(u)-δ(v) if u, v are not adjacent, 0 if they are. [A commutes with A² = J-I+Deg-M; compare entries of AM-MA.]  
**T3.** With B = sum of m over F ∪ H, S_LL = Σ_{u in L}Σ_{T(u)} δ, f(h) = number of non-low neighbours of h:  
 B+S_LL+X2+Σ_H|δ|f = t(k+t)-Kb+Q+tl. [By T1, (‡) Σ_V m = (2k+1)σ-Σ_V δ²-tn, and Σ_L m = kP+S_LL-Σ_H|δ|(K+|δ|-f)-tl. Subtract; tK²-tn = t(k+t).]  

## Step 1. A bound on E and b, and deletion
**Lemma 0.** *Let t ≥ 1, k ≥ 5t, H empty, b ≥ 0. Then b ≤ t² and E+b < M(t).*  
*Proof.* Put s(u) = t-|T(u)|, sig = Σ_L(δ-1)|T| = Σ_L e, Y = Σ_L(δ-1)(δ-2), B' = Σ_{v in F}|M(v) ∩ L| ≤ B. Here s(u) may have any sign, while sig, Y, B' and B-B' are ≥ 0. As P = T-b, S_LL = tl-Σ_L s+sig, X2 = P+2E+Y, T3 reads  
 (B1') B = t²-t-kb-2E-sig-Y+Σ_L s.  
Count ordered pairs of distinct low points: l²-l = Σ_{u in L}|M(u) ∩ L|+Σ_V(|T|²-|T|). By T1 and symmetry of M the first sum is kP-Σ_L s+sig-B'. In the second T²-T = (T-t)²+(2t-1)T-t² and Σ_V|T| = Σ_L d = Kl-P.  
Use (B1'), l = P-E, and put w(v) = |T(v)|-t on F, w = a = 1-s on L:  
 (PAIR) Σ_V w²+(B-B')+2sig+Y = R(E,b) := E²+(2b-k-3)E+b²-(k+2t)b+t²k-t³+3t²-t.  
Also Σ_V w = Kl-P-tn+l = t(k+t)-Kb-(k+2)E. Cauchy over the n points, nR ≥ (sum w)², is the polynomial inequality  
 0 ≤ -(3k+t+3)E²-lam(b)E+C0(b), where C0(b) = (A-b(k+t))(Bn+b), A = t²(k+2)-t, Bn = k²+k+1-kt-2t, lam(b) = lam0+b(4k+2t+2), lam0 = k³-2tk²+4k²-2kt²-5kt+4k-4t²-3t+3.  
So lam(b)E ≤ C0(b). For t = 1+x, k = 5t+y the polynomials Bn, lam0, (k+t)Bn-A, and g(0), g(t²) with g(b) := k(M(t)-b)lam(b)-kC0(b), have only positive coefficients in x, y (constant terms 24, 156, 138, 528, 540).  
Hence lam(b) > 0, C0(b) ≥ 0, and b ≤ A/(k+t) ≤ t², since A-t²(k+t) = -t(t-1)². g is quadratic in b with b²-coefficient -k(3k+t+2) < 0, so g > 0 on [0,t²]: E+b ≤ C0(b)/lam(b)+b < M(t). QED  

**Lemma 1 (deletion).** *Let H be empty, b ≥ 0, X a set of j low points, k ≥ 5(t+j). Then E+b+Σ_{x in X}(|T(x)|+δ(x)+1) < M(t+j).*  
*Proof.* G' = G-X has k²+k+1-t' points, t' = t+j. Degrees drop by |N(v) ∩ X|, so σ' = σ+Σ_X(K-2δ)-2e(X) = t'K-b' with b' = b+2Σ_X δ+2e(X) ≥ 0, and G' has no high points. Lemma 0: E'+b' < M(t').  
For v in L-X, δ'(v)-1 = δ(v)-1+|N(v) ∩ X|; the other terms of E' are ≥ 0. So E' ≥ E-Σ_X(δ-1)+Σ_X|T(x)-X| ≥ E-Σ_X(δ-1)+Σ_X|T|-2e(X). Add b'. QED  

## Step 2. H is empty
In T3 all left terms are ≥ 0 and l ≤ P = σ+Q ≤ T+Q, so X2 ≤ (t+1)Q+t(t+1)k+2t². By (‡) σ > 0, so Q < P. For h in H, m(h) ≥ 0 gives k|δ(h)| ≤ δ-sum of T(h).  
Square and add (codegree ≤ 1; low points have degree ≤ k): k² Σ_H δ² ≤ P²+kX2. So  
 f(Q) := (T+Q)²/k²+((t+1)Q+t(t+1)k+2t²)/k-Q ≥ 0, f convex. Let q° := q0t², A° := α k². (C1) f(q°) < 0, f(A°) < 0, q° < A°. So Q < q° or Q > A°.  
Suppose Q > A°. Put p = 1+T/A°, x = t+1+(t(t+1)k+2t²)/A°, ζ = p²+kx/A°. Then P ≤ pQ, X2 ≤ xQ, Σ_H δ² ≤ ζ Q²/k², so by Cauchy |H| ≥ k²/ζ and l ≤ l1 := n-k²/ζ. Also Q² < P² ≤ l X2 ≤ l1 x Q, so Q < l1 x < A° (C2). Contradiction. So Q < q°.  
Let V0 := {v : δ = 0, m = 0}, W := V-V0. By T3, |W| ≤ l+Q+B ≤ (t+1)l+2Q+t(k+t) < (t+1)(T+q°)+2q°+t(k+t), so |V0| ≥ K+q° (C3). A high u has degree < K+q°, so it has a non-neighbour v in V0, and T2 gives |N(v) ∩ M(u)| = δ(u) < 0: impossible. **H is empty.**  
From now on Step 1 applies (C4: k ≥ 5(t+(t+J-1)/J)): b ≤ t², **E ≤ E0 := M(t)**, and for v in V0, u ≠ v:  
 (2) |N(v) ∩ M(u)| = δ(u) if u, v are not adjacent, 0 if they are. Also S(v) = t on V0.  

## Step 3. Sums, W, Z, and the counting lemma
(C5) E0 ≤ k+3, 2E0+t² ≤ k+2t. Then in R the b-terms are ≤ 0, E²-(k+3)E ≤ 0, t(t-1)² ≥ 0, so by (PAIR)  
 (Λ) Σ_L a²+2sig ≤ t²K = tT.  
Let p = Σ_L a^+, N = Σ_L a^-, x = p+N; T ≥ P ≥ l. By Cauchy x²/T+2sig ≤ tT. By (B1'), B ≥ 0, Σ_L s = l-p+N: p+sig ≤ T+t²-t+N. With λ := (t+1)/√t (or any λ ≥ 2):  
 **(Q)** p+sig ≤ Q1 := (λ+(t-1)/λ)T/2+t²-t. [(1-1/λ) times the second bound plus 1/λ times p+sig ≤ p+tT/2-x²/(2T); use (λ-1)N+p ≤ (λ-1)x and (λ-1)x-x²/(2T) ≤ (λ-1)²T/2.]  
N ≤ √(l t²K) ≤ rK, so B ≤ t²-t+l+N and **|W| ≤ l+B ≤ W° := (2t+r)K+t²-t**.  
g0(x) := |N(x) ∩ V0|. *Z := {x in V : g0(x) ≤ θ k}.* Every δ is ≤ 1+E, so a point of Z has ≥ g := k-E0-θ k > 0 neighbours in W. Put w = W°/g² ≤ 2/5 (C6), z := (W°/g)(1+w). If |Z| ≥ z, take ceil(z) points of Z: by codegree ≤ 1,  
 |W| ≥ ceil(z)(g-(ceil(z)-1)/2) > z(g-z/2) = W°(1+w-w(1+w)²/2) ≥ W°. Contradiction. So **|Z| < z**.  

**Lemma 2 (few points with large e).** *Let j := ceil(t/J), so t/J ≤ j ≤ (t+J-1)/J ≤ t. There is a set N_B of low points such that E+|N_B| ≤ E_B := M(t+(t-1)/J), and the sum of e(u) over the low points u outside N_B is at most*  
 Sg := E0 (J/t)(t+t/J)² (1+3(t+(t+J-1)/J)/k).  
*Proof.* Let s := E0/j, B2 := {x in L : δ(x)-1 > s}, N_B := low points with a neighbour in B2. If B2 is not empty, |B2|s < E ≤ sj, so |B2| ≤ j-1 ≤ (t-1)/J. By Lemma 1 with X = B2, E+|N_B| ≤ E+Σ_{B2}|T| ≤ M(t+j-1) ≤ E_B.  
For u outside N_B, e(u) only uses points outside B2, so the sum in question is ≤ Σ_{L-B2}(δ-1)|T|. Let X0 be the j points of L-B2 with largest |T| (all, if there are fewer), τ their smallest |T|. By Lemma 1, Σ_{X0}|T| ≤ M(t+j). As δ-1 ≤ s on L-B2,  
 Σ_{L-B2}(δ-1)|T| ≤ τ E+Σ_{X0}(δ-1)(|T|-τ) ≤ τ(E-sj)+s M(t+j) ≤ (E0/j)M(t+j) (if fewer than j points: directly). (t+j)²/j decreases for j ≤ t, so this is ≤ Sg. QED  
For δ(u) = 1 let **q(u) := a(u)+e(u)** = S(u)-t+1 ≥ 1-t.  
**(N)** *For y > 0 and 0 < ε < 1, at most c(y,ε) := t²K/(4ε(1-ε)y²)+Sg/((1-ε)y) points outside N_B have δ = 1 and q ≥ y.* [If there are N of them, Ny ≤ sum a^+ + sum e ≤ √(N t²K)+Sg ≤ ε N y+t²K/(4 ε y)+Sg.]  

## Step 4. Dichotomy and classes
**(4)** If u in F, x in M(u), then g0(x) = 0. [v in V0 adjacent to x: v ≠ u; v adjacent to u would be a common neighbour; else (2) gives N(v) ∩ M(u) empty.] So if u is low and g0(u) > 0, M(u) is inside L.  
For δ(u) = 1 put D_u = M(u) ∪ {u}; |D_u| = k+q(u) by T1. u in D_w iff w in D_u. u is *active* if also g0(u) > 0; then D_u is inside L.  
**(5)** Each v in V0 has exactly one neighbour in D_u. [(2): u itself if adjacent, else the one point of N(v) ∩ M(u).]  
**(6)** If δ(u) = δ(w) = 1, x in D_w-D_u, then g0(x) ≤ |D_u-D_w|. [Each v in N(x) ∩ V0 has its neighbour y_v in D_u; y_v ≠ x; x is the only neighbour of v in D_w, so y_v is not in D_w; v → y_v is injective by codegree ≤ 1.]  
**Lemma A'.** For u, x active, I = |D_u ∩ D_x|, q+q' = q_u+q_x: h(I) := I²-(k+q_u+q_x)I+k(q_u+q_x-1)+q_uq_x+t-1+l ≥ 0.  
*Proof.* A full v has a neighbour in D_u: u, if adjacent; else by T2 |N(v) ∩ M(u)| ≥ δ(u)-δ(v) = 1. Same for D_x. At most kI full points have a neighbour in D_u ∩ D_x. Any other is a common neighbour of some y in D_u-D_x and y' in D_x-D_u, and is determined by (y,y'). So n-l ≤ kI+(k+q_u-I)(k+q_x-I). QED  
**G := {δ = 1, g0 > θ k, q ≤ ρ}.** h increases in q_u, q_x, l while I < k-t. (C7) I1 < k-t, and h(I1) < 0 for q_u = q_x = ρ, l = T. So for all pairs in G, I1 is strictly between the roots of h, whose sum is k+q_u+q_x: exactly one of I and k+q_u+q_x-I is < I1. Call u, x *related* iff I ≥ I1. Put  
 s0 := ((t-1)k+2t-1)/(k-I1), ν := μ/(k-I1), κ := 1+ρ/(2(k-I1)).  
 **(D)** The number J' = I (unrelated), resp. J' = k+q_u+q_x-I (related), is ≤ q_u^+ + q_x^+ + s0 + q_u^+q_x^+/(k-I1) ≤ κ(q_u^+ + q_x^+)+s0. [h(J') ≥ 0, J' < I1. Replace q by q^+, l by T and put J' = q_u^+ + q_x^+ + y: this reads y(k-J') ≤ (t-1)k+2t-1+q_u^+q_x^+.]  
*Related is an equivalence.* I(u,u) = k+q_u > I1 by (C7). I(u,y) ≥ I(u,x)+I(x,y)-|D_x| ≥ k+q_u+q_x+q_y-κ(q_u^+ +2q_x^+ +q_y^+)-2s0 ≥ k-3(t-1)-(4κ-3)ρ-2s0 ≥ I1 (C8). Let K(u) be the class of u in G.  
(C9) For related u, y: |D_u-D_y| = k+q_u-I ≤ (2κ-1)ρ+s0+t-1 ≤ θ k.  
*K(u) is inside D_u.* [y in K(u), y not in D_u: y is in D_y-D_u, so g0(y) ≤ |D_u-D_y| ≤ θ k by (6), but y is in G.]  
*Lemma E. If u, x in G are unrelated and x in D_u, then |K(u)|, |K(x)| < I1.* [Let y be in K(u). If x were not in D_y, x in D_u-D_y gives g0(x) ≤ |D_y-D_u| ≤ θ k, no. So y is in D_x. So K(u) is inside D_u ∩ D_x. Symmetric for K(x).]  
A class is *large* if it has ≥ I1 points. L1 := union of the large classes, G_s := G-L1, Z1 := L-L1. By the last two facts D_w ∩ G = K(w) for w in L1. So  
 **(9)** two different points of L1 have no common neighbour iff they are in the same class; D_w ∩ L1 = K(w) for w in L1; D_x ∩ L1 is empty for x in G_s.  

## Step 5. |Z1| ≤ θ k
*L-G* consists of points with δ ≥ 2 (at most E), points of Z (< z), and points with δ = 1, q > ρ. By Lemma 2 and (N)  
 **|L-G| ≤ Lb := E_B+z+c(ρ,ε₁).**  
**(KB)** Let x be in G_s. (C10) n-W° > k(E0+z+I1+Q1/μ). So some v in V0 is adjacent to no point with δ ≥ 2, none of Z, none of K(x) (fewer than I1 points), and has Σ_{T(v)} q^+ ≤ μ ≤ ρ. [A low point has degree ≤ k, and a point of Z has at most θ k ≤ k neighbours in V0 by definition. So these points exclude at most k(E0+z+I1) points of V0. The sum over v in V0 of Σ_{T(v)}q^+ is ≤ k(p+sig) ≤ kQ1.]  
Then T(v) is inside G and |T(v)| = S(v) = t. Each y in D_x ∩ G is active, so v has a neighbour w in D_y, D_y is inside L, w is in T(v), y is in D_w. So D_x ∩ G is covered by the t sets D_x ∩ D_w, w in T(v), all w unrelated to x. By (D)  
 |D_x ∩ G| ≤ t q_x^+ + μ + t s0 + ν q_x^+.  
But D_x-G is inside L-G. So with D := k-(t-1)-μ-t s0, from |D_x| = k+q_x:  
 D-(t-1+ν)q_x^+ ≤ |D_x-G| ≤ Lb. (C11) D > Lb. Hence **q_x ≥ Y := (D-Lb)/(t-1+ν) for every x in G_s.**  
So Z1 is contained in {δ ≥ 2} ∪ Z ∪ {δ = 1, q ≥ min(ρ,Y)}, and by Lemma 2 and (N)  
 |Z1| ≤ max(Lb, E_B+z+c(Y,ε₂)) **≤ θ k** (C12).  

## Step 6. Reference point, Claim, near-plane
By (C10) some v0 in V0 has T(v0) = {u_1,...,u_t} inside G. X_i := D_{u_i} ∩ L1 is K(u_i) or empty by (9). By (5) for D_w, w in L1, v0 has exactly one neighbour in D_w, so the X_i partition L1. (Some X_i, or L1, might be empty; nothing below uses that they are not.)  
V' := V-Z, L° := L-Z; L1 is inside L°. For x in L°, g0(x) > θ k ≥ |Z1| and each point of Z1-{x} has at most one common neighbour with x, so some v_x in N(x) ∩ V0 is adjacent to no other point of Z1.  
Then T(v_x) = {x} ∪ R_x, R_x inside L1, |R_x| = t-δ(x), and by (9) R_x has at most one point in each X_i. A(x) := {i : R_x misses X_i}; |A(x)| = δ(x), and A(x) = {i} if x is in X_i.  
**Claim.** For x ≠ x' in L°, |A(x) ∩ A(x')| = 1 if x' is in M(x), else 0.  
 *x' in X_i.* v_x has exactly one neighbour in D_{x'}, it is in {x} ∪ R_x. By (9) it is in R_x iff i is not in A(x). So x is in M(x') iff i is in A(x).  
 *x' in Z1.* v_x is not adjacent to x', so |N(v_x) ∩ M(x')| = δ(x') = |A(x')|, and M(x') is inside L by (4). By the first case p in R_x is in M(x') iff its class is in A(x'); the classes met by R_x are those outside A(x), so R_x contributes |A(x')-A(x)|. So x contributes |A(x) ∩ A(x')|. QED  
Points: V', |V'| = k²+k+1-c, c := t+|Z|, 1 ≤ c < t+z, 2c < k+1 (C13). Lines (indexed family of k²+k+1): N(x) ∩ V' for x in V, and Y_i := {x in L° : i in A(x)}, i = 1..t.  
*Two points are on exactly one line:* both low: the Claim (a low point pair in M has no common neighbour). If u is full, it is in no Y_i, and M(u) has g0 = 0 by (4), so lies in Z. *Each point is on* (K-δ)+δ = k+1 lines. *Each line has a point off it:* |N(x)| ≤ k+1 < |V'|; Y_i has no full point, and |V0| ≥ n-W° > (k+1)/2 > |Z| (C14).  

## Step 7. Lemma C (completion)
*A set V' of k²+k+1-c points, 1 ≤ c ≤ k, with k²+k+1 lines (indexed), two points on exactly one line, each point on k+1 lines, each line with a point off it, becomes a projective plane of order k by adding c points.*  
A point p off y is joined to the points of y by |y| different lines, so |y| ≤ k+1. def(y) := k+1-|y|, D(y) := lines disjoint from y.  
 (a) |D(y)| = k²+k-k|y| = k def(y). (b) A point off y is on exactly def(y) lines of D(y). (c) The defs on a point add to (k+1)k-(|V'|-1) = c. (d) All defs add to c(k+1) < k²+k+1.  
By (d) some line has def 0; by (a) it meets every line. So no line is empty, no line of def 0 is in any D(y), and by (c) all defs are ≤ c.  
For def(y) = 1, the *pencil* Pi(y) := {y} ∪ D(y) has k+1 members and partitions V' (b). If y' in Pi(y) has def 1, the other members of Pi(y) are disjoint from y', so Pi(y') = Pi(y). So a def-1 line is in exactly one pencil.  
(P1) Σ_{Pi}(def-1) = (k+1)²-|V'|-(k+1) = c-1.  
(P2) Different pencils Pi(y_1), Pi' share at most one line. [Say u ≠ w are shared. y_1 is not in Pi', so u, w are different from y_1 and disjoint from it. The k points of y_1 are on at most k-1 members of Pi', each meeting y_1 at most once. No.]  
(P3) For def(y) = d, Σ_{D(y)}(def-1) = d(c-d). [By (b) Σ_{D(y)}|u| = d(|V'|-k-1+d) = d(k²-c+d); |D(y)| = kd.]  
(P4) *Each y is in exactly def(y) pencils.* def 0: none. Let d = def(y) ≥ 1, π the number of pencils on y. Their k other members are in D(y), disjoint for different pencils (P2). The rest U of D(y) has k(d-π) lines. A def-1 line u in D(y) has y in Pi(u), so U has only lines of def ≥ 2. By (P1) each pencil on y contributes c-d to (P3).  
 So d(c-d) ≥ π(c-d)+k(d-π), i.e. (d-π)(c-d-k) ≥ 0. As c-d < k, π ≥ d; and π ≤ d.  
Each pencil has exactly one member on a given point, so the number of pencils is the sum of the defs on that point, c. *Two pencils share exactly one line:* the k points of y_1 are on k different members of Pi', so exactly one member misses y_1; and a member of Pi' is in Pi(y_1) iff it misses y_1.  
Add one point per pencil, on its members. Now there are k²+k+1 points, each line has |y|+def(y) = k+1 points, two points are on exactly one line, each point is on k+1 lines, and a line meets (k+1)k = all other lines once. QED  

## Step 8. Polarity, contradiction
Order the lines N(x), x in V', first. The incidence matrix (rows = points) is I = [A0 E1; G1 D1], A0 symmetric with zero diagonal, I I^T = I^T I = kI+J. So E1E1^T = G1^TG1: the columns of E1 and the rows of G1, as subsets of V', cover the same pairs, each once. These sets have ≥ k+1-c > c points.  
If a column set S were contained in no row set, let R be the c rows restricted to S. Each pair of S is in one row, each point p of S in r_p ≥ 2 rows (if only one, that row contains S). So R^TR = J+diag(r_p-1) is positive definite and c ≥ |S| > c, false. Same with rows and columns exchanged. So each column set S is contained in a row set R, and R is contained in a column set S'. S and S' share |S| > c ≥ 1, so at least 2, points; two lines share at most one point, so S = S' = R.  
By the same bound the sets of one kind are pairwise different. So columns and rows correspond one to one, and after renumbering the new points G1 = E1^T.  
Then A0E1+E1D1^T = J = A0E1+E1D1, and E1^TE1 has diagonal > c and other entries ≤ 1, so it is nonsingular and D1 = D1^T.  
So I is symmetric: "i-th point <-> i-th line" is a polarity, with at most c < k+1 absolute points. This contradicts  
**Baer's theorem:** a polarity of a projective plane of order k has at least k+1 absolute points. *Proof.* Let p' be the polar line of p. An absolute line p' has p as its only absolute point (q on p' absolute gives p, q both on p' and q', so p = q). On a non-absolute line y, p → p' ∩ y is an involution whose fixed points are the absolute points of y, so their number is = k+1 mod 2.  
k even: every line has an absolute point, so A(k+1) ≥ k²+k+1, A ≥ k+1. k odd: I² = kI+J, so A = trace I = k+1+m √k, m an integer; A = 0 would need √k an integer dividing k+1, impossible. So there is an absolute p, on only one absolute line; each of the other k lines on p has an even number of absolute points, so one more. A ≥ k+1. **QED**  

## Conditions and exact certificates
All checks below are done by the program [code/quadrilaterals.py](code/quadrilaterals.py) in exact arithmetic, in under a minute.  
C1 -f(q°), -f(A°), A°-q°. C2 l1, A°-l1x. C3 n-(t+1)(T+q°)-2q°-t(k+t)-(K+q°). C4 k-5(t+(t+J-1)/J). C5 k+3-E0, k+2t-2E0-t². C6 g, 2-5w. C7 k-t-I1, -[I1²-(k+2ρ)I1+k(2ρ-1)+ρ²+t-1+T]. C8 k-3(t-1)-(4κ-3)ρ-2s0-I1. C9 θ k-(2κ-1)ρ-s0-t+1.  
C10 n-W°-k(E0+z+I1+Q1/μ). C11 D-Lb. C12 θ k-Lb, θ k-E_B-z-c(Y,ε₂). C13 (k+1)/2-t-z. C14 n-W°-(k+1)/2. (21 functions.)  
**(A) Real t.** With u = √t all are rational functions of u and k. Put u = u0+x, k = Cu^4+y, write each as one fraction and expand over Q. In every row below **all coefficients of numerator and denominator have one sign and both constant terms are nonzero**, so all 21 hold for all real x, y ≥ 0, i.e. for all real t ≥ u0², k ≥ Ct².  

| C | u0 (t ≥) | θ | ρ₀ | μ₀ | ι | ε₁ | ε₂ | α | q0 | J |  
|---|---|---|---|---|---|---|---|---|---|---|  
| 30 | 1 (1) | .427 | .161 | .15 | .39 | .318 | .534 | .702 | 6.553 | 2 |  
| 19.1 | 1.414 (2) | .4 | .17 | .165 | .42 | .25 | .45 | .6 | 5.6 | 3 |  
| 14 | 2 (4) | .458 | .149 | .114 | .354 | .061 | .228 | .6 | 6 | 3 |  
| 11 | 3.16 (10) | .52 | .14 | .077 | .321 | .129 | .231 | .6 | 6 | 3 |  
| 10 | 4 (16) | .547 | .106 | .052 | .235 | .144 | .231 | .77 | 13.632 | 3 |  
| 8 | 9 (81) | .628 | .087 | .0243 | .19 | .069 | .209 | .794 | 14.9 | 4 |  
| 7 | 25 (625) | .702 | .044 | .00836 | .095 | .023 | .205 | .842 | 8.2 | 4 |  
| 6 | 1000 (10^6) | .81 | .01 | .002 | .025 | .01 | .2 | .9 | 6 | 4 |  

So k ≥ 19.1t² for all real t ≥ 2 is covered by one certificate.  
**(B) The finitely many remaining (t,k), t ≤ 15.** Same proof, every condition checked for each single k in exact rational arithmetic, using integrality:  
 M(s) is replaced by floor(M(s)). In Lemma 2 an integer cut s is used, B2 = {δ-1 > s}, |B2| ≤ j_B := floor(E0/(s+1)). By Lemma 1 (δ+1 ≥ s+3 on B2) E_B := max_{0≤i≤j_B}(floor M(t+i)-(s+3)i), and (for i points with δ ≥ 2, E ≥ i, δ+1 ≥ 3) Sg := s max_{1≤i≤ceil(E0/s)}(floor M(t+i)-4i). C4 is k ≥ 5(t+max(j_B,ceil(E0/s))).  
 c(.,.) is rounded down. g := k-E0-floor(θ k), and z is the largest integer with zg-z(z-1)/2 ≤ W° (z+1 ≤ g), so |Z| ≤ z. rK is replaced by floor(√(t³K²))+1, and by 2K for t = 2 (a ≥ 1-t gives N ≤ (t-1)l). λ = 2 for t ≤ 5, a rational just above √(t-1) for t ≥ 6. C13 is 2(t+z) < k+1.  

| t | k from-to | s | (θ,ρ₀,μ₀,ι,ε₁,ε₂,α,q0) times 1000 |  
|---|---|---|---|  
| 1 | 24-29 | 1 | 307 170 165 392 426 179 649 5108 |  
| 2 | 62-76 | 4 | 390 140 140 340 330 630 650 3050 |  
| 3 | 120-171 | 6 | 384 157 154 382 264 250 584 2658 |  
| 4 | 193-223 | 8 | 400 140 140 350 190 200 760 3320 |  
| 5 | 284-349 | 10 | 432 125 109 301 197 235 659 2639 |  
| 6 | 392-503 | 12 | 446 131 100 306 202 228 781 8773 |  
| 7 | 511-685 | 14 | 439 120 87 280 176 220 600 4381 |  
| 8 | 651-895 | 16 | 457 123 84 284 124 250 924 8875 |  
| 9 | 798-1133 | 18 | 459 125 82 287 177 237 675 7640 |  
| 10 | 969-1099 | 20 | 460 120 80 280 170 250 680 8460 |  
| 11 | 1143-1330 | 22 | 479 119 73 270 162 242 638 4690 |  
| 12 | 1343-1583 | 24 | 490 130 80 300 130 250 930 6380 |  
| 13 | 1542-1858 | 26 | 478 113 66 254 128 236 860 11874 |  
| 14 | 1839-2155 | 42 | 482 128 69 289 133 236 973 2385 |  
| 15 | 1996-2474 | 30 | 506 93 58 208 135 247 923 10018 |  

Larger k are covered by (A): C = 30 for t = 1, 19.1 for t = 2, 3, 14 for t = 4..9, 11 for t = 10..15. Together (A) and (B) give every range in the Theorem.  

The argument is by hand. The numeric conditions are checked by the program named above. Not peer reviewed. Not formalised in Lean.  
