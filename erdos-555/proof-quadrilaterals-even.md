# R_k(C₄) ≤ k²+k+1-floor(√(k/6)) for every even k ≥ 54

R_k(C₄) is the least N such that every colouring of the edges of K_N with k colours has a one-coloured 4-cycle C₄.  
Previous upper bounds known to us: k²+k+1 for every k ≥ 2 (Chung 1974, Irving 1974), and k²+k-1 for even k ≥ 6  
(T. Li, Q. Lin, Acta Math. Appl. Sin. Engl. Ser. 41 (2025), 286-294).  

**Theorem.** Let k be even, t ≥ 3, k ≥ 6t². Then the lines of K_n, n = k²+k+1-t, cannot be coloured with k colours  
without a one-colour C₄. So R_k(C₄) ≤ k²+k+1-floor(√(k/6)) for every even k ≥ 54.  

## Setup
Suppose a colouring exists. Here d(v) is the degree of v in the colour considered and N(v) its set of neighbours. In colour c put δ(v) = k+1-d(v). At every v the k values of δ sum to k(k+1)-(n-1) = t.  
**Lemma 1.** In each colour, Σ_{u in N(v)} δ(u) ≥ t - k δ(v) + [δ(v) even], where the bracket is 1 if δ(v) is even and 0 if not.  
Proof. Each w ≠ v has at most one common neighbour with v, and N(v) spans at most floor(d(v)/2) lines, so  
Σ_{u in N(v)} (d(u)-1) ≤ n-1-d(v)+2 floor(d(v)/2). Substitute d = k+1-δ; k+1 is odd, so d is odd iff δ is even.  

For one colour call v low / full / high when δ >0 / =0 / <0. Put δ+ = max(δ, 0) and δ- = max(-δ, 0). Means over all n points:  
π = share of low; σ = mean of δ+; q = mean of (δ+)²; μ = share of high; ρ = mean of δ-; h = mean of (δ-)².  
Integrality: π ≤ σ ≤ q, μ ≤ ρ ≤ h. Cauchy: q ≥ σ²/π, ρ² ≤ μ h ≤ (1-π) h.  

**Lemma 2.** With D = σ-ρ and G = (t+1)π + μ - q + σ: t+1 ≤ G + kD.  
Proof. By Lemma 1, Σ_{u in N(v)} δ+(u) is ≥ t+1 at full v and ≥ t+k|δ(v)| at high v. Add over those v; the left side is at most  
Σ_{u} δ+(u) d(u) = Σ_{u} δ+(u)(k+1-δ+(u)). So (t+1)(1-π-μ)+t μ+k ρ ≤ (k+1)σ-q.  

**Lemma 3.** h ≤ (1+1/k) σ² + q/k.  
Proof. At high v, k|δ(v)| ≤ S(v) := Σ_{u in N(v)} δ+(u). Square and add over all v: two different u,u' have at most one common  
neighbour, and low points have degree ≤ k, so k² n h ≤ (n σ)² + k n q. And n ≤ k²+k.  

## Averaging
Mean over colours of D is t/k, so by Lemma 2 mean of G is ≥ 1. For any A, some colour has G - A D ≥ 1 - At/k.  
(Only the mean of D is used; one D may have any sign.) Contradiction if every colour has G - A D < 1 - At/k. Take A = 4t+3, θ = A/k ≤ (4t+3)/(6t²).  

**Case 1, σ ≤ 2/3.** If σ = 0 then π = q = h = 0 and G-AD = 0 < 1-θ t. Otherwise use μ ≤ ρ ≤ h, then q ≥ σ ≥ π (coefficient of q is -1+(A+1)/k ≤ 0):  
G - AD ≤ σ B, B = t+1-A+(A+1)((1+1/k)σ+1/k) ≤ -t/3 + 2/3 + (10/9)(t+1)/t².  
t = 3: σ B ≤ 0.108 < 1/6 ≤ 1 - θ t. t ≥ 4: B < 0 and θ t ≤ 19/24 < 1.  

**Case 2, σ ≥ 2/3.** ρ ≤ σ √((1-π)(1+x)) ≤ σ(1-π/2+x/2), x = 1/k + q/(k σ²). With μ ≤ 1-π and  
q ≥ σ²/π (coefficient of q is -1+θ/(2 σ) < 0) it is enough that  
E = t π + σ - σ²/π + θ σ/(2π) + θ σ/2 - A σ π/2 + θ t < 0.  
For σ ≥ π, 2/3: dE/dσ < 0 (θ ≤ 5/18, π ≤ 1), so take σ = max(π, 2/3).  
E increases with θ, so k = 6t² is the worst case.  
- π ≥ 2/3, σ = π: E falls in π; at π = 2/3 it is -2t/9 - 2/3 + θ(t+5/6) ≤ -0.26.  
- π ≤ 2/3, σ = 2/3: E = 2/3 + θ(t+1/3) - (t/3+1)π - (4/9-θ/3)/π  
  ≤ 2/3 + θ(t+1/3) - 2 √((t/3+1)(4/9-θ/3)) ≤ -0.08 at t = 3, smaller for larger t. QED  

This is a proof by hand; no computer check is needed. Not peer reviewed. Not formalised in Lean.  
