# Erdős #677, k = 5: a counterexample has more than 1000 digits (2026-12-08)

**Theorem.** If lcm(a,…,a+4) = lcm(b,…,b+4) with a ≥ 1 and b ≥ a+5, then a > 10^1000.
This is a partial result. It does not prove the k = 5 case.

Notation: s = a+2, t = b+2, f(x) = x⁵ − 5x³ + 4x = (x−2)(x−1)x(x+1)(x+2), g(x) = f(x)/x⁵ = 1 − 5/x² + 4/x⁴.

**Step 1 (reduction).** [checked: by hand, and by computer for a < 200,000]
lcm(a,…,a+4) = f(s)/D, where D = 24,2,12,6,8,6,12,2,24,6,4,6 for a ≡ 0,…,11 (mod 12).
f is increasing on [2,∞), so a collision a < b forces B·f(t) = A·f(s) with A/B ∈ {4/3, 3/2, 2, 3, 4, 6, 12}.

**Step 2 (approximation lemma).** [checked: by hand] Let α = (A/B)^(1/5) and s > 10⁶. Then 0 < α − t/s < 1.05/s².
Proof. (t/s)⁵ = (A/B)·g(s)/g(t). g is increasing for x ≥ 2 and g < 1, so t/s < α.
Since t < αs and t > 10⁶: g(t) < 1 − c/s² with c = (5 − 4·10⁻¹²)/α², and g(s) > 1 − 5/s².
So g(s)/g(t) > 1 − x with x = (5−c)/(s²−c). Using (1−x)^(1/5) ≥ 1 − x/(5(1−x)):
α − t/s ≤ αx/(5(1−x)) < (α − 1/α)(1 + 10⁻⁹)/s² < 1.05/s², because α − 1/α ≤ 1.0356 for all seven ratios. ∎

**Step 3 (continued fractions).** [checked: by hand] Write t/s = p/q in lowest terms, s = dq. Then |α − p/q| < 1.05/q².
Let v_n = (p_n, q_n) be the convergents of α and q_n ≤ q < q_{n+1}. Write (p,q) = x·v_n + y·v_{n+1} (possible since det = ±1).
The errors δ_n = q_nα − p_n alternate in sign and |δ_n| > 1/(q_n + q_{n+1}). If y = 0 then (p,q) = v_n.
Otherwise x, y have opposite signs, so |qα − p| = |x||δ_n| + |y||δ_{n+1}| and, with ρ = q_{n+1}/q_n and K = 1.05:
- y = 1: |x|(ρ − |x|) < K(1+ρ). Either |x| ≤ 4, i.e. (p,q) = v_{n+1} − |x|v_n, or ρ − |x| < 4K, i.e. (p,q) = a·v_n + v_{n−1} with 1 ≤ a ≤ 4.
- y = 2 or 3 (larger y is impossible): q < 2K·q_n and (p,q) = a·v_n + y·v_{n−1} with |a| ≤ 2.
- y = −1 (y ≤ −2 is impossible): (p,q) = 2v_n − v_{n−1}.
So (p,q) = a·v_m + b·v_{m−1} for some m and some |a|, |b| ≤ 4. ∎

**Step 4 (finite check).** [checked by computer: k5theorem.py, exact integer arithmetic]
- For each (p,q), d² must be a root of N₅D² − 5N₃D + 4N₁ = 0, N_j = Bp^j − Aq^j, so each candidate is decided exactly.
- All |a|, |b| ≤ 6 were tested for every consecutive pair of convergents with q < 10^1008 (about 94,000 candidates per ratio).
- Every partial quotient was certified by exact sign tests of Bp⁵ − Aq⁵, so no floating-point value is trusted.
- All s ≤ 10⁶ were searched directly.
Solutions of B·f(t) = A·f(s) with t > s ≥ 3 and s < 10^1008, as (a,b):
(15,16), (10,11), (5,6), (1,2): the overlapping collisions. (3,5), (3,6): products match but the LCMs differ.
No solution has b ≥ a+5 and equal LCMs. ∎

**Independent check.** A direct LCM search over all blocks starting below 2,000,000 finds the same four overlapping collisions and nothing else.

**Assumed / not done.** Steps 2 and 3 are hand proofs that have not been formalised or checked by a second person. One program, one run.
