import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Finset

namespace TwoLists

/-! ### One-variable inequalities -/

lemma two_rpow (x : ℝ) : (2:ℝ) ^ x = Real.exp (Real.log 2 * x) :=
  Real.rpow_def_of_pos two_pos x

lemma four_rpow (x : ℝ) : (4:ℝ) ^ x = Real.exp (Real.log 2 * (2 * x)) := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, Real.log_pow]; norm_num
  rw [Real.rpow_def_of_pos (by norm_num), h]; congr 1; ring

lemma exp_chord (a b s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Real.exp ((1 - s) * a + s * b) ≤ (1 - s) * Real.exp a + s * Real.exp b := by
  have := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b) (sub_nonneg.2 h1) h0 (by ring)
  simpa [smul_eq_mul] using this

lemma exp_neg_log_two : Real.exp (-Real.log 2) = 1 / 2 := by
  rw [Real.exp_neg, Real.exp_log two_pos]; norm_num

lemma exp_neg_two_log_two : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
  rw [show -(2 * Real.log 2) = -Real.log 2 + -Real.log 2 by ring, Real.exp_add, exp_neg_log_two]
  norm_num

/-- `1 - d/2 ≤ 2^(-d^2)` on `[0,1]`. -/
lemma ineqA (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    1 - d / 2 ≤ Real.exp (-(Real.log 2 * d ^ 2)) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  rcases le_total d (7/10) with h | h
  · have e := Real.add_one_le_exp (-(Real.log 2 * d ^ 2))
    have : Real.log 2 * d ≤ 1 / 2 := by nlinarith
    nlinarith
  · have e := Real.add_one_le_exp (Real.log 2 * (1 - d ^ 2))
    have h2 : Real.exp (-(Real.log 2 * d ^ 2)) = 1 / 2 * Real.exp (Real.log 2 * (1 - d ^ 2)) := by
      rw [← exp_neg_log_two, ← Real.exp_add]; congr 1; ring
    rw [h2]
    have h3 : 1 ≤ Real.log 2 * (1 + d) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 h1)]

lemma exp_half_le : Real.exp (1 / 2) ≤ 5 / 3 := by
  have h : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have := Real.exp_one_lt_d9
  by_contra hc
  push Not at hc
  nlinarith

lemma ineqG (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    (1 - d / 2) * Real.exp (2 * Real.log 2 * d - 1 + Real.exp (-(2 * Real.log 2 * d))) ≤ 1 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  rcases le_total d (1/2) with h | h
  · have c := exp_chord 0 (-Real.log 2) (2 * d) (by linarith) (by linarith)
    rw [exp_neg_log_two, Real.exp_zero,
      show (1 - 2 * d) * 0 + 2 * d * -Real.log 2 = -(2 * Real.log 2 * d) by ring] at c
    have e : Real.exp (2 * Real.log 2 * d - 1 + Real.exp (-(2 * Real.log 2 * d)))
        ≤ Real.exp (d / 2) := Real.exp_le_exp.2 (by nlinarith)
    have e2 := Real.add_one_le_exp (-(d / 2))
    calc _ ≤ Real.exp (-(d / 2)) * Real.exp (d / 2) :=
          mul_le_mul (by linarith) e (Real.exp_pos _).le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  · have c := exp_chord (-Real.log 2) (-(2 * Real.log 2)) (2 * d - 1) (by linarith) (by linarith)
    rw [exp_neg_log_two, exp_neg_two_log_two,
      show (1 - (2 * d - 1)) * -Real.log 2 + (2 * d - 1) * -(2 * Real.log 2)
        = -(2 * Real.log 2 * d) by ring] at c
    have e2 := Real.add_one_le_exp ((1 - d / 2) / (3 / 5) - 1)
    have e3 : 1 - d / 2 ≤ 3 / 5 * Real.exp ((1 - d / 2) / (3 / 5) - 1) := by linarith
    calc _ ≤ 3 / 5 * Real.exp ((1 - d / 2) / (3 / 5) - 1) *
            Real.exp (2 * Real.log 2 * d - 1 + Real.exp (-(2 * Real.log 2 * d))) :=
          mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le
      _ = 3 / 5 * Real.exp ((1 - d / 2) / (3 / 5) - 1 +
            (2 * Real.log 2 * d - 1 + Real.exp (-(2 * Real.log 2 * d)))) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ 3 / 5 * Real.exp (1 / 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          nlinarith
      _ ≤ 1 := by linarith [exp_half_le]

lemma key3 (d θ : ℝ) (h0 : 0 < d) (h1 : d ≤ 1) (_t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    (1 - d / 2) * (1 + θ * (Real.exp (2 * Real.log 2 * d) - 1))
      ≤ Real.exp (θ * ((1 - d / 2) * (2 * Real.log 2 * d))) := by
  have l1 := Real.log_two_gt_d9
  have hx : 0 < 1 - d / 2 := by linarith
  have hz : 0 < 2 * Real.log 2 * d := by positivity
  have hG := ineqG d h0.le h1
  have hA := ineqA d h0.le h1
  have hpdef : (1 - d / 2) * (2 * Real.log 2 * d)
      = 2 * Real.log 2 * d + -(Real.log 2 * d ^ 2) := by ring
  have hxz : (1 - d / 2) * (2 * Real.log 2 * d) ≤ 2 * Real.log 2 * d := by nlinarith
  have hp0 : 0 < (1 - d / 2) * (2 * Real.log 2 * d) := mul_pos hx hz
  have ha : (1 - d / 2) * Real.exp (2 * Real.log 2 * d)
      ≤ Real.exp ((1 - d / 2) * (2 * Real.log 2 * d)) := by
    rw [hpdef, Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le
  generalize 2 * Real.log 2 * d = z at *
  generalize (1 - d / 2) * z = p at *
  generalize 1 - d / 2 = x at *
  have hE : 0 < Real.exp z := Real.exp_pos z
  have hEn : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
  have hm := Real.add_one_le_exp z
  rcases le_total p (1 - Real.exp (-z)) with h | h
  · have e := Real.add_one_le_exp (-((1 - θ) * p))
    have e1 : Real.exp (θ * p) = Real.exp p * Real.exp (-((1 - θ) * p)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : 1 - (1 - θ) * (1 - Real.exp (-z)) ≤ Real.exp (-((1 - θ) * p)) := by
      nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 t1)]
    rw [e1]
    calc x * (1 + θ * (Real.exp z - 1))
        = x * Real.exp z * (1 - (1 - θ) * (1 - Real.exp (-z))) := by
          linear_combination (-(x * (1 - θ))) * hEn
      _ ≤ x * Real.exp z * Real.exp (-((1 - θ) * p)) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
  · -- `q = p / m`, the inverse of `r`
    have hm0 : 0 < Real.exp z - 1 := by linarith
    obtain ⟨q, hq⟩ : ∃ q, q = p / (Real.exp z - 1) := ⟨_, rfl⟩
    have hqm : q * (Real.exp z - 1) = p := by rw [hq]; field_simp
    have hq0 : 0 < q := by rw [hq]; positivity
    have hq1 : q ≤ 1 := by rw [hq, div_le_one hm0]; linarith
    have hqE : Real.exp (-z) ≤ q := by
      rw [hq, le_div_iff₀ hm0]; nlinarith
    -- `1 + θ m ≤ q⁻¹ exp (q + θ p - 1)`
    have f1 : q * (1 + θ * (Real.exp z - 1)) ≤ Real.exp (q - 1) * Real.exp (θ * p) := by
      rw [← Real.exp_add]
      have := Real.add_one_le_exp (q - 1 + θ * p)
      calc q * (1 + θ * (Real.exp z - 1)) = q - 1 + θ * p + 1 := by rw [← hqm]; ring
        _ ≤ _ := this
    -- `exp (q - 1) ≤ q exp (z - 1 + exp (-z))`
    have f2 : Real.exp (q - 1) ≤ q * Real.exp (z - 1 + Real.exp (-z)) := by
      have g1 := Real.one_sub_inv_le_log_of_pos (mul_pos hq0 hE)
      have g2 : (q * Real.exp z)⁻¹ = Real.exp (-z) / q := by
        rw [mul_inv, ← Real.exp_neg]; ring
      rw [g2, Real.log_mul hq0.ne' hE.ne', Real.log_exp] at g1
      have g3 : q - Real.exp (-z) ≤ 1 - Real.exp (-z) / q := by
        rw [show 1 - Real.exp (-z) / q = (q - Real.exp (-z)) / q by field_simp]
        rw [le_div_iff₀ hq0]
        nlinarith
      calc Real.exp (q - 1) ≤ Real.exp (Real.log q + (z - 1 + Real.exp (-z))) :=
            Real.exp_le_exp.2 (by linarith)
        _ = _ := by rw [Real.exp_add, Real.exp_log hq0]
    have f3 : q * (x * (1 + θ * (Real.exp z - 1))) ≤ q * Real.exp (θ * p) := by
      calc q * (x * (1 + θ * (Real.exp z - 1))) = x * (q * (1 + θ * (Real.exp z - 1))) := by ring
        _ ≤ x * (q * Real.exp (z - 1 + Real.exp (-z)) * Real.exp (θ * p)) := by
            refine mul_le_mul_of_nonneg_left (f1.trans ?_) hx.le
            exact mul_le_mul_of_nonneg_right f2 (Real.exp_pos _).le
        _ = q * Real.exp (θ * p) * (x * Real.exp (z - 1 + Real.exp (-z))) := by ring
        _ ≤ q * Real.exp (θ * p) * 1 := mul_le_mul_of_nonneg_left hG (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_left f3 hq0

lemma scalar3 (d e τ : ℝ) (h0 : 0 < d) (h1 : d ≤ 1) (t0 : 0 ≤ τ) (t1 : τ ≤ e / 2)
    (t2 : τ ≤ (1 - d / 2) * d) :
    (1 - d / 2) + ((4:ℝ) ^ d - 1) / d * τ ≤ (2:ℝ) ^ e := by
  have hx : 0 < 1 - d / 2 := by linarith
  have hxd : 0 < (1 - d / 2) * d := mul_pos hx h0
  have h2d : 2 - d ≠ 0 := by linarith
  have k := key3 d (τ / ((1 - d / 2) * d)) h0 h1 (by positivity) ((div_le_one hxd).2 t2)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [four_rpow, two_rpow, show Real.log 2 * (2 * d) = 2 * Real.log 2 * d by ring]
  calc _ = (1 - d / 2) * (1 + τ / ((1 - d / 2) * d) * (Real.exp (2 * Real.log 2 * d) - 1)) := by
        field_simp
    _ ≤ _ := k
    _ ≤ _ := by
      apply Real.exp_le_exp.2
      rw [show τ / ((1 - d / 2) * d) * ((1 - d / 2) * (2 * Real.log 2 * d))
        = Real.log 2 * (2 * τ) by field_simp]
      exact mul_le_mul_of_nonneg_left (by linarith) hl.le

lemma scalar4 (d : ℝ) (h1 : 1 < d) : (1 - d / 2) * (4:ℝ) ^ d ≤ (2:ℝ) ^ (d ^ 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [four_rpow, two_rpow, show Real.log 2 * d ^ 2 =
    Real.log 2 * (2 * d) + (-Real.log 2 + Real.log 2 * (d - 1) ^ 2) by ring, Real.exp_add,
    Real.exp_add, exp_neg_log_two, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have : 1 ≤ Real.exp (Real.log 2 * (d - 1) ^ 2) := Real.one_le_exp (by positivity)
  linarith

lemma four_chord (d s : ℝ) (hd : 0 < d) (h0 : 0 ≤ s) (h1 : s ≤ d) :
    (4:ℝ) ^ s ≤ 1 + ((4:ℝ) ^ d - 1) / d * s := by
  have c := exp_chord 0 (Real.log 2 * (2 * d)) (s / d) (by positivity) ((div_le_one hd).2 h1)
  rw [four_rpow, four_rpow]
  rw [Real.exp_zero, show (1 - s / d) * 0 + s / d * (Real.log 2 * (2 * d))
    = Real.log 2 * (2 * s) by field_simp; ring] at c
  calc _ ≤ _ := c
    _ = _ := by ring

/-- First-order condition at an interior minimum. -/
lemma first_order (a b k δ : ℝ) (hδ : 0 < δ)
    (h : ∀ t : ℝ, |t| ≤ δ → a + b ≤ (2:ℝ) ^ (t * k) * (a + b * (4:ℝ) ^ (-t))) :
    k * (a + b) = 2 * b := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hder : HasDerivAt (fun t : ℝ => Real.exp (Real.log 2 * k * t) *
      (a + b * Real.exp (-(2 * Real.log 2) * t))) (Real.log 2 * (k * (a + b) - 2 * b)) 0 := by
    have d1 : HasDerivAt (fun t : ℝ => Real.exp (Real.log 2 * k * t)) (Real.log 2 * k) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul (Real.log 2 * k)).exp
    have d2 : HasDerivAt (fun t : ℝ => Real.exp (-(2 * Real.log 2) * t))
        (-(2 * Real.log 2)) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul (-(2 * Real.log 2))).exp
    have d3 := d1.mul ((d2.const_mul b).const_add a)
    convert d3 using 1
    simp; ring
  have hmin : IsLocalMin (fun t : ℝ => Real.exp (Real.log 2 * k * t) *
      (a + b * Real.exp (-(2 * Real.log 2) * t))) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with t ht
    have ht' : |t| ≤ δ := by simpa [Real.dist_eq] using (Metric.mem_ball.1 ht).le
    have := h t ht'
    rw [two_rpow, four_rpow] at this
    simp only [mul_zero, Real.exp_zero, mul_one, one_mul]
    rw [show Real.log 2 * (t * k) = Real.log 2 * k * t by ring,
      show Real.log 2 * (2 * -t) = -(2 * Real.log 2) * t by ring] at this
    exact this
  have := hmin.hasDerivAt_eq_zero hder
  rcases mul_eq_zero.1 this with h | h <;> linarith

/-- Second-order condition along `e_u - e_v` at an interior minimum. -/
lemma second_order (Z b c k δ : ℝ) (hδ : 0 < δ) (hZ : 0 < Z) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, |t| ≤ δ → Z ≤ (2:ℝ) ^ (t * k - t ^ 2) *
      ((Z - b - c) + b * (4:ℝ) ^ (-t) + c * (4:ℝ) ^ t)) :
    2 * Z < 3 * (b + c) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  obtain ⟨t, ht0, htδ, ht4⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ δ ∧ t ≤ 1 / 4 :=
    ⟨min δ (1/4), by positivity, min_le_left _ _, min_le_right _ _⟩
  have p1 := h t (by rwa [abs_of_pos ht0])
  have p2 := h (-t) (by rwa [abs_neg, abs_of_pos ht0])
  simp only [four_rpow, two_rpow, neg_neg] at p1 p2
  set L := Real.log 2
  have q1 : Z * Real.exp (L * t ^ 2) * Real.exp (-(L * (t * k))) ≤
      (Z - b - c) + b * Real.exp (L * (2 * -t)) + c * Real.exp (L * (2 * t)) := by
    have := mul_le_mul_of_nonneg_right p1 (Real.exp_pos (L * t ^ 2 + -(L * (t * k)))).le
    rw [mul_right_comm, ← Real.exp_add,
      show L * (t * k - t ^ 2) + (L * t ^ 2 + -(L * (t * k))) = 0 by ring, Real.exp_zero, one_mul,
      Real.exp_add, ← mul_assoc] at this
    exact this
  have q2 : Z * Real.exp (L * t ^ 2) * Real.exp (L * (t * k)) ≤
      (Z - b - c) + b * Real.exp (L * (2 * t)) + c * Real.exp (L * (2 * -t)) := by
    have := mul_le_mul_of_nonneg_right p2 (Real.exp_pos (L * t ^ 2 + L * (t * k))).le
    rw [mul_right_comm, ← Real.exp_add,
      show L * (-t * k - (-t) ^ 2) + (L * t ^ 2 + L * (t * k)) = 0 by ring, Real.exp_zero, one_mul,
      Real.exp_add, ← mul_assoc] at this
    exact this
  have r1 : 2 ≤ Real.exp (-(L * (t * k))) + Real.exp (L * (t * k)) := by
    linarith [Real.add_one_le_exp (-(L * (t * k))), Real.add_one_le_exp (L * (t * k))]
  have r2 : Real.exp (L * (2 * t)) + Real.exp (L * (2 * -t)) ≤
      2 * (1 + 2 * L ^ 2 * t ^ 2 + (2 * L ^ 2 * t ^ 2) ^ 2) := by
    have hx0 : 0 ≤ L * (2 * t) := by positivity
    have hx1 : |L * (2 * t)| ≤ 1 := by rw [abs_of_nonneg hx0]; nlinarith
    have hx2 : |L * (2 * -t)| ≤ 1 := by
      rw [show L * (2 * -t) = -(L * (2 * t)) by ring, abs_neg]; exact hx1
    have b1 := (abs_le.1 (Real.exp_bound hx1 (n := 4) (by norm_num))).2
    have b2 := (abs_le.1 (Real.exp_bound hx2 (n := 4) (by norm_num))).2
    rw [show L * (2 * -t) = -(L * (2 * t)) by ring, abs_neg] at b2
    rw [show L * (2 * -t) = -(L * (2 * t)) by ring]
    rw [abs_of_nonneg hx0] at b1 b2
    norm_num [Finset.sum_range_succ, Nat.factorial] at b1 b2
    have : 0 ≤ (L * (2 * t)) ^ 4 := by positivity
    nlinarith
  have r3 := Real.add_one_le_exp (L * t ^ 2)
  have hL2 : L ^ 2 ≤ 0.4805 := by nlinarith
  have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith
  have hy0 : 0 ≤ 2 * L ^ 2 * t ^ 2 := by positivity
  have hy : 2 * L ^ 2 * t ^ 2 ≤ 0.0601 := by nlinarith [sq_nonneg L, sq_nonneg t]
  have s1 : Z * (1 + L * t ^ 2) * 2 ≤ 2 * (Z - b - c) +
      (b + c) * (2 * (1 + 2 * L ^ 2 * t ^ 2 + (2 * L ^ 2 * t ^ 2) ^ 2)) := by
    have u1 : Z * (1 + L * t ^ 2) * 2 ≤ Z * Real.exp (L * t ^ 2) *
        (Real.exp (-(L * (t * k))) + Real.exp (L * (t * k))) := by
      apply mul_le_mul _ r1 (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hZ.le
    have u2 := mul_le_mul_of_nonneg_left r2
      (add_nonneg hb hc)
    nlinarith
  have hLt : 0 < L * t ^ 2 := by positivity
  have s2 : (L * t ^ 2) * Z ≤ (L * t ^ 2) * ((b + c) * (2 * L * (1 + 2 * L ^ 2 * t ^ 2))) := by
    nlinarith
  have s3 := le_of_mul_le_mul_left s2 hLt
  have s4 : 2 * L * (1 + 2 * L ^ 2 * t ^ 2) ≤ 1.48 := by nlinarith
  have s5 := mul_le_mul_of_nonneg_left s4 (add_nonneg hb hc)
  nlinarith

/-! ### The weighted theorem -/

/-- `Q w`: the sum of `w u * w v` over the edges `uv` (half the sum over ordered pairs). -/
noncomputable def edgeWeight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : ℝ := (∑ u, ∑ v, if G.Adj u v then w u * w v else 0) / 2

set_option linter.unusedSectionVars false

section Quadratic

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Weighted degree. -/
noncomputable def deg (w : V → ℝ) (v : V) : ℝ := ∑ u, if G.Adj v u then w u else 0

/-- The symmetric bilinear form with `bil w w = 2 Q w`. -/
noncomputable def bil (x y : V → ℝ) : ℝ := ∑ u, x u * deg G y u

lemma edgeWeight_eq (w : V → ℝ) : edgeWeight G w = bil G w w / 2 := by
  unfold edgeWeight bil deg
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

lemma deg_add (x y : V → ℝ) (v : V) : deg G (x + y) v = deg G x v + deg G y v := by
  unfold deg
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

lemma bil_add_left (x y z : V → ℝ) : bil G (x + y) z = bil G x z + bil G y z := by
  unfold bil
  rw [← sum_add_distrib]
  exact sum_congr rfl fun u _ => by simp [add_mul]

lemma bil_add_right (x y z : V → ℝ) : bil G x (y + z) = bil G x y + bil G x z := by
  unfold bil
  rw [← sum_add_distrib]
  exact sum_congr rfl fun u _ => by rw [deg_add]; ring

lemma bil_comm (x y : V → ℝ) : bil G x y = bil G y x := by
  unfold bil deg
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [G.adj_comm v u]
  split_ifs
  · ring
  · simp

lemma deg_nonneg (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (v : V) : 0 ≤ deg G w v :=
  sum_nonneg fun u _ => by split_ifs <;> simp [hw]

lemma bil_nonneg (x y : V → ℝ) (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) : 0 ≤ bil G x y :=
  sum_nonneg fun u _ => mul_nonneg (hx u) (deg_nonneg G y hy u)

variable [DecidableEq V]

lemma bil_single (v : V) (t : ℝ) (y : V → ℝ) : bil G (Pi.single v t) y = t * deg G y v := by
  unfold bil
  rw [sum_eq_single v]
  · simp
  · intro u _ hu; simp [Pi.single_eq_of_ne hu]
  · simp

lemma deg_single (v u : V) (t : ℝ) :
    deg G (Pi.single v t) u = if G.Adj u v then t else 0 := by
  unfold deg
  rw [sum_eq_single v]
  · simp
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · simp

/-- `w` outside `v` and its neighbours. -/
def away (w : V → ℝ) (v : V) : V → ℝ := fun u => if u = v ∨ G.Adj v u then 0 else w u

/-- `w` on the neighbours of `v`. -/
def near (w : V → ℝ) (v : V) : V → ℝ := fun u => if G.Adj v u then w u else 0

lemma away_nonneg (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (v u : V) : 0 ≤ away G w v u := by
  unfold away; split_ifs <;> simp [hw]

lemma near_nonneg (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (v u : V) : 0 ≤ near G w v u := by
  unfold near; split_ifs <;> simp [hw]

lemma sum_near (w : V → ℝ) (v : V) : ∑ u, near G w v u = deg G w v := rfl

lemma decomp (w : V → ℝ) (v : V) : w = away G w v + near G w v + Pi.single v (w v) := by
  funext u
  by_cases h : u = v
  · subst h; simp [away, near]
  · by_cases h' : G.Adj v u <;> simp [away, near, h, h']

lemma deg_away (w : V → ℝ) (v : V) : deg G (away G w v) v = 0 := by
  unfold deg away
  refine sum_eq_zero fun u _ => ?_
  split_ifs with h1 h2 <;> simp_all

lemma deg_near (w : V → ℝ) (v : V) : deg G (near G w v) v = deg G w v := by
  unfold deg near
  refine sum_congr rfl fun u _ => ?_
  split_ifs <;> rfl

lemma bil_near (w : V → ℝ) (v : V) : bil G (near G w v) w =
    bil G (near G w v) (away G w v) + bil G (near G w v) (near G w v) + w v * deg G w v := by
  have h : bil G (near G w v) w =
      bil G (near G w v) (away G w v + near G w v + Pi.single v (w v)) := by rw [← decomp]
  rw [h, bil_add_right, bil_add_right, bil_comm G _ (Pi.single v (w v)), bil_single, deg_near]

lemma edgeWeight_split (w : V → ℝ) (v : V) : edgeWeight G w =
    edgeWeight G (away G w v) + bil G (near G w v) w - bil G (near G w v) (near G w v) / 2 := by
  have h : bil G w w = bil G (away G w v + near G w v + Pi.single v (w v))
      (away G w v + near G w v + Pi.single v (w v)) := by rw [← decomp]
  rw [bil_near, edgeWeight_eq, edgeWeight_eq, h]
  simp only [bil_add_right, bil_add_left]
  rw [bil_comm G (away G w v) (Pi.single v (w v)), bil_comm G (near G w v) (Pi.single v (w v)),
    bil_comm G (away G w v) (near G w v)]
  simp only [bil_single, deg_away, deg_near, deg_single, G.irrefl, ite_false]
  ring

lemma sum_split (w : V → ℝ) (v : V) (S : Finset V) (hv : v ∉ S) :
    ∑ u ∈ S, w u = ∑ u ∈ S, away G w v u + ∑ u ∈ S, near G w v u := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  have : u ≠ v := fun h => hv (h ▸ hu)
  by_cases h' : G.Adj v u <;> simp [away, near, this, h']

lemma sum_near_le (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (v : V) (S : Finset V) :
    ∑ u ∈ S, near G w v u ≤ deg G w v := by
  rw [← sum_near]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun u _ _ => near_nonneg G w hw v u

omit [Fintype V] in
lemma sum_single (S : Finset V) (v : V) (t : ℝ) :
    ∑ u ∈ S, (Pi.single v t : V → ℝ) u = if v ∈ S then t else 0 := by
  simp [Pi.single_apply]

end Quadratic

section Core

variable {V ι : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (R : ι → Finset V)

/-- The function `F` of the theorem, over a finite set `s` of indices. -/
noncomputable def F (s : Finset ι) (w : V → ℝ) : ℝ :=
  (2:ℝ) ^ (edgeWeight G w) * ∑ i ∈ s, (4:ℝ) ^ (-(∑ v ∈ R i, w v))

lemma continuous_F (s : Finset ι) : Continuous (F G R s) := by
  have h1 : Continuous (fun w : V → ℝ => edgeWeight G w) := by
    unfold edgeWeight
    refine Continuous.div_const (continuous_finsetSum _ fun u _ =>
      continuous_finsetSum _ fun v _ => ?_) 2
    split_ifs
    · exact (continuous_apply u).mul (continuous_apply v)
    · exact continuous_const
  have h2 : ∀ i, Continuous (fun w : V → ℝ => -(∑ v ∈ R i, w v)) := fun i =>
    (continuous_finsetSum _ fun v _ => continuous_apply v).neg
  unfold F
  exact ((Real.continuous_const_rpow (by norm_num)).comp h1).mul
    (continuous_finsetSum _ fun i _ => (Real.continuous_const_rpow (by norm_num)).comp (h2 i))

/-- Passing to the smaller jam: if the loss is paid for by the edges, then `F ≥ 1`. -/
lemma finish (s : Finset ι) (w : V → ℝ) (v : V) (e : ℝ)
    (h1 : 1 ≤ (2:ℝ) ^ (edgeWeight G (away G w v)) *
      ∑ i ∈ s.filter (fun i => v ∉ R i), (4:ℝ) ^ (-(∑ u ∈ R i, away G w v u)))
    (he : edgeWeight G (away G w v) + e ≤ edgeWeight G w)
    (h2 : ∑ i ∈ s.filter (fun i => v ∉ R i), (4:ℝ) ^ (-(∑ u ∈ R i, w u)) *
        (4:ℝ) ^ (∑ u ∈ R i, near G w v u)
      ≤ (2:ℝ) ^ e * ∑ i ∈ s, (4:ℝ) ^ (-(∑ u ∈ R i, w u))) :
    1 ≤ F G R s w := by
  have h3 : ∑ i ∈ s.filter (fun i => v ∉ R i), (4:ℝ) ^ (-(∑ u ∈ R i, away G w v u)) =
      ∑ i ∈ s.filter (fun i => v ∉ R i), (4:ℝ) ^ (-(∑ u ∈ R i, w u)) *
        (4:ℝ) ^ (∑ u ∈ R i, near G w v u) := by
    refine sum_congr rfl fun i hi => ?_
    rw [← Real.rpow_add (by norm_num), sum_split G w v (R i) (mem_filter.1 hi).2]
    congr 1; ring
  rw [h3] at h1
  have hS : 0 ≤ ∑ i ∈ s, (4:ℝ) ^ (-(∑ u ∈ R i, w u)) := sum_nonneg fun i _ => by positivity
  calc 1 ≤ _ := h1
    _ ≤ (2:ℝ) ^ (edgeWeight G (away G w v)) *
        ((2:ℝ) ^ e * ∑ i ∈ s, (4:ℝ) ^ (-(∑ u ∈ R i, w u))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2:ℝ) ^ (edgeWeight G (away G w v) + e) * ∑ i ∈ s, (4:ℝ) ^ (-(∑ u ∈ R i, w u)) := by
        rw [Real.rpow_add two_pos]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) he) hS

/-- Comparing `F` at `w` and `w + y`. -/
lemma compare (s : Finset ι) (w y : V → ℝ) (h : F G R s w ≤ F G R s (w + y)) :
    ∑ i ∈ s, (4:ℝ) ^ (-(∑ u ∈ R i, w u)) ≤ (2:ℝ) ^ (bil G y w + bil G y y / 2) *
      ∑ i ∈ s, (4:ℝ) ^ (-(∑ u ∈ R i, w u)) * (4:ℝ) ^ (-(∑ u ∈ R i, y u)) := by
  have h1 : edgeWeight G (w + y) = edgeWeight G w + (bil G y w + bil G y y / 2) := by
    rw [edgeWeight_eq, edgeWeight_eq, bil_add_left, bil_add_right, bil_add_right, bil_comm G w y]
    ring
  have h2 : ∀ i, (4:ℝ) ^ (-(∑ u ∈ R i, (w + y) u)) =
      (4:ℝ) ^ (-(∑ u ∈ R i, w u)) * (4:ℝ) ^ (-(∑ u ∈ R i, y u)) := fun i => by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    simp only [Pi.add_apply, sum_add_distrib]; ring
  unfold F at h
  simp only [h1, h2] at h
  rw [Real.rpow_add two_pos, mul_assoc] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- Steps 3 and 4: the inequality for one colour. -/
lemma one_colour (s : Finset ι) (m σ : ι → ℝ) (p : ι → Prop) [DecidablePred p] (d e : ℝ)
    (hm : ∀ i, 0 < m i) (h0 : 0 ≤ d) (he : 0 ≤ e)
    (hσ0 : ∀ i, 0 ≤ σ i) (hσ : ∀ i, σ i ≤ d)
    (hp : ∑ i ∈ s.filter p, m i = (1 - d / 2) * ∑ i ∈ s, m i)
    (hE : ∑ i ∈ s, m i * σ i = e / 2 * ∑ i ∈ s, m i)
    (hde : d ≤ 1 ∨ d ^ 2 ≤ e) :
    ∑ i ∈ s.filter p, m i * (4:ℝ) ^ (σ i) ≤ (2:ℝ) ^ e * ∑ i ∈ s, m i := by
  have hZ : 0 ≤ ∑ i ∈ s, m i := sum_nonneg fun i _ => (hm i).le
  have hx : 0 ≤ (1 - d / 2) * ∑ i ∈ s, m i := by
    rw [← hp]; exact sum_nonneg fun i _ => (hm i).le
  by_cases hd1 : d ≤ 1
  · rcases h0.eq_or_lt with hd | hd
    · have h1 : (1:ℝ) ≤ (2:ℝ) ^ e := Real.one_le_rpow (by norm_num) he
      have h2 : ∑ i ∈ s.filter p, m i * (4:ℝ) ^ (σ i) = ∑ i ∈ s.filter p, m i := by
        refine sum_congr rfl fun i _ => ?_
        have : σ i = 0 := le_antisymm (hd ▸ hσ i) (hσ0 i)
        simp [this]
      rw [h2, hp, ← hd]
      nlinarith
    · rcases hZ.eq_or_lt with hZ0 | hZ0
      · have hs : s = ∅ := by
          by_contra hne
          exact (sum_pos (fun i _ => hm i) (nonempty_iff_ne_empty.2 hne)).ne hZ0
        simp [hs]
      have hK : 0 ≤ ((4:ℝ) ^ d - 1) / d := by
        have : (1:ℝ) ≤ (4:ℝ) ^ d := Real.one_le_rpow (by norm_num) h0
        exact div_nonneg (by linarith) h0
      have hT0 : 0 ≤ ∑ i ∈ s.filter p, m i * σ i :=
        sum_nonneg fun i _ => mul_nonneg (hm i).le (hσ0 i)
      have hT1 : ∑ i ∈ s.filter p, m i * σ i ≤ e / 2 * ∑ i ∈ s, m i := by
        rw [← hE]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun i _ _ => mul_nonneg (hm i).le (hσ0 i)
      have hT2 : ∑ i ∈ s.filter p, m i * σ i ≤ (1 - d / 2) * d * ∑ i ∈ s, m i := by
        calc _ ≤ ∑ i ∈ s.filter p, m i * d :=
              sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hσ i) (hm i).le
          _ = _ := by rw [← sum_mul, hp]; ring
      have key := scalar3 d e ((∑ i ∈ s.filter p, m i * σ i) / ∑ i ∈ s, m i) hd hd1
        (by positivity) ((div_le_iff₀ hZ0).2 hT1) ((div_le_iff₀ hZ0).2 hT2)
      calc _ ≤ ∑ i ∈ s.filter p, (m i + ((4:ℝ) ^ d - 1) / d * (m i * σ i)) := by
            refine sum_le_sum fun i _ => ?_
            have := mul_le_mul_of_nonneg_left (four_chord d (σ i) hd (hσ0 i) (hσ i)) (hm i).le
            linarith
        _ = ((1 - d / 2) + ((4:ℝ) ^ d - 1) / d *
              ((∑ i ∈ s.filter p, m i * σ i) / ∑ i ∈ s, m i)) * ∑ i ∈ s, m i := by
            rw [sum_add_distrib, hp, ← mul_sum]
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right key hZ
  · push Not at hd1
    have he' : d ^ 2 ≤ e := hde.resolve_left (not_le.2 hd1)
    calc _ ≤ ∑ i ∈ s.filter p, m i * (4:ℝ) ^ d := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hm i).le
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hσ i)
      _ = (1 - d / 2) * (4:ℝ) ^ d * ∑ i ∈ s, m i := by rw [← sum_mul, hp]; ring
      _ ≤ (2:ℝ) ^ (d ^ 2) * ∑ i ∈ s, m i := mul_le_mul_of_nonneg_right (scalar4 d hd1) hZ
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) he') hZ

theorem core (U : Finset V) : ∀ s : Finset ι,
    (∀ I : Finset V, I ⊆ U → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → ∃ i ∈ s, Disjoint I (R i)) →
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → (∀ v, v ∉ U → w v = 0) → 1 ≤ F G R s w := by
  induction U using Finset.strongInduction with
  | H U ih =>
  intro s hj
  -- the smaller jam obtained from a colour `v`
  have red : ∀ v ∈ U, ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → (∀ v, v ∉ U → w v = 0) →
      1 ≤ (2:ℝ) ^ (edgeWeight G (away G w v)) *
        ∑ i ∈ s.filter (fun i => v ∉ R i), (4:ℝ) ^ (-(∑ u ∈ R i, away G w v u)) := by
    intro v hv w hw hsupp
    refine ih (U.filter (fun u => ¬ (u = v ∨ G.Adj v u))) ?_ (s.filter (fun i => v ∉ R i)) ?_
      (away G w v) (away_nonneg G w hw v) ?_
    · refine (filter_ssubset).2 ⟨v, hv, by simp⟩
    · intro I hI hind
      have hI' : ∀ u ∈ I, u ∈ U ∧ u ≠ v ∧ ¬ G.Adj v u := fun u hu => by
        have := mem_filter.1 (hI hu)
        exact ⟨this.1, fun h => this.2 (Or.inl h), fun h => this.2 (Or.inr h)⟩
      obtain ⟨i, hi, hd⟩ := hj (insert v I) (insert_subset hv fun u hu => (hI' u hu).1) (by
        intro a ha b hb
        rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
        · rw [ha', hb']; exact G.irrefl
        · rw [ha']; exact (hI' b hb').2.2
        · rw [hb']; exact fun h => (hI' a ha').2.2 h.symm
        · exact hind a ha' b hb')
      rw [disjoint_insert_left] at hd
      exact ⟨i, mem_filter.2 ⟨hi, hd.1⟩, hd.2⟩
    · intro u hu
      unfold away
      split_ifs with h
      · rfl
      · exact hsupp u fun hU => hu (mem_filter.2 ⟨hU, h⟩)
  -- a weight of at least 2 is impossible
  have big : ∀ v ∈ U, ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → (∀ v, v ∉ U → w v = 0) →
      2 ≤ w v → 1 ≤ F G R s w := by
    intro v hv w hw hsupp h2
    refine finish G R s w v (2 * deg G w v) (red v hv w hw hsupp) ?_ ?_
    · rw [edgeWeight_split G w v, bil_near]
      have a1 := bil_nonneg G _ _ (near_nonneg G w hw v) (away_nonneg G w hw v)
      have a2 := bil_nonneg G _ _ (near_nonneg G w hw v) (near_nonneg G w hw v)
      have a3 := mul_le_mul_of_nonneg_right h2 (deg_nonneg G w hw v)
      linarith
    · have h4 : (2:ℝ) ^ (2 * deg G w v) = (4:ℝ) ^ (deg G w v) := by
        rw [two_rpow, four_rpow]
      rw [h4, mul_sum]
      calc _ ≤ ∑ i ∈ s.filter (fun i => v ∉ R i),
            (4:ℝ) ^ (deg G w v) * (4:ℝ) ^ (-(∑ u ∈ R i, w u)) := by
            refine sum_le_sum fun i _ => ?_
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (sum_near_le G w hw v (R i))
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by positivity
  by_contra hcon
  push Not at hcon
  obtain ⟨w0, hw0, hs0, hF0⟩ := hcon
  -- the minimum on the box
  let K : Set (V → ℝ) := Set.pi Set.univ (fun v => Set.Icc 0 (if v ∈ U then 2 else 0))
  have hK : IsCompact K := isCompact_univ_pi fun v => isCompact_Icc
  have memK : ∀ w : V → ℝ, w ∈ K ↔ ∀ v, 0 ≤ w v ∧ w v ≤ if v ∈ U then 2 else 0 := by
    intro w; simp only [K, Set.mem_univ_pi, Set.mem_Icc]
  have hw0K : w0 ∈ K := by
    rw [memK]
    intro v
    refine ⟨hw0 v, ?_⟩
    split_ifs with hv
    · by_contra hc
      exact absurd (big v hv w0 hw0 hs0 (not_le.1 hc).le) (not_le.2 hF0)
    · exact (hs0 v hv).le
  obtain ⟨w, hwK, hmin⟩ := hK.exists_isMinOn ⟨w0, hw0K⟩ (continuous_F G R s).continuousOn
  have hFw : F G R s w < 1 := lt_of_le_of_lt (hmin hw0K) hF0
  have hK1 := (memK w).1 hwK
  have hw : ∀ v, 0 ≤ w v := fun v => (hK1 v).1
  have hsupp : ∀ v, v ∉ U → w v = 0 := fun v hv => by
    have := (hK1 v).2
    rw [ite_eq_right hv] at this
    exact le_antisymm this (hw v)
  have posU : ∀ v, 0 < w v → v ∈ U := fun v hv => by
    by_contra h; exact hv.ne' (hsupp v h)
  have lt2 : ∀ v, 0 < w v → w v < 2 := fun v hv => by
    by_contra h
    exact absurd (big v (posU v hv) w hw hsupp (not_lt.1 h)) (not_le.2 hFw)
  have hsne : s.Nonempty := by
    obtain ⟨i, hi, _⟩ := hj ∅ (empty_subset _) (by simp)
    exact ⟨i, hi⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ι → ℝ, m = fun i => (4:ℝ) ^ (-(∑ u ∈ R i, w u)) := ⟨_, rfl⟩
  have hm : ∀ i, 0 < m i := fun i => by rw [hmdef]; positivity
  have hZ : 0 < ∑ i ∈ s, m i := sum_pos (fun i _ => hm i) hsne
  have cmp : ∀ y : V → ℝ, w + y ∈ K → ∑ i ∈ s, m i ≤ (2:ℝ) ^ (bil G y w + bil G y y / 2) *
      ∑ i ∈ s, m i * (4:ℝ) ^ (-(∑ u ∈ R i, y u)) := by
    intro y hy
    rw [hmdef]
    exact compare G R s w y (hmin hy)
  -- first-order condition (1)
  have hd : ∀ v, 0 < w v →
      deg G w v * ∑ i ∈ s, m i = 2 * ∑ i ∈ s, if v ∈ R i then m i else 0 := by
    intro v hv
    have hab : ∑ i ∈ s, m i = (∑ i ∈ s, if v ∈ R i then 0 else m i) +
        ∑ i ∈ s, if v ∈ R i then m i else 0 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hab]
    refine first_order _ _ (deg G w v) (min (w v) (2 - w v))
      (lt_min hv (by linarith [lt2 v hv])) fun t ht => ?_
    have ht1 := abs_le.1 (ht.trans (min_le_left _ _))
    have ht2 := abs_le.1 (ht.trans (min_le_right _ _))
    have c := cmp (Pi.single v t) (by
      rw [memK]
      intro u
      by_cases hu : u = v
      · subst hu
        rw [ite_eq_left (posU u hv)]
        simp only [Pi.add_apply, Pi.single_eq_same]
        constructor <;> linarith
      · simpa [Pi.single_eq_of_ne hu] using hK1 u)
    rw [bil_single, bil_single, deg_single, ite_eq_right G.irrefl, hab] at c
    refine c.trans (le_of_eq ?_)
    congr 1
    · congr 1; ring
    · rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_single]
      split_ifs <;> simp
  -- second-order condition
  have hsec : ∀ u v, 0 < w u → 0 < w v → G.Adj u v → 2 * ∑ i ∈ s, m i <
      3 * ((∑ i ∈ s, if u ∈ R i ∧ v ∉ R i then m i else 0) +
        ∑ i ∈ s, if u ∉ R i ∧ v ∈ R i then m i else 0) := by
    intro u v hu hv huv
    have huv' : u ≠ v := huv.ne
    refine second_order _ _ _ (deg G w u - deg G w v)
      (min (min (w u) (2 - w u)) (min (w v) (2 - w v)))
      (lt_min (lt_min hu (by linarith [lt2 u hu])) (lt_min hv (by linarith [lt2 v hv]))) hZ
      (sum_nonneg fun i _ => by split_ifs <;> simp [(hm i).le])
      (sum_nonneg fun i _ => by split_ifs <;> simp [(hm i).le]) fun t ht => ?_
    have a1 := ht.trans (min_le_left _ _)
    have a2 := ht.trans (min_le_right _ _)
    have ht1 := abs_le.1 (a1.trans (min_le_left _ _))
    have ht2 := abs_le.1 (a1.trans (min_le_right _ _))
    have ht3 := abs_le.1 (a2.trans (min_le_left _ _))
    have ht4 := abs_le.1 (a2.trans (min_le_right _ _))
    have c := cmp (Pi.single u t + Pi.single v (-t)) (by
      rw [memK]
      intro x
      by_cases hxu : x = u
      · subst hxu
        rw [ite_eq_left (posU x hu)]
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne huv']
        constructor <;> linarith
      · by_cases hxv : x = v
        · subst hxv
          rw [ite_eq_left (posU x hv)]
          simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hxu]
          constructor <;> linarith
        · simpa [Pi.single_eq_of_ne hxu, Pi.single_eq_of_ne hxv] using hK1 x)
    simp only [bil_add_left, bil_single, deg_add, deg_single, G.irrefl, huv, huv.symm,
      ite_true, ite_false] at c
    refine c.trans (le_of_eq ?_)
    congr 1
    · congr 1; ring
    · rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, sum_add_distrib, sum_single]
      by_cases h1 : u ∈ R i <;> by_cases h2 : v ∈ R i <;> simp [h1, h2]
  -- no triangles
  have tri : ∀ u v x, 0 < w u → 0 < w v → 0 < w x →
      G.Adj u v → G.Adj v x → G.Adj x u → False := by
    intro u v x hu hv hx huv hvx hxu
    have h1 := hsec u v hu hv huv
    have h2 := hsec v x hv hx hvx
    have h3 := hsec x u hx hu hxu
    have h4 : ((∑ i ∈ s, if u ∈ R i ∧ v ∉ R i then m i else 0) +
          ∑ i ∈ s, if u ∉ R i ∧ v ∈ R i then m i else 0) +
        ((∑ i ∈ s, if v ∈ R i ∧ x ∉ R i then m i else 0) +
          ∑ i ∈ s, if v ∉ R i ∧ x ∈ R i then m i else 0) +
        ((∑ i ∈ s, if x ∈ R i ∧ u ∉ R i then m i else 0) +
          ∑ i ∈ s, if x ∉ R i ∧ u ∈ R i then m i else 0) ≤ 2 * ∑ i ∈ s, m i := by
      simp only [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun i _ => ?_
      have := hm i
      by_cases k1 : u ∈ R i <;> by_cases k2 : v ∈ R i <;> by_cases k3 : x ∈ R i <;>
        simp [k1, k2, k3] <;> linarith
    linarith
  -- `e v` and its properties
  have hnn : ∀ v, 0 < w v → bil G (near G w v) (near G w v) = 0 := by
    intro v hv
    unfold bil deg
    refine sum_eq_zero fun u _ => ?_
    rw [mul_sum]
    refine sum_eq_zero fun x _ => ?_
    unfold near
    by_cases h1 : G.Adj v u
    · by_cases h2 : G.Adj u x
      · by_cases h3 : G.Adj v x
        · rcases (hw u).eq_or_lt with h4 | h4
          · simp [← h4]
          · rcases (hw x).eq_or_lt with h5 | h5
            · simp [← h5]
            · exact (tri v u x hv h4 h5 h1 h2 h3.symm).elim
        · simp [h3]
      · simp [h2]
    · simp [h1]
  have hE : ∀ v, ∑ i ∈ s, m i * ∑ u ∈ R i, near G w v u =
      bil G (near G w v) w / 2 * ∑ i ∈ s, m i := by
    intro v
    have e1 : ∀ i, m i * ∑ u ∈ R i, near G w v u =
        ∑ u, near G w v u * (if u ∈ R i then m i else 0) := by
      intro i
      rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun u => u ∈ R i)]
      rw [sum_eq_zero (s := univ.filter (fun u => ¬ u ∈ R i)) fun u hu => by
        simp [(mem_filter.1 hu).2], add_zero]
      refine sum_congr (by ext; simp) fun u hu => ?_
      have : u ∈ R i := by simpa using hu
      simp [this, mul_comm]
    simp only [e1]
    rw [sum_comm]
    unfold bil
    rw [sum_div, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_sum]
    rcases (hw u).eq_or_lt with h | h
    · simp [near, ← h]
    · have := hd u h
      linear_combination (-(near G w v u) / 2) * this
  have hcompl : ∀ v, 0 < w v →
      ∑ i ∈ s.filter (fun i => v ∉ R i), m i = (1 - deg G w v / 2) * ∑ i ∈ s, m i := by
    intro v hv
    have h1 := sum_filter_add_sum_filter_not s (fun i => v ∈ R i) m
    have h2 := hd v hv
    rw [← sum_filter] at h2
    linarith
  -- it is enough to find one good colour
  have good : ∀ v, 0 < w v →
      (deg G w v ≤ 1 ∨ deg G w v ^ 2 ≤ bil G (near G w v) w) → False := by
    intro v hv hde
    refine absurd (finish G R s w v (bil G (near G w v) w) (red v (posU v hv) w hw hsupp) ?_ ?_)
      (not_le.2 hFw)
    · rw [edgeWeight_split G w v, hnn v hv]; linarith
    · have := one_colour s m (fun i => ∑ u ∈ R i, near G w v u) (fun i => v ∉ R i)
        (deg G w v) (bil G (near G w v) w) hm (deg_nonneg G w hw v)
        (bil_nonneg G _ _ (near_nonneg G w hw v) hw)
        (fun i => sum_nonneg fun u _ => near_nonneg G w hw v u)
        (fun i => sum_near_le G w hw v (R i)) (hcompl v hv) (hE v) hde
      rw [hmdef] at this
      exact this
  by_cases hP : ∃ v, 0 < w v
  · obtain ⟨v0, hv0⟩ := hP
    -- Step 4: summation over all colours
    have hsumeq : ∑ v, w v * bil G (near G w v) w = ∑ v, w v * deg G w v ^ 2 := by
      have e1 : ∀ v, w v * bil G (near G w v) w =
          ∑ u, if G.Adj v u then w v * (w u * deg G w u) else 0 := by
        intro v
        unfold bil
        rw [mul_sum]
        refine sum_congr rfl fun u _ => ?_
        unfold near
        split_ifs <;> simp
      simp only [e1]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      have e2 : w u * deg G w u ^ 2 = (w u * deg G w u) * deg G w u := by ring
      rw [e2]
      conv_rhs => rw [deg.eq_def G w u, ← deg.eq_def G w u]
      nth_rewrite 3 [deg]
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      simp only [G.adj_comm v u]
      split_ifs
      · ring
      · simp
    have hlt : ∑ v, w v * bil G (near G w v) w < ∑ v, w v * deg G w v ^ 2 := by
      refine sum_lt_sum (fun v _ => ?_) ⟨v0, mem_univ _, ?_⟩
      · rcases (hw v).eq_or_lt with h | h
        · simp [← h]
        · refine mul_le_mul_of_nonneg_left ?_ h.le
          by_contra hc
          exact good v h (Or.inr (not_le.1 hc).le)
      · refine mul_lt_mul_of_pos_left ?_ hv0
        by_contra hc
        exact good v0 hv0 (Or.inr (not_lt.1 hc))
    exact hlt.ne hsumeq
  · have hw00 : ∀ v, w v = 0 := fun v => by
      by_contra h
      exact hP ⟨v, lt_of_le_of_ne (hw v) (Ne.symm h)⟩
    have h1 : F G R s w = s.card := by
      unfold F edgeWeight
      simp [hw00]
    rw [h1] at hFw
    have h2 : (1:ℝ) ≤ s.card := by exact_mod_cast hsne.card_pos
    linarith

end Core

/-- **Theorem A.** For every jam and all nonnegative weights, `2^(Q w) * ∑ 4^(-w(S)) ≥ 1`. -/
theorem weighted_jam {V ι : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype ι] (R : ι → Finset V)
    (hjam : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → ∃ i, Disjoint I (R i))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    1 ≤ (2:ℝ) ^ (edgeWeight G w) * ∑ i, (4:ℝ) ^ (-(∑ v ∈ R i, w v)) :=
  core G R univ univ
    (fun I _ hI => (hjam I hI).imp fun i hi => ⟨mem_univ i, hi⟩) w hw
    (fun v hv => (hv (mem_univ v)).elim)

/-! ### Lists of size two against lists of size `b` -/

theorem two_lists_bound (M N b : ℕ) (A : Fin M → Finset ℕ) (B : Fin N → Finset ℕ)
    (hA : ∀ i, (A i).card = 2) (hB : ∀ j, (B j).card = b)
    (hno : ¬ ∃ (f : Fin M → ℕ) (g : Fin N → ℕ),
      (∀ i, f i ∈ A i) ∧ (∀ j, g j ∈ B j) ∧ ∀ i j, f i ≠ g j) :
    (b : ℝ)^2 ≤ (M : ℝ) * Real.logb 2 N := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · -- no lists of size two: some `B j` is empty
    have : ∃ j, B j = ∅ := by
      by_contra hc
      push Not at hc
      choose g hg using hc
      exact hno ⟨fun i => i.elim0, g, fun i => i.elim0, hg, fun i => i.elim0⟩
    obtain ⟨j, hj⟩ := this
    have hb : b = 0 := by rw [← hB j, hj]; simp
    simp [hb]
  -- the finite set of colours
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = univ.biUnion A ∪ univ.biUnion B := ⟨_, rfl⟩
  have hAU : ∀ i, A i ⊆ U := fun i x hx => by
    rw [hU]; exact mem_union_left _ (mem_biUnion.2 ⟨i, mem_univ _, hx⟩)
  have hBU : ∀ j, B j ⊆ U := fun j x hx => by
    rw [hU]; exact mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ _, hx⟩)
  let G : SimpleGraph U :=
    { Adj := fun x y => x ≠ y ∧ ∃ i, x.1 ∈ A i ∧ y.1 ∈ A i
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.imp fun i hi => ⟨hi.2, hi.1⟩⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  let R : Fin N → Finset U := fun j => univ.filter (fun x => x.1 ∈ B j)
  have hR : ∀ j, (R j).card = b := by
    intro j
    rw [← hB j]
    refine card_bij (fun x _ => x.1) (fun x hx => (mem_filter.1 hx).2)
      (fun x _ y _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hBU j hx⟩, by simp [R, hx], rfl⟩)
  have hjam : ∀ I : Finset U, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → ∃ j, Disjoint I (R j) := by
    intro I hI
    by_contra hc
    push Not at hc
    have h1 : ∀ j, ∃ x : U, x ∈ I ∧ x.1 ∈ B j := by
      intro j
      obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 (hc j)
      exact ⟨x, hx, (mem_filter.1 hx').2⟩
    have h2 : ∀ i, ∃ c ∈ A i, ∀ x ∈ I, x.1 ≠ c := by
      intro i
      by_contra hcon
      push Not at hcon
      obtain ⟨p, q, hpq, hpqA⟩ := card_eq_two.1 (hA i)
      obtain ⟨x, hx, hxp⟩ := hcon p (by simp [hpqA])
      obtain ⟨y, hy, hyq⟩ := hcon q (by simp [hpqA])
      refine hI x hx y hy ⟨fun h => hpq (by rw [← hxp, ← hyq, h]), i, ?_, ?_⟩
      · simp [hpqA, hxp]
      · simp [hpqA, hyq]
    choose g hgI hgB using h1
    choose f hfA hfI using h2
    exact hno ⟨f, fun j => (g j).1, hfA, hgB, fun i j h => hfI i (g j) (hgI j) h.symm⟩
  -- at most `2 M` ordered adjacent pairs
  have hedge : ((univ ×ˢ univ : Finset (U × U)).filter (fun p => G.Adj p.1 p.2)).card ≤ M * 2 := by
    calc _ ≤ ((univ : Finset (Fin M)).biUnion (fun i => (A i).offDiag)).card := by
          refine card_le_card_of_injOn (fun p => (p.1.1, p.2.1)) ?_ ?_
          · intro p hp
            obtain ⟨hne, i, h1, h2⟩ := (mem_filter.1 hp).2
            exact mem_coe.2 (mem_biUnion.2 ⟨i, mem_univ _, mem_offDiag.2
              ⟨h1, h2, fun h => hne (Subtype.ext h)⟩⟩)
          · intro p _ q _ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
      _ ≤ ∑ i, ((A i).offDiag).card := card_biUnion_le
      _ = M * 2 := by simp [offDiag_card, hA]
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hQ : edgeWeight G (fun _ => (b:ℝ) / M) ≤ (b:ℝ) ^ 2 / M := by
    have e : (∑ u : U, ∑ v : U, if G.Adj u v then (b:ℝ) / M * (b / M) else 0)
        = (((univ ×ˢ univ : Finset (U × U)).filter (fun p => G.Adj p.1 p.2)).card : ℝ)
          * ((b:ℝ) / M * (b / M)) := by
      rw [← sum_product' (f := fun u v => if G.Adj u v then (b:ℝ) / M * (b / M) else 0),
        ← sum_filter, sum_const, nsmul_eq_mul]
    have hc : (((univ ×ˢ univ : Finset (U × U)).filter (fun p => G.Adj p.1 p.2)).card : ℝ)
        ≤ M * 2 := by exact_mod_cast hedge
    unfold edgeWeight
    rw [e]
    calc _ ≤ (M * 2 : ℝ) * ((b:ℝ) / M * (b / M)) / 2 := by gcongr
      _ = _ := by field_simp
  have key := weighted_jam G R hjam (fun _ => (b:ℝ) / M) (fun _ => by positivity)
  have hsum : ∑ j, (4:ℝ) ^ (-(∑ _v ∈ R j, (b:ℝ) / M)) = N * (4:ℝ) ^ (-((b:ℝ) ^ 2 / M)) := by
    have : ∀ j, ∑ _v ∈ R j, (b:ℝ) / M = (b:ℝ) ^ 2 / M := by
      intro j; rw [sum_const, hR, nsmul_eq_mul]; ring
    simp [this]
  rw [hsum] at key
  have key2 : 1 ≤ (2:ℝ) ^ ((b:ℝ) ^ 2 / M) * (N * (4:ℝ) ^ (-((b:ℝ) ^ 2 / M))) :=
    key.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hQ) (by positivity))
  have hmain : (2:ℝ) ^ ((b:ℝ) ^ 2 / M) ≤ N := by
    have e4 : (4:ℝ) ^ (-((b:ℝ) ^ 2 / M)) =
        (2:ℝ) ^ (-((b:ℝ) ^ 2 / M)) * (2:ℝ) ^ (-((b:ℝ) ^ 2 / M)) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have e1 : (2:ℝ) ^ ((b:ℝ) ^ 2 / M) * (2:ℝ) ^ (-((b:ℝ) ^ 2 / M)) = 1 := by
      rw [← Real.rpow_add two_pos]; simp
    have hpos : (0:ℝ) < (2:ℝ) ^ ((b:ℝ) ^ 2 / M) := by positivity
    calc (2:ℝ) ^ ((b:ℝ) ^ 2 / M) = (2:ℝ) ^ ((b:ℝ) ^ 2 / M) * 1 := by ring
      _ ≤ (2:ℝ) ^ ((b:ℝ) ^ 2 / M) * _ := mul_le_mul_of_nonneg_left key2 hpos.le
      _ = N * ((2:ℝ) ^ ((b:ℝ) ^ 2 / M) * (2:ℝ) ^ (-((b:ℝ) ^ 2 / M))) ^ 2 := by rw [e4]; ring
      _ = N := by rw [e1]; ring
  have hN : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hmain
  have := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hN).2 hmain
  rw [div_le_iff₀ hM'] at this
  linarith

theorem two_lists_sharp (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∃ (A : Fin (k * t^2) → Finset ℕ) (B : Fin (2^k) → Finset ℕ),
      (∀ i, (A i).card = 2) ∧ (∀ j, (B j).card = k * t) ∧
      ¬ ∃ (f : Fin (k * t^2) → ℕ) (g : Fin (2^k) → ℕ),
        (∀ i, f i ∈ A i) ∧ (∀ j, g j ∈ B j) ∧ ∀ i j, f i ≠ g j := by
  classical
  have _ := hk
  have _ := ht
  let eA : Fin k × Fin t × Fin t ≃ Fin (k * t^2) :=
    Fintype.equivFinOfCardEq (by simp [sq])
  let eB : (Fin k → Bool) ≃ Fin (2^k) := Fintype.equivFinOfCardEq (by simp)
  let enc : Fin k × Bool × Fin t → ℕ := fun x => (Fintype.equivFin _ x).1
  have henc : Function.Injective enc := fun x y h =>
    (Fintype.equivFin _).injective (Fin.ext h)
  refine ⟨fun i => {enc ((eA.symm i).1, false, (eA.symm i).2.1),
      enc ((eA.symm i).1, true, (eA.symm i).2.2)},
    fun j => univ.image (fun p : Fin k × Fin t => enc (p.1, eB.symm j p.1, p.2)), ?_, ?_, ?_⟩
  · intro i
    refine card_pair fun h => ?_
    simpa using henc h
  · intro j
    rw [card_image_of_injective]
    · simp
    · intro p q h
      have := henc h
      simp only [Prod.mk.injEq] at this
      exact Prod.ext this.1 this.2.2
  · rintro ⟨f, g, hf, hg, hfg⟩
    have side : ∀ c, ∃ s, ∀ y j, g j ≠ enc (c, s, y) := by
      intro c
      by_contra hc
      push Not at hc
      obtain ⟨x, j, hx⟩ := hc false
      obtain ⟨y, j', hy⟩ := hc true
      have h := hf (eA (c, x, y))
      simp only [Equiv.symm_apply_apply, mem_insert, mem_singleton] at h
      rcases h with h | h
      · exact hfg _ j (h.trans hx.symm)
      · exact hfg _ j' (h.trans hy.symm)
    choose σ hσ using side
    have h := hg (eB σ)
    simp only [Equiv.symm_apply_apply, mem_image, mem_univ, true_and] at h
    obtain ⟨p, hp⟩ := h
    exact hσ p.1 p.2 _ hp.symm

end TwoLists
