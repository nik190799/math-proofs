/-
  Erdős problem 336, case r = 8.

  B is a set of natural numbers (a predicate).  `S B j n` means: n is a sum of exactly j elements of B.
  Reach(8):  from some N0 on, every n is a sum of exactly j elements of B for some j in {1, ..., 8}.
  Spread:    the only d dividing every difference b - b' (b' ≤ b in B) is d = 1.
  Theorem:   from some N on, every n is a sum of exactly 32 elements of B.

  Lean 4 core only (no Mathlib).
-/

/-- `S B j n` : n is a sum of exactly j elements of B. -/
def S (B : Nat → Prop) : Nat → Nat → Prop
  | 0, n => n = 0
  | j+1, n => ∃ b x, B b ∧ S B j x ∧ n = b + x

theorem S_one {B : Nat → Prop} {n : Nat} : S B 1 n ↔ B n := by
  constructor
  · intro h
    have h' : ∃ b x, B b ∧ S B 0 x ∧ n = b + x := h
    obtain ⟨b, x, hb, hx, e⟩ := h'
    have hx0 : x = 0 := hx
    have : n = b := by omega
    rw [this]; exact hb
  · intro h
    exact ⟨n, 0, h, rfl, by omega⟩

theorem S_succ {B : Nat → Prop} {j b x : Nat} (hb : B b) (hx : S B j x) : S B (j+1) (b+x) :=
  ⟨b, x, hb, hx, rfl⟩

theorem S_add {B : Nat → Prop} : ∀ {i j x y : Nat}, S B i x → S B j y → S B (i+j) (x+y) := by
  intro i
  induction i with
  | zero =>
    intro j x y hx hy
    have hx0 : x = 0 := hx
    subst hx0
    rw [Nat.zero_add, Nat.zero_add]; exact hy
  | succ i ih =>
    intro j x y hx hy
    have hx' : ∃ b x', B b ∧ S B i x' ∧ x = b + x' := hx
    obtain ⟨b, x', hb, hx'', e⟩ := hx'
    have h := S_succ hb (ih hx'' hy)
    have e1 : i + 1 + j = i + j + 1 := by omega
    have e2 : x + y = b + (x' + y) := by omega
    rw [e1, e2]; exact h

theorem S2_of {B : Nat → Prop} {a b : Nat} (ha : B a) (hb : B b) : S B 2 (a+b) :=
  S_succ ha (S_one.mpr hb)

theorem S3_of {B : Nat → Prop} {a b c : Nat} (ha : B a) (hb : B b) (hc : B c) : S B 3 (a+b+c) := by
  have h := S_succ ha (S2_of hb hc)
  have e : a + b + c = a + (b + c) := by omega
  rw [e]; exact h

theorem S5_of {B : Nat → Prop} {a b c d e : Nat} (ha : B a) (hb : B b) (hc : B c) (hd : B d) (he : B e) :
    S B 5 (a+b+c+d+e) := by
  have h := S_add (S2_of ha hb) (S3_of hc hd he)
  have e' : a + b + c + d + e = a + b + (c + d + e) := by omega
  rw [e']; exact h

/-- A sum of j ≥ 1 elements has a summand that is at least the average. -/
theorem big_summand {B : Nat → Prop} : ∀ (j n : Nat), S B j n → 0 < j → ∃ c, B c ∧ c ≤ n ∧ n ≤ j * c := by
  intro j
  induction j with
  | zero => intro n _ hj; omega
  | succ j ih =>
    intro n h _
    have h' : ∃ b x, B b ∧ S B j x ∧ n = b + x := h
    obtain ⟨b, x, hb, hx, e⟩ := h'
    by_cases hj0 : j = 0
    · subst hj0
      have hx0 : x = 0 := hx
      exact ⟨b, hb, by omega, by omega⟩
    · obtain ⟨c, hc, hcx, hxc⟩ := ih x hx (by omega)
      by_cases hbc : c ≤ b
      · have hm : j * c ≤ j * b := Nat.mul_le_mul_left j hbc
        refine ⟨b, hb, by omega, ?_⟩
        rw [Nat.succ_mul]; omega
      · refine ⟨c, hc, by omega, ?_⟩
        rw [Nat.succ_mul]; omega

theorem exists_min (P : Nat → Prop) (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  apply Classical.byContradiction
  intro hne
  have key : ∀ n, ∀ m, m < n → ¬ P m := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ k ih =>
      intro m hm hPm
      have hmk : m = k ∨ m < k := by omega
      cases hmk with
      | inl e => subst e; exact hne ⟨m, hPm, ih⟩
      | inr lt => exact ih m lt hPm
  obtain ⟨n, hn⟩ := h
  exact key (n+1) n (by omega) hn

/-! ### Lists of exchanges (β, β') and the identity  Σ β = Σ β' + 1 -/

def P : List (Nat × Nat) → Nat
  | [] => 0
  | p :: t => p.1 + P t

def Q : List (Nat × Nat) → Nat
  | [] => 0
  | p :: t => p.2 + Q t

def V (B : Nat → Prop) : List (Nat × Nat) → Prop
  | [] => True
  | p :: t => B p.1 ∧ B p.2 ∧ V B t

def sw : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: t => (p.2, p.1) :: sw t

theorem P_append (l1 l2 : List (Nat × Nat)) : P (l1 ++ l2) = P l1 + P l2 := by
  induction l1 with
  | nil => simp [P]
  | cons p t ih => simp [P, ih]; omega

theorem Q_append (l1 l2 : List (Nat × Nat)) : Q (l1 ++ l2) = Q l1 + Q l2 := by
  induction l1 with
  | nil => simp [Q]
  | cons p t ih => simp [Q, ih]; omega

theorem V_append {B : Nat → Prop} (l1 l2 : List (Nat × Nat)) (h1 : V B l1) (h2 : V B l2) : V B (l1 ++ l2) := by
  induction l1 with
  | nil => simpa using h2
  | cons p t ih =>
    obtain ⟨a, b, c⟩ := h1
    exact ⟨a, b, ih c⟩

theorem P_sw (l : List (Nat × Nat)) : P (sw l) = Q l := by
  induction l with
  | nil => rfl
  | cons p t ih => simp [P, Q, sw, ih]

theorem Q_sw (l : List (Nat × Nat)) : Q (sw l) = P l := by
  induction l with
  | nil => rfl
  | cons p t ih => simp [P, Q, sw, ih]

theorem V_sw {B : Nat → Prop} (l : List (Nat × Nat)) (h : V B l) : V B (sw l) := by
  induction l with
  | nil => exact h
  | cons p t ih =>
    obtain ⟨a, b, c⟩ := h
    exact ⟨b, a, ih c⟩

/-- `G B k` : k is a combination Σ β - Σ β' of exchanges. -/
def G (B : Nat → Prop) (k : Nat) : Prop := ∃ l, V B l ∧ P l = Q l + k

theorem G_sub {B : Nat → Prop} {a b : Nat} (ha : G B a) (hb : G B b) (hba : b ≤ a) : G B (a - b) := by
  obtain ⟨la, hVa, hPa⟩ := ha
  obtain ⟨lb, hVb, hPb⟩ := hb
  refine ⟨la ++ sw lb, V_append _ _ hVa (V_sw _ hVb), ?_⟩
  rw [P_append, Q_append, P_sw, Q_sw]; omega

theorem G_diff {B : Nat → Prop} {b b' : Nat} (hb : B b) (hb' : B b') (h : b' ≤ b) : G B (b - b') := by
  refine ⟨[(b, b')], ⟨hb, hb', trivial⟩, ?_⟩
  simp [P, Q]; omega

theorem bezout {B : Nat → Prop}
    (spread : ∀ d, (∀ b b', B b → B b' → b' ≤ b → d ∣ b - b') → d = 1) :
    ∃ l, V B l ∧ P l = Q l + 1 := by
  have hpos : ∃ k, 0 < k ∧ G B k := by
    by_cases h : ∃ b b', B b ∧ B b' ∧ b' < b
    · obtain ⟨b, b', hb, hb', hlt⟩ := h
      exact ⟨b - b', by omega, G_diff hb hb' (by omega)⟩
    · exfalso
      have h2 : (2 : Nat) = 1 := by
        apply spread
        intro b b' hb hb' hle
        have hz : b - b' = 0 := by
          apply Classical.byContradiction
          intro hnz
          exact h ⟨b, b', hb, hb', by omega⟩
        rw [hz]; exact Nat.dvd_zero 2
      omega
  obtain ⟨g, ⟨hg0, hGg⟩, hmin⟩ := exists_min (fun k => 0 < k ∧ G B k) hpos
  have key : ∀ n, G B n → n % g = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hG
      by_cases hlt : n < g
      · by_cases hn0 : n = 0
        · subst hn0; exact Nat.zero_mod g
        · exact absurd ⟨by omega, hG⟩ (hmin n hlt)
      · have h1 := ih (n - g) (by omega) (G_sub hG hGg (by omega))
        rw [Nat.mod_eq_sub_mod (by omega)]; exact h1
  have hg1 : g = 1 := by
    apply spread
    intro b b' hb hb' hle
    exact Nat.dvd_of_mod_eq_zero (key _ (G_diff hb hb' hle))
  subst hg1
  exact hGg

/-- Drift: follow the exchanges one at a time. -/
theorem walk (B X : Nat → Prop) (N1 N2 R : Nat)
    (hinv : ∀ c β β', X c → N1 ≤ c → c ≤ N2 → B β → B β' → β ≤ R → β' ≤ R → X (c + β - β')) :
    ∀ l, V B l → P l + Q l ≤ R → ∀ c, X c → N1 + (P l + Q l) ≤ c → c + (P l + Q l) ≤ N2 →
      X (c + P l - Q l) := by
  intro l
  induction l with
  | nil =>
    intro _ _ c hc _ _
    simpa [P, Q] using hc
  | cons p t ih =>
    intro hV hR c hc h1 h2
    obtain ⟨hb, hb', hVt⟩ := hV
    simp only [P, Q] at hR h1 h2 ⊢
    have hc1 := hinv c p.1 p.2 hc (by omega) (by omega) hb hb' (by omega) (by omega)
    have h3 := ih hVt (by omega) (c + p.1 - p.2) hc1 (by omega) (by omega)
    have e : c + (p.1 + P t) - (p.2 + Q t) = c + p.1 - p.2 + P t - Q t := by omega
    rw [e]; exact h3

/-! ### Bookkeeping helpers -/

theorem S_c {B : Nat → Prop} {i j x y : Nat} (h : S B i x) (hi : i = j) (hx : x = y) : S B j y := by
  subst hi; subst hx; exact h

theorem S_a {B : Nat → Prop} {i j k x y z : Nat} (hx : S B i x) (hy : S B j y)
    (hk : i + j = k) (hz : x + y = z) : S B k z :=
  S_c (S_add hx hy) hk hz

theorem S_split {B : Nat → Prop} : ∀ (a b x : Nat), S B (a+b) x → ∃ u v, S B a u ∧ S B b v ∧ x = u + v := by
  intro a
  induction a with
  | zero =>
    intro b x h
    exact ⟨0, x, rfl, S_c h (by omega) rfl, by omega⟩
  | succ a ih =>
    intro b x h
    have h' : S B (a+b+1) x := S_c h (by omega) rfl
    have h'' : ∃ c y, B c ∧ S B (a+b) y ∧ x = c + y := h'
    obtain ⟨c, y, hc, hy, e⟩ := h''
    obtain ⟨u, v, hu, hv, e2⟩ := ih b y hy
    exact ⟨c + u, v, S_succ hc hu, hv, by omega⟩

/-- Pull out a summand that is at least the average. -/
theorem extract_big {B : Nat → Prop} : ∀ (j n : Nat), S B (j+1) n →
    ∃ c x, B c ∧ S B j x ∧ n = c + x ∧ n ≤ (j+1) * c := by
  intro j
  induction j with
  | zero =>
    intro n h
    have h' : ∃ b x, B b ∧ S B 0 x ∧ n = b + x := h
    obtain ⟨b, x, hb, hx, e⟩ := h'
    have hx0 : x = 0 := hx
    exact ⟨b, x, hb, hx, e, by omega⟩
  | succ j ih =>
    intro n h
    have h' : ∃ b x, B b ∧ S B (j+1) x ∧ n = b + x := h
    obtain ⟨b, y, hb, hy, e⟩ := h'
    obtain ⟨c, x, hc, hx, ey, hyc⟩ := ih y hy
    by_cases hbc : c ≤ b
    · have hm : (j+1) * c ≤ (j+1) * b := Nat.mul_le_mul_left (j+1) hbc
      refine ⟨b, y, hb, hy, e, ?_⟩
      rw [Nat.succ_mul]; omega
    · refine ⟨c, b + x, hc, S_succ hb hx, by omega, ?_⟩
      rw [Nat.succ_mul]; omega

theorem div_lb {a b c d X : Nat} (h1 : X ≤ a * c) (h2 : b * d ≤ X) (hab : a ≤ b) (ha : 0 < a) : d ≤ c := by
  apply Classical.byContradiction
  intro hn
  have hlt : c + 1 ≤ d := by omega
  have t1 : a * (c + 1) ≤ a * d := Nat.mul_le_mul_left a hlt
  have t2 : a * d ≤ b * d := Nat.mul_le_mul_right d hab
  rw [Nat.mul_succ] at t1
  omega

theorem ruleA {B : Nat → Prop} {j σ b' : Nat} (hb' : B b') (hle : b' ≤ σ) (h : S B j (σ - b')) :
    S B (j+1) σ :=
  S_c (S_succ hb' h) rfl (by omega)

/-! ### Ladder, unboundedness, drift to infinity -/

/-- Lemma D with N2 = ∞: an invariant set containing a large point contains everything above it. -/
theorem drift_all {B : Nat → Prop} (X : Nat → Prop) (l : List (Nat × Nat)) (hV : V B l)
    (hl : P l = Q l + 1) (M : Nat) (hM : M = P l + Q l) (N1 : Nat)
    (hinv : ∀ c β β', X c → N1 ≤ c → B β → B β' → β ≤ M → β' ≤ M → X (c + β - β')) :
    ∀ c, X c → N1 + M ≤ c → ∀ k, X (c + k) := by
  intro c hc h1 k
  induction k with
  | zero => exact hc
  | succ k ih =>
    have w := walk B X N1 (c + k + M) M
      (fun c β β' hc h1 _ hβ hβ' a b => hinv c β β' hc h1 hβ hβ' a b) l hV (by omega) (c + k) ih
      (by omega) (by omega)
    have e : c + k + P l - Q l = c + (k + 1) := by omega
    rw [e] at w; exact w

/-! ### The Engine Lemma (core): the s-rule alone forces a long interval inside rB -/

def GG (B : Nat → Prop) (q t W : Nat) (x : Nat) : Prop :=
  S B (q+1) x ∧ ∃ w, S B (q+2+t) w ∧ x + w = W

/-- r = q+1, s = q+2, k = 2q+3+t.  `rule` is the s-rule with outcome forced to length r. -/
theorem engine_core {B : Nat → Prop} {N0 : Nat}
    (l : List (Nat × Nat)) (hV : V B l) (hl : P l = Q l + 1) (M : Nat) (hM : M = P l + Q l)
    (q t : Nat) (bs : Nat) (hbs : B bs) (hbsL : N0 + M + M ≤ bs)
    (E0 : ∀ x, bs ≤ x → S B (q+1) x → S B (q+2) x → False)
    (W : Nat) (hW : S B (2*q+3+t) W)
    (hbig : (2*q+3+t) * (bs + 2*M + (q+2+t)*(N0+M) + 1) + bs ≤ W)
    (rule : ∀ σ τ b', S B (q+2) σ → S B (q+1+t) τ → σ + τ = W → B b' → N0 + b' ≤ σ →
      S B (q+1) (σ - b')) : False := by
  have hKE1 : N0 + M ≤ (q+2+t)*(N0+M) := Nat.le_mul_of_pos_left _ (by omega)
  generalize hKE : (q+2+t)*(N0+M) = KE at hbig hKE1
  generalize hD : bs + 2*M + KE + 1 = D at hbig
  -- invariance of G under one exchange
  have inv : ∀ c β β', GG B q t W c → N0 + M ≤ c → c + KE ≤ W → B β → B β' → β ≤ M → β' ≤ M →
      GG B q t W (c + β - β') := by
    intro c β β' hc h1 h2 hβ hβ' hβM hβ'M
    have hc' : S B (q+1) c ∧ ∃ w, S B (q+2+t) w ∧ c + w = W := hc
    obtain ⟨hcS, w, hw, hcw⟩ := hc'
    obtain ⟨c1, y, hc1B, hy, ew, hwc⟩ := extract_big (q+1+t) w (S_c hw (by omega) rfl)
    obtain ⟨u, T, hu, hT, ey⟩ := S_split (q+1) t y hy
    have hKEw : (q+2+t)*(N0+M) ≤ w := by rw [hKE]; omega
    have hc1E : N0 + M ≤ c1 := div_lb hwc hKEw (by omega) (by omega)
    have hY : S B (q+2) (c1 + u) := S_c (S_succ hc1B hu) (by omega) rfl
    have hρ := rule (c1 + u) (c + T) β hY (S_a hcS hT (by omega) rfl) (by omega) hβ (by omega)
    have hσ2 : S B (q+2) (β + c) := S_c (S_succ hβ hcS) (by omega) rfl
    have hρ2 := rule (β + c) ((c1 + u - β) + T) β' hσ2 (S_a hρ hT (by omega) rfl) (by omega) hβ'
      (by omega)
    exact ⟨S_c hρ2 rfl (by omega), β' + ((c1 + u - β) + T),
      S_c (S_succ hβ' (S_add hρ hT)) (by omega) rfl, by omega⟩
  have step : ∀ c, GG B q t W c → N0 + M + M ≤ c → c + M + M + KE ≤ W → GG B q t W (c + 1) := by
    intro c hc h1 h2
    have w := walk B (GG B q t W) (N0 + M) (W - KE) M
      (fun c β β' hc h1 h2 hβ hβ' a b => inv c β β' hc h1 (by omega) hβ hβ' a b) l hV (by omega) c hc
      (by omega) (by omega)
    have e : c + P l - Q l = c + 1 := by omega
    rw [e] at w; exact w
  -- starting point
  obtain ⟨c, x, hcB, hx, eW, hWc⟩ := extract_big (2*q+2+t) W (S_c hW (by omega) rfl)
  have hcD : D ≤ c := div_lb hWc (by omega : (2*q+3+t) * D ≤ W) (by omega) (by omega)
  obtain ⟨u, T, hu, hT, ex⟩ := S_split (q+1) (q+1+t) x (S_c hx (by omega) rfl)
  have hρ := rule (c + u) T bs (S_c (S_succ hcB hu) (by omega) rfl) hT (by omega) hbs (by omega)
  have hW' : S B (2*q+1+t+1) (c + u - bs + T) := S_a hρ hT (by omega) rfl
  obtain ⟨c', x', hc'B, hx', eW', hW'c⟩ := extract_big (2*q+1+t) _ hW'
  obtain ⟨u', v', hu', hv', ex'⟩ := S_split q (q+1+t) x' (S_c hx' (by omega) rfl)
  have hc'D : D ≤ c' := div_lb hW'c (by omega : (2*q+3+t) * D ≤ c + u - bs + T) (by omega) (by omega)
  have hx0 : GG B q t W (bs + u') :=
    ⟨S_succ hbs hu', c' + v', S_c (S_succ hc'B hv') (by omega) rfl, by omega⟩
  have interval : ∀ k, k ≤ bs → GG B q t W (bs + u' + k) := by
    intro k
    induction k with
    | zero => intro _; exact hx0
    | succ k ih =>
      intro h
      exact step (bs + u' + k) (ih (by omega)) (by omega) (by omega)
  have hfin : S B (q+1) (bs + u' + bs) ∧ ∃ w, S B (q+2+t) w ∧ bs + u' + bs + w = W := interval bs (by omega)
  exact E0 (bs + u' + bs) (by omega) hfin.1 (S_c (S_succ hbs (S_succ hbs hu')) (by omega) (by omega))


/-! ## General machinery -/

/-! ### Boolean list helpers (structural recursion only, so the kernel can evaluate them) -/

def memL : List Nat → Nat → Bool
  | [], _ => false
  | a :: t, x => Nat.beq a x || memL t x

def allL : List Nat → (Nat → Bool) → Bool
  | [], _ => true
  | a :: t, p => p a && allL t p

def anyL : List Nat → (Nat → Bool) → Bool
  | [], _ => false
  | a :: t, p => p a || anyL t p

def allUpTo : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => p (n+1) && allUpTo n p

def anyLL : List (List Nat) → (List Nat → Bool) → Bool
  | [], _ => false
  | F :: t, p => p F || anyLL t p

theorem allL_elim {p : Nat → Bool} : ∀ {L : List Nat}, allL L p = true → ∀ x, memL L x = true → p x = true := by
  intro L
  induction L with
  | nil => intro _ x hx; simp [memL] at hx
  | cons a t ih =>
    intro h x hx
    simp only [allL, Bool.and_eq_true] at h
    simp only [memL, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · have e := Nat.eq_of_beq_eq_true hx
      subst e; exact h.1
    · exact ih h.2 x hx

theorem anyL_elim {p : Nat → Bool} : ∀ {L : List Nat}, anyL L p = true → ∃ x, memL L x = true ∧ p x = true := by
  intro L
  induction L with
  | nil => intro h; simp [anyL] at h
  | cons a t ih =>
    intro h
    simp only [anyL, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨a, ?_, h⟩
      simp only [memL, Bool.or_eq_true]
      exact Or.inl (Nat.beq_refl a)
    · obtain ⟨x, hx, hp⟩ := ih h
      refine ⟨x, ?_, hp⟩
      simp only [memL, Bool.or_eq_true]
      exact Or.inr hx

theorem allUpTo_elim {p : Nat → Bool} : ∀ {n : Nat}, allUpTo n p = true → ∀ k, 1 ≤ k → k ≤ n → p k = true := by
  intro n
  induction n with
  | zero => intro _ k h1 h2; omega
  | succ n ih =>
    intro h k h1 h2
    simp only [allUpTo, Bool.and_eq_true] at h
    by_cases e : k = n + 1
    · subst e; exact h.1
    · exact ih h.2 k h1 (by omega)

theorem bool_ft {b : Bool} (h1 : b = false) (h2 : b = true) : False := by
  rw [h1] at h2; cases h2

/-! ### Absent pairs -/

/-- (i, j) is absent: iB ∩ jB is finite. -/
def Ab (B : Nat → Prop) (i j : Nat) : Prop := ∃ M, ∀ x, M ≤ x → S B i x → S B j x → False

/-- (i, j) is present (i.e. not absent): iB ∩ jB is infinite. -/
theorem pres_wit {B : Nat → Prop} {i j : Nat} (h : ¬ Ab B i j) : ∀ M, ∃ x, M ≤ x ∧ S B i x ∧ S B j x := by
  intro M
  apply Classical.byContradiction
  intro hn
  apply h
  refine ⟨M, ?_⟩
  intro x hx hi hj
  exact hn ⟨x, hx, hi, hj⟩

theorem Ab_shift {B : Nat → Prop} {b0 : Nat} (hb0 : B b0) {i j M : Nat} : ∀ d,
    (∀ x, M ≤ x → S B (i+d) x → S B (j+d) x → False) → ∀ x, M ≤ x → S B i x → S B j x → False := by
  intro d
  induction d with
  | zero => intro h; exact h
  | succ d ih =>
    intro hM
    apply ih
    intro x hx hi hj
    exact hM (b0 + x) (by omega) (S_c (S_succ hb0 hi) (by omega) rfl) (S_c (S_succ hb0 hj) (by omega) rfl)

def AllAb (B : Nat → Prop) : List (Nat × Nat) → Prop
  | [] => True
  | p :: t => Ab B p.1 p.2 ∧ AllAb B t

/-- (i, j) = (a - d, b - d) for some listed pair (a, b) and some d ≥ 0 (Fact 1). -/
def isAb1 : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => false
  | p :: t, i, j => (Nat.ble i p.1 && Nat.beq (j + p.1) (p.2 + i)) || isAb1 t i j

def isAb (A : List (Nat × Nat)) (i j : Nat) : Bool := isAb1 A i j || isAb1 A j i

def Unif (B : Nat → Prop) (A : List (Nat × Nat)) (Ms : Nat) : Prop :=
  ∀ i j, isAb A i j = true → ∀ x, Ms ≤ x → S B i x → S B j x → False

theorem unif1 {B : Nat → Prop} {b0 : Nat} (hb0 : B b0) : ∀ (A : List (Nat × Nat)), AllAb B A →
    ∃ Ms, ∀ i j, isAb1 A i j = true → ∀ x, Ms ≤ x → S B i x → S B j x → False := by
  intro A
  induction A with
  | nil => intro _; exact ⟨0, fun i j h => by simp [isAb1] at h⟩
  | cons p t ih =>
    intro h
    obtain ⟨hp, ht⟩ := h
    obtain ⟨M1, h1⟩ := ih ht
    obtain ⟨Mp, hMp⟩ := hp
    refine ⟨M1 + Mp, ?_⟩
    intro i j hc x hx hi hj
    simp only [isAb1, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · simp only [Bool.and_eq_true] at hc
      have a1 := Nat.le_of_ble_eq_true hc.1
      have a2 := Nat.eq_of_beq_eq_true hc.2
      have e1 : i + (p.1 - i) = p.1 := by omega
      have e2 : j + (p.1 - i) = p.2 := by omega
      refine Ab_shift hb0 (i := i) (j := j) (M := Mp) (p.1 - i) ?_ x (by omega) hi hj
      rw [e1, e2]; exact hMp
    · exact h1 i j hc x (by omega) hi hj

theorem unif_of_all {B : Nat → Prop} {b0 : Nat} (hb0 : B b0) (A : List (Nat × Nat)) (h : AllAb B A) :
    ∃ Ms, Unif B A Ms := by
  obtain ⟨Ms, hMs⟩ := unif1 hb0 A h
  refine ⟨Ms, ?_⟩
  intro i j hc x hx hi hj
  simp only [isAb, Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · exact hMs i j hc x hx hi hj
  · exact hMs j i hc x hx hj hi

/-! ### Context, reach sets, level sets of known elements, "bad" type sets -/

def Ctx (B : Nat → Prop) : Prop := (∃ l, V B l ∧ P l = Q l + 1) ∧ (∀ K, ∃ b, B b ∧ K ≤ b)

/-- F is a reach set: every large x lies in jB for some j ∈ F. -/
def Reach (B : Nat → Prop) (F : List Nat) : Prop := ∃ N, ∀ x, N ≤ x → ∃ j, memL F j = true ∧ S B j x

def AllReach (B : Nat → Prop) : List (List Nat) → Prop
  | [] => True
  | F :: t => Reach B F ∧ AllReach B t

/-- z ∈ ℓB for every ℓ ∈ L. -/
def AllS (B : Nat → Prop) (L : List Nat) (z : Nat) : Prop := ∀ ℓ, memL L ℓ = true → S B ℓ z

/-- `Bad B T D`: no large x has its type (the set of k ∈ {1..T} with x ∈ kB) contained in D. -/
def Bad (B : Nat → Prop) (T : Nat) (D : List Nat) : Prop :=
  ∃ N, ∀ x, N ≤ x → (∀ k, 1 ≤ k → k ≤ T → S B k x → memL D k = true) → False

theorem AllS_one {B : Nat → Prop} {b : Nat} (hb : B b) : AllS B [1] b := by
  intro ℓ h
  simp only [memL, Bool.or_eq_true] at h
  rcases h with h | h
  · have e := Nat.eq_of_beq_eq_true h
    subst e; exact S_one.mpr hb
  · cases h

theorem AllS_pair {B : Nat → Prop} {a b w : Nat} (ha : S B a w) (hb : S B b w) : AllS B [a, b] w := by
  intro ℓ h
  simp only [memL, Bool.or_eq_true] at h
  rcases h with h | h | h
  · have e := Nat.eq_of_beq_eq_true h
    subst e; exact ha
  · have e := Nat.eq_of_beq_eq_true h
    subst e; exact hb
  · cases h

theorem AllS_add {B : Nat → Prop} {L1 L2 : List Nat} {z1 z2 : Nat} (L : List Nat)
    (h1 : AllS B L1 z1) (h2 : AllS B L2 z2)
    (hc : allL L (fun ℓ => anyL L1 (fun a => anyL L2 (fun b => Nat.beq (a + b) ℓ))) = true) :
    AllS B L (z1 + z2) := by
  intro ℓ hℓ
  have h := allL_elim hc ℓ hℓ
  obtain ⟨a, ha, h⟩ := anyL_elim h
  obtain ⟨b, hb, h⟩ := anyL_elim h
  have e := Nat.eq_of_beq_eq_true h
  exact S_c (S_add (h1 a ha) (h2 b hb)) e rfl

theorem bad_final {B : Nat → Prop} (T : Nat) (D : List Nat)
    (hchk : allUpTo T (fun k => Nat.beq k T || memL D k) = true) (hbad : Bad B T D) :
    ∃ N, ∀ n, N ≤ n → S B T n := by
  obtain ⟨N, hN⟩ := hbad
  refine ⟨N, ?_⟩
  intro n hn
  apply Classical.byContradiction
  intro h20
  apply hN n hn
  intro k h1 h2 hS
  have h := allUpTo_elim hchk k h1 h2
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · have e := Nat.eq_of_beq_eq_true h
    subst e; exact (h20 hS).elim
  · exact h

theorem bad_close {B : Nat → Prop} (T : Nat) (F : List Nat) (hF : Reach B F) (D : List Nat)
    (hchk : allL F (fun j => Nat.ble 1 j && Nat.ble j T && !memL D j) = true) : Bad B T D := by
  obtain ⟨N, hN⟩ := hF
  refine ⟨N, ?_⟩
  intro x hx htype
  obtain ⟨j, hj, hS⟩ := hN x hx
  have h := allL_elim hchk j hj
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact bool_ft h.2 (htype j (Nat.le_of_ble_eq_true h.1.1) (Nat.le_of_ble_eq_true h.1.2) hS)

/-- Subtraction rule (cut). -/
theorem stepSub {B : Nat → Prop} (T : Nat) (L : List Nat) (z : Nat) (hz : AllS B L z) (D' : List Nat) {D : List Nat}
    (hchk : allUpTo T (fun k => memL D' k || anyL L (fun ℓ => Nat.ble (k + ℓ) T && !memL D (k + ℓ))) = true)
    (hbad : Bad B T D') : Bad B T D := by
  obtain ⟨N, hN⟩ := hbad
  refine ⟨N + z, ?_⟩
  intro x hx htype
  apply hN (x - z) (by omega)
  intro k h1 h2 hS
  have h := allUpTo_elim hchk k h1 h2
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact h
  · obtain ⟨ℓ, hℓ, h⟩ := anyL_elim h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have hS2 : S B (k + ℓ) x := S_c (S_add hS (hz ℓ hℓ)) rfl (by omega)
    exact (bool_ft h.2 (htype (k + ℓ) (by omega) (Nat.le_of_ble_eq_true h.1) hS2)).elim

theorem S_rep {B : Nat → Prop} {b : Nat} (hb : B b) : ∀ i, S B i (i * b) := by
  intro i
  induction i with
  | zero => exact (Nat.zero_mul b)
  | succ i ih => exact S_c (S_succ hb ih) rfl (by rw [Nat.succ_mul]; omega)

/-! ### Lemma R (the s-rule) -/

theorem lemR_1 {B : Nat → Prop} (unb : ∀ K, ∃ b, B b ∧ K ≤ b)
    (F : List Nat) (NF : Nat) (hF : ∀ x, NF ≤ x → ∃ j, memL F j = true ∧ S B j x) (Ms : Nat) (k' : Nat) :
    ∃ C, ∀ W, C ≤ W → S B (k'+1) W →
      ∃ j, memL F j = true ∧ j ≠ 0 ∧ S B (k'+j+1) W ∧ ∃ σ, Ms ≤ σ ∧ S B 1 σ ∧ S B (j+1) σ := by
  obtain ⟨b0, hb0, _⟩ := unb 0
  refine ⟨(k'+1) * (NF + Ms + b0 + 1), ?_⟩
  intro W hW hS
  obtain ⟨c, x, hc, hx, eW, hWc⟩ := extract_big k' W hS
  have hcl : NF + Ms + b0 + 1 ≤ c := div_lb hWc hW (by omega) (by omega)
  obtain ⟨j, hj, hSj⟩ := hF (c - b0) (by omega)
  have hj0 : j ≠ 0 := by
    intro e
    subst e
    have : c - b0 = 0 := hSj
    omega
  have hc2 : S B (j+1) c := ruleA hb0 (by omega) hSj
  exact ⟨j, hj, hj0, S_c (S_add hc2 hx) (by omega) (by omega), c, by omega, S_one.mpr hc, hc2⟩

theorem lemR_ge2 {B : Nat → Prop} (l : List (Nat × Nat)) (hV : V B l) (hl : P l = Q l + 1)
    (unb : ∀ K, ∃ b, B b ∧ K ≤ b)
    (F : List Nat) (NF : Nat) (hF : ∀ x, NF ≤ x → ∃ j, memL F j = true ∧ S B j x) (Ms : Nat) (q t : Nat)
    (E0 : ∀ x, Ms ≤ x → S B (q+1) x → S B (q+2) x → False) :
    ∃ C, ∀ W, C ≤ W → S B (2*q+3+t) W →
      ∃ j, memL F j = true ∧ j ≠ q+1 ∧ S B (q+1+t+j+1) W ∧ ∃ σ, Ms ≤ σ ∧ S B (q+2) σ ∧ S B (j+1) σ := by
  obtain ⟨M, hM⟩ : ∃ M, M = P l + Q l := ⟨_, rfl⟩
  obtain ⟨bs, hbs, hbsL⟩ := unb ((NF + Ms + 1) + M + M)
  refine ⟨(2*q+3+t) * (bs + 2*M + (q+2+t)*((NF + Ms + 1)+M) + 1) + bs, ?_⟩
  intro W hWbig hW
  apply Classical.byContradiction
  intro hno
  apply engine_core (N0 := NF + Ms + 1) l hV hl M hM q t bs hbs hbsL
    (fun x hx a b => E0 x (by omega) a b) W hW hWbig
  intro σ τ b' hσ hτ hs hb' hle
  obtain ⟨j, hj, hSj⟩ := hF (σ - b') (by omega)
  by_cases e : j = q + 1
  · subst e; exact hSj
  · exfalso
    apply hno
    have hσ2 : S B (j+1) σ := ruleA hb' (by omega) hSj
    exact ⟨j, hj, e, S_c (S_add hσ2 hτ) (by omega) hs, σ, by omega, hσ, hσ2⟩

def chkR (T : Nat) (A : List (Nat × Nat)) (F : List Nat) (s k : Nat) (D D' : List Nat) : Bool :=
  Nat.ble 1 s && Nat.ble (2 * s) (k + 1) && Nat.ble 1 k && (Nat.beq s 1 || isAb A (s - 1) s) &&
  allL F (fun j => Nat.beq j (s - 1) || isAb A s (j + 1) ||
    (Nat.ble (k - s + 1 + j) T && !memL D (k - s + 1 + j))) &&
  allL D (fun x => Nat.beq x k || memL D' x)

/-- One application of the s-rule (Lemma R): level k is removed from the possible types. -/
theorem stepR {B : Nat → Prop} (T : Nat) (hC : Ctx B) {A : List (Nat × Nat)} {Ms : Nat} (hU : Unif B A Ms)
    (F : List Nat) (hF : Reach B F) (s k : Nat) (D' : List Nat) {D : List Nat}
    (hchk : chkR T A F s k D D' = true) (hbad : Bad B T D') : Bad B T D := by
  obtain ⟨⟨l, hV, hl⟩, unb⟩ := hC
  obtain ⟨NF, hNF⟩ := hF
  simp only [chkR, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hchk
  have s1 := Nat.le_of_ble_eq_true c1
  have s2 := Nat.le_of_ble_eq_true c2
  have s3 := Nat.le_of_ble_eq_true c3
  have key : ∃ C, ∀ W, C ≤ W → S B k W →
      ∃ j, memL F j = true ∧ j ≠ s - 1 ∧ S B (k - s + 1 + j) W ∧ ∃ σ, Ms ≤ σ ∧ S B s σ ∧ S B (j+1) σ := by
    by_cases hs : s = 1
    · subst hs
      obtain ⟨C, hCk⟩ := lemR_1 unb F NF hNF Ms (k - 1)
      refine ⟨C, ?_⟩
      intro W hW hS
      obtain ⟨j, hj, hj0, hSW, σ, h1, h2, h3⟩ := hCk W hW (S_c hS (by omega) rfl)
      exact ⟨j, hj, by omega, S_c hSW (by omega) rfl, σ, h1, h2, h3⟩
    · simp only [Bool.or_eq_true] at c4
      have hab : isAb A (s - 1) s = true := by
        rcases c4 with c4 | c4
        · exact (hs (Nat.eq_of_beq_eq_true c4)).elim
        · exact c4
      obtain ⟨q, hq⟩ : ∃ q, s = q + 2 := ⟨s - 2, by omega⟩
      obtain ⟨t, ht⟩ : ∃ t, k = 2*q+3+t := ⟨k - (2*q+3), by omega⟩
      subst hq; subst ht
      obtain ⟨C, hCk⟩ := lemR_ge2 l hV hl unb F NF hNF Ms q t
        (fun x hx a b => hU (q + 2 - 1) (q + 2) hab x hx (S_c a (by omega) rfl) b)
      refine ⟨C, ?_⟩
      intro W hW hS
      obtain ⟨j, hj, hj0, hSW, σ, h1, h2, h3⟩ := hCk W hW hS
      exact ⟨j, hj, by omega, S_c hSW (by omega) rfl, σ, h1, h2, h3⟩
  obtain ⟨C, hCk⟩ := key
  obtain ⟨N, hN⟩ := hbad
  refine ⟨N + C, ?_⟩
  intro x hx htype
  by_cases hk : S B k x
  · obtain ⟨j, hj, hjs, hSx, σ, h1, h2, h3⟩ := hCk x (by omega) hk
    have h := allL_elim c5 j hj
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with (h | h) | h
    · exact hjs (Nat.eq_of_beq_eq_true h)
    · exact hU s (j + 1) h σ h1 h2 h3
    · exact bool_ft h.2 (htype _ (by omega) (Nat.le_of_ble_eq_true h.1) hSx)
  · apply hN x (by omega)
    intro k' a1 a2 hS
    have h := allL_elim c6 k' (htype k' a1 a2 hS)
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · have e := Nat.eq_of_beq_eq_true h
      subst e; exact (hk hS).elim
    · exact h

/-! ### Lemma I (invariant reach sets) -/

def condJ (H : List Nat) (A : List (Nat × Nat)) (I : List Nat) (i : Nat) : Bool :=
  allL H (fun j => allL H (fun i' =>
    memL I j || memL I (i' + 1) || isAb A (i + 1) (j + 1) || isAb A i (i' + 1) || isAb A j (i' + 1)))

def condU (A : List (Nat × Nat)) (I : List Nat) (i : Nat) (F : List Nat) : Bool :=
  allL F (fun j => memL I j || isAb A (i + 1) (j + 1))

def condD (A : List (Nat × Nat)) (I : List Nat) (i : Nat) (F : List Nat) : Bool :=
  allL F (fun i' => memL I (i' + 1) || isAb A i (i' + 1))

def chkI (H : List Nat) (A : List (Nat × Nat)) (Fs : List (List Nat)) (I : List Nat) : Bool :=
  (match I with
   | [] => false
   | i0 :: _ => Nat.ble 1 i0) &&
  allL I (fun i => condJ H A I i || anyLL Fs (condU A I i) || anyLL Fs (condD A I i))

theorem allreach_unif {B : Nat → Prop} : ∀ (Fs : List (List Nat)), AllReach B Fs →
    ∃ N, ∀ p : List Nat → Bool, anyLL Fs p = true →
      ∃ F, (∀ x, N ≤ x → ∃ j, memL F j = true ∧ S B j x) ∧ p F = true := by
  intro Fs
  induction Fs with
  | nil => intro _; exact ⟨0, fun p h => by simp [anyLL] at h⟩
  | cons F t ih =>
    intro h
    obtain ⟨⟨NF, hNF⟩, ht⟩ := h
    obtain ⟨Nt, hNt⟩ := ih ht
    refine ⟨NF + Nt, ?_⟩
    intro p hp
    simp only [anyLL, Bool.or_eq_true] at hp
    rcases hp with hp | hp
    · exact ⟨F, fun x hx => hNF x (by omega), hp⟩
    · obtain ⟨F', h1, h2⟩ := hNt p hp
      exact ⟨F', fun x hx => h1 x (by omega), h2⟩

/-- Lemma I: derivation of a new reach set I. -/
theorem stepI {B : Nat → Prop} (hC : Ctx B) {A : List (Nat × Nat)} {Ms : Nat} (hU : Unif B A Ms)
    {H : List Nat} (hH : Reach B H) (Fs : List (List Nat)) (hFs : AllReach B Fs) (I : List Nat)
    (hchk : chkI H A Fs I = true) : Reach B I := by
  obtain ⟨⟨l, hV, hl⟩, unb⟩ := hC
  obtain ⟨M, hM⟩ : ∃ M, M = P l + Q l := ⟨_, rfl⟩
  obtain ⟨NH, hNH⟩ := hH
  obtain ⟨NFs, hNFs⟩ := allreach_unif Fs hFs
  simp only [chkI, Bool.and_eq_true] at hchk
  obtain ⟨c1, c2⟩ := hchk
  -- up-levels and down-levels
  have up : ∀ (F : List Nat) (N : Nat), (∀ x, N ≤ x → ∃ j, memL F j = true ∧ S B j x) →
      ∀ c β β' i, N + Ms + M ≤ c → B β → B β' → β ≤ M → β' ≤ M → S B i c →
      (¬ ∃ i2, memL I i2 = true ∧ S B i2 (c + β - β')) →
      ∃ j, memL F j = true ∧ memL I j = false ∧ isAb A (i + 1) (j + 1) = false ∧ S B j (c + β - β') := by
    intro F N hN c β β' i hc hβ hβ' hβM hβ'M hSi hnot
    obtain ⟨j, hj, hSj⟩ := hN (c + β - β') (by omega)
    refine ⟨j, hj, ?_, ?_, hSj⟩
    · cases hm : memL I j with
      | false => rfl
      | true => exact (hnot ⟨j, hm, hSj⟩).elim
    · cases hm : isAb A (i + 1) (j + 1) with
      | false => rfl
      | true =>
        exact (hU (i + 1) (j + 1) hm (c + β) (by omega) (S_c (S_succ hβ hSi) rfl (by omega))
          (ruleA hβ' (by omega) hSj)).elim
  have down : ∀ (F : List Nat) (N : Nat), (∀ x, N ≤ x → ∃ j, memL F j = true ∧ S B j x) →
      ∀ c β β' i, N + Ms + M ≤ c → B β → B β' → β ≤ M → β' ≤ M → S B i c →
      (¬ ∃ i2, memL I i2 = true ∧ S B i2 (c + β - β')) →
      ∃ i', memL F i' = true ∧ memL I (i' + 1) = false ∧ isAb A i (i' + 1) = false ∧
        S B (i' + 1) (c + β - β') := by
    intro F N hN c β β' i hc hβ hβ' hβM hβ'M hSi hnot
    obtain ⟨i', hi', hSi'⟩ := hN (c - β') (by omega)
    have hy : S B (i' + 1) (c + β - β') := S_c (S_succ hβ hSi') rfl (by omega)
    refine ⟨i', hi', ?_, ?_, hy⟩
    · cases hm : memL I (i' + 1) with
      | false => rfl
      | true => exact (hnot ⟨i' + 1, hm, hy⟩).elim
    · cases hm : isAb A i (i' + 1) with
      | false => rfl
      | true => exact (hU i (i' + 1) hm c (by omega) hSi (ruleA hβ' (by omega) hSi')).elim
  have hinv : ∀ c β β', (∃ i, memL I i = true ∧ S B i c) → NH + NFs + Ms + M ≤ c → B β → B β' →
      β ≤ M → β' ≤ M → (∃ i, memL I i = true ∧ S B i (c + β - β')) := by
    intro c β β' hc h1 hβ hβ' hβM hβ'M
    obtain ⟨i, hi, hSi⟩ := hc
    apply Classical.byContradiction
    intro hnot
    have h := allL_elim c2 i hi
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨j, hj, u1, u2, u3⟩ := up H NH hNH c β β' i (by omega) hβ hβ' hβM hβ'M hSi hnot
      obtain ⟨i', hi', d1, d2, d3⟩ := down H NH hNH c β β' i (by omega) hβ hβ' hβM hβ'M hSi hnot
      have h2 := allL_elim (allL_elim h j hj) i' hi'
      simp only [Bool.or_eq_true] at h2
      rcases h2 with (((h2 | h2) | h2) | h2) | h2
      · exact bool_ft u1 h2
      · exact bool_ft d1 h2
      · exact bool_ft u2 h2
      · exact bool_ft d2 h2
      · exact hU j (i' + 1) h2 (c + β - β') (by omega) u3 d3
    · obtain ⟨F, hF, hp⟩ := hNFs _ h
      obtain ⟨j, hj, u1, u2, u3⟩ := up F NFs hF c β β' i (by omega) hβ hβ' hβM hβ'M hSi hnot
      have h2 := allL_elim hp j hj
      simp only [Bool.or_eq_true] at h2
      rcases h2 with h2 | h2
      · exact bool_ft u1 h2
      · exact bool_ft u2 h2
    · obtain ⟨F, hF, hp⟩ := hNFs _ h
      obtain ⟨i', hi', d1, d2, d3⟩ := down F NFs hF c β β' i (by omega) hβ hβ' hβM hβ'M hSi hnot
      have h2 := allL_elim hp i' hi'
      simp only [Bool.or_eq_true] at h2
      rcases h2 with h2 | h2
      · exact bool_ft d1 h2
      · exact bool_ft d2 h2
  -- a starting point
  cases I with
  | nil => cases c1
  | cons i0 t =>
    have hi0 : 1 ≤ i0 := Nat.le_of_ble_eq_true c1
    obtain ⟨b, hb, hbL⟩ := unb (NH + NFs + Ms + M + M)
    have hmem : memL (i0 :: t) i0 = true := by
      simp only [memL, Bool.or_eq_true]
      exact Or.inl (Nat.beq_refl i0)
    have hge : b ≤ i0 * b := Nat.le_mul_of_pos_left _ (by omega)
    have all := drift_all (fun c => ∃ i, memL (i0 :: t) i = true ∧ S B i c) l hV hl M hM
      (NH + NFs + Ms + M) hinv (i0 * b) ⟨i0, hmem, S_rep hb i0⟩ (by omega)
    refine ⟨i0 * b, ?_⟩
    intro x hx
    have h := all (x - i0 * b)
    have e : i0 * b + (x - i0 * b) = x := by omega
    rw [e] at h; exact h

/-- Case split on a level k: a type containing k contains no level c with (k, c) absent. -/
theorem stepCase {B : Nat → Prop} (T : Nat) {A : List (Nat × Nat)} {Ms : Nat} (hU : Unif B A Ms)
    (k : Nat) (D1 D2 : List Nat) {D : List Nat}
    (hchk : (allL D (fun x => memL D1 x || isAb A k x) && allL D (fun x => Nat.beq x k || memL D2 x)) = true)
    (h1 : Bad B T D1) (h2 : Bad B T D2) : Bad B T D := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨c1, c2⟩ := hchk
  refine ⟨N1 + N2 + Ms, ?_⟩
  intro x hx htype
  by_cases hk : S B k x
  · apply hN1 x (by omega)
    intro k' a1 a2 hS
    have h := allL_elim c1 k' (htype k' a1 a2 hS)
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact h
    · exact (hU k k' h x (by omega) hk hS).elim
  · apply hN2 x (by omega)
    intro k' a1 a2 hS
    have h := allL_elim c2 k' (htype k' a1 a2 hS)
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · have e := Nat.eq_of_beq_eq_true h
      subst e; exact (hk hS).elim
    · exact h

def H8 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]

/-! ## The case analysis

`Ab B i j` means that iB ∩ jB is finite ("(i, j) absent"); otherwise (i, j) is present.  The first echo is the
least e with (e, e+1) present.  `leaf_0` is the case e ≤ 2; the other leaves are the cases of the analysis for
e = 3, ..., 9 and e ≥ 10.  The final theorem assembles them by case distinction on `Ab B i j`. -/

/-- Case: first echo ≤ 2. -/
theorem leaf_0 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_2_3 : ¬ Ab B 2 3) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [] trivial
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_3 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [4, 5, 6] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [6, 7, 8, 9] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [8, 9, 10, 11, 12] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [10, 11, 12, 13, 14, 15] hz0_2 (AllS_pair hw0a hw0b) (by decide)
  have hz0_4 := AllS_add [12, 13, 14, 15, 16, 17, 18] hz0_3 (AllS_pair hw0a hw0b) (by decide)
  have hz0_5 := AllS_add [14, 15, 16, 17, 18, 19, 20, 21] hz0_4 (AllS_pair hw0a hw0b) (by decide)
  have hz0_6 := AllS_add [15, 16, 17, 18, 19, 20, 21, 22] hz0_5 (AllS_one hb0) (by decide)
  have hz0_7 := AllS_add [16, 17, 18, 19, 20, 21, 22, 23] hz0_6 (AllS_one hb0) (by decide)
  have hz0_8 := AllS_add [17, 18, 19, 20, 21, 22, 23, 24] hz0_7 (AllS_one hb0) (by decide)
  have hz0_9 := AllS_add [18, 19, 20, 21, 22, 23, 24, 25] hz0_8 (AllS_one hb0) (by decide)
  have hz0_10 := AllS_add [19, 20, 21, 22, 23, 24, 25, 26] hz0_9 (AllS_one hb0) (by decide)
  have hz0_11 := AllS_add [20, 21, 22, 23, 24, 25, 26, 27] hz0_10 (AllS_one hb0) (by decide)
  have hz0_12 := AllS_add [21, 22, 23, 24, 25, 26, 27, 28] hz0_11 (AllS_one hb0) (by decide)
  have hz0_13 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29] hz0_12 (AllS_one hb0) (by decide)
  have hz0_14 := AllS_add [23, 24, 25, 26, 27, 28, 29, 30] hz0_13 (AllS_one hb0) (by decide)
  have hz0_15 := AllS_add [24, 25, 26, 27, 28, 29, 30, 31] hz0_14 (AllS_one hb0) (by decide)
  refine stepSub 32 [24, 25, 26, 27, 28, 29, 30, 31] _ hz0_15 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 3. -/
theorem leaf_1 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_2_3 : Ab B 2 3) (h_3_4 : ¬ Ab B 3 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(2, 3)] ⟨h_2_3, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_4 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 7, 8] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [9, 10, 11, 12] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [12, 13, 14, 15, 16] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [15, 16, 17, 18, 19, 20] hz0_2 (AllS_pair hw0a hw0b) (by decide)
  have hz0_4 := AllS_add [18, 19, 20, 21, 22, 23, 24] hz0_3 (AllS_pair hw0a hw0b) (by decide)
  have hz0_5 := AllS_add [21, 22, 23, 24, 25, 26, 27, 28] hz0_4 (AllS_pair hw0a hw0b) (by decide)
  refine stepSub 32 [21, 22, 23, 24, 25, 26, 27, 28] _ hz0_5 [1, 2, 3, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 2 [1, 3, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 3 [1, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 4. -/
theorem leaf_2 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_3_4 : Ab B 3 4) (h_4_5 : ¬ Ab B 4 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(3, 4)] ⟨h_3_4, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_5 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 9, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [12, 13, 14, 15] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [16, 17, 18, 19, 20] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [20, 21, 22, 23, 24, 25] hz0_2 (AllS_pair hw0a hw0b) (by decide)
  have hz0_4 := AllS_add [21, 22, 23, 24, 25, 26] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [21, 22, 23, 24, 25, 26] _ hz0_4 [1, 2, 3, 4, 5, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 4 [1, 2, 3, 5, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 5 [1, 2, 3, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 2 [1, 3, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 3 [1, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 5, (1,3) present. -/
theorem leaf_3 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_4_5 : Ab B 4 5) (h_5_6 : ¬ Ab B 5 6) (h_1_3 : ¬ Ab B 1 3) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(4, 5)] ⟨h_4_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_3 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [10, 11, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [15, 16, 17, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [20, 21, 22, 23, 24] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [21, 22, 23, 24, 25, 26, 27] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29, 30] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 5, (1,3) absent, (2,4) present. -/
theorem leaf_4 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_4_5 : Ab B 4 5) (h_5_6 : ¬ Ab B 5 6) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(4, 5), (1, 3)] ⟨h_4_5, h_1_3, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_4 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [10, 11, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [15, 16, 17, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [17, 18, 19, 20, 21, 22] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [19, 20, 21, 22, 23, 24, 25, 26] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [21, 22, 23, 24, 25, 26, 27, 28, 29, 30] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 5, (1,3) absent, (2,4) absent. -/
theorem leaf_5 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_4_5 : Ab B 4 5) (h_5_6 : ¬ Ab B 5 6) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(4, 5), (1, 3), (2, 4)] ⟨h_4_5, h_1_3, h_2_4, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_6 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [10, 11, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [15, 16, 17, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [20, 21, 22, 23, 24] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  refine stepSub 32 [20, 21, 22, 23, 24] _ hz0_2 [1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 5 [1, 2, 3, 4, 6, 7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 6 [1, 2, 3, 4, 7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 7 [1, 2, 3, 4, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 2 [1, 3, 4, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 3 [1, 4, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 4 [1, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 6, (1,3) present. -/
theorem leaf_6 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_5_6 : Ab B 5 6) (h_6_7 : ¬ Ab B 6 7) (h_1_3 : ¬ Ab B 1 3) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(5, 6)] ⟨h_5_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_6_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_3 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [12, 13, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [18, 19, 20, 21] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [19, 20, 21, 22, 23, 24] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [20, 21, 22, 23, 24, 25, 26, 27] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [21, 22, 23, 24, 25, 26, 27, 28, 29, 30] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 6, (1,3) absent, (2,4) present. -/
theorem leaf_7 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_5_6 : Ab B 5 6) (h_6_7 : ¬ Ab B 6 7) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(5, 6), (1, 3)] ⟨h_5_6, h_1_3, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_6_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_4 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [12, 13, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [18, 19, 20, 21] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [20, 21, 22, 23, 24, 25] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [23, 24, 25, 26, 27, 28, 29, 30] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 6, (1,3) absent, (2,4) absent, (1,4) present. -/
theorem leaf_8 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_5_6 : Ab B 5 6) (h_6_7 : ¬ Ab B 6 7) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(5, 6), (1, 3), (2, 4)] ⟨h_5_6, h_1_3, h_2_4, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_6_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_4 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [12, 13, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [18, 19, 20, 21] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [19, 20, 21, 22, 23, 24, 25] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [20, 21, 22, 23, 24, 25, 26, 27, 28, 29] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [21, 22, 23, 24, 25, 26, 27, 28, 29, 30] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 6, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present. -/
theorem leaf_9 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_5_6 : Ab B 5 6) (h_6_7 : ¬ Ab B 6 7) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(5, 6), (1, 3), (2, 4), (1, 4)] ⟨h_5_6, h_1_3, h_2_4, h_1_4, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_6_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_5 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [12, 13, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [18, 19, 20, 21] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [21, 22, 23, 24, 25, 26] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [24, 25, 26, 27, 28, 29, 30, 31] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [24, 25, 26, 27, 28, 29, 30, 31] _ hz0_3 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 6, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent. -/
theorem leaf_10 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_5_6 : Ab B 5 6) (h_6_7 : ¬ Ab B 6 7) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(5, 6), (1, 3), (2, 4), (1, 4), (3, 5)] ⟨h_5_6, h_1_3, h_2_4, h_1_4, h_3_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_6_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [12, 13, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [18, 19, 20, 21] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  refine stepSub 32 [18, 19, 20, 21] _ hz0_1 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 8 [1, 2, 3, 4, 5, 6, 7, 9, 10, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 9 [1, 2, 3, 4, 5, 6, 7, 10, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepSub 32 [6, 7] _ (AllS_pair hw0a hw0b) [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 7, (1,3) present. -/
theorem leaf_11 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_6_7 : Ab B 6 7) (h_7_8 : ¬ Ab B 7 8) (h_1_3 : ¬ Ab B 1 3) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(6, 7)] ⟨h_6_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_7_8 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_3 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [14, 15, 16] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [21, 22, 23, 24] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [22, 23, 24, 25, 26, 27] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [23, 24, 25, 26, 27, 28, 29, 30] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [24, 25, 26, 27, 28, 29, 30, 31] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [24, 25, 26, 27, 28, 29, 30, 31] _ hz0_4 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 7, (1,3) absent, (2,4) present. -/
theorem leaf_12 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_6_7 : Ab B 6 7) (h_7_8 : ¬ Ab B 7 8) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(6, 7), (1, 3)] ⟨h_6_7, h_1_3, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_7_8 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_4 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [14, 15, 16] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [16, 17, 18, 19, 20] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [18, 19, 20, 21, 22, 23, 24] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [20, 21, 22, 23, 24, 25, 26, 27, 28] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_4 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_5 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 7, (1,3) absent, (2,4) absent, (1,4) present. -/
theorem leaf_13 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_6_7 : Ab B 6 7) (h_7_8 : ¬ Ab B 7 8) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(6, 7), (1, 3), (2, 4)] ⟨h_6_7, h_1_3, h_2_4, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_7_8 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_4 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [14, 15, 16] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [21, 22, 23, 24] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [22, 23, 24, 25, 26, 27, 28] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [23, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_4 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 7, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present. -/
theorem leaf_14 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_6_7 : Ab B 6 7) (h_7_8 : ¬ Ab B 7 8) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(6, 7), (1, 3), (2, 4), (1, 4)] ⟨h_6_7, h_1_3, h_2_4, h_1_4, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_7_8 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_5 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [14, 15, 16] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [17, 18, 19, 20, 21] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [20, 21, 22, 23, 24, 25, 26] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_3 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 7, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present. -/
theorem leaf_15 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_6_7 : Ab B 6 7) (h_7_8 : ¬ Ab B 7 8) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(6, 7), (1, 3), (2, 4), (1, 4), (3, 5)] ⟨h_6_7, h_1_3, h_2_4, h_1_4, h_3_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_7_8 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_5 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [14, 15, 16] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [16, 17, 18, 19, 20, 21] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [18, 19, 20, 21, 22, 23, 24, 25, 26] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_3 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 7, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent. -/
theorem leaf_16 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_6_7 : Ab B 6 7) (h_7_8 : ¬ Ab B 7 8) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(6, 7), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5)] ⟨h_6_7, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_7_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [14, 15, 16] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  refine stepSub 32 [14, 15, 16] _ hz0_0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 14 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepSub 32 [7, 8] _ (AllS_pair hw0a hw0b) [1, 2, 3, 4, 5, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 2 [1, 3, 4, 5, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 3 [1, 4, 5, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 4 [1, 5, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 5 [1, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 8, (1,3) present. -/
theorem leaf_17 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_7_8 : Ab B 7 8) (h_8_9 : ¬ Ab B 8 9) (h_1_3 : ¬ Ab B 1 3) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(7, 8)] ⟨h_7_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_8_9 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_3 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [16, 17, 18] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [17, 18, 19, 20, 21] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [18, 19, 20, 21, 22, 23, 24] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [19, 20, 21, 22, 23, 24, 25, 26, 27] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 8, (1,3) absent, (2,4) present. -/
theorem leaf_18 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_7_8 : Ab B 7 8) (h_8_9 : ¬ Ab B 8 9) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(7, 8), (1, 3)] ⟨h_7_8, h_1_3, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_8_9 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_4 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [16, 17, 18] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [18, 19, 20, 21, 22] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [20, 21, 22, 23, 24, 25, 26] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29, 30] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_4 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 8, (1,3) absent, (2,4) absent, (1,4) present. -/
theorem leaf_19 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_7_8 : Ab B 7 8) (h_8_9 : ¬ Ab B 8 9) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(7, 8), (1, 3), (2, 4)] ⟨h_7_8, h_1_3, h_2_4, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_8_9 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_4 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [16, 17, 18] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [17, 18, 19, 20, 21, 22] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [18, 19, 20, 21, 22, 23, 24, 25, 26] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_4 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 8, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present. -/
theorem leaf_20 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_7_8 : Ab B 7 8) (h_8_9 : ¬ Ab B 8 9) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(7, 8), (1, 3), (2, 4), (1, 4)] ⟨h_7_8, h_1_3, h_2_4, h_1_4, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_8_9 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_5 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [11, 12, 13, 14] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [14, 15, 16, 17, 18, 19] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [17, 18, 19, 20, 21, 22, 23, 24] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [20, 21, 22, 23, 24, 25, 26, 27, 28, 29] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [21, 22, 23, 24, 25, 26, 27, 28, 29, 30] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 8, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present. -/
theorem leaf_21 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_7_8 : Ab B 7 8) (h_8_9 : ¬ Ab B 8 9) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(7, 8), (1, 3), (2, 4), (1, 4), (3, 5)] ⟨h_7_8, h_1_3, h_2_4, h_1_4, h_3_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_8_9 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_5 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [16, 17, 18] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [18, 19, 20, 21, 22, 23] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [20, 21, 22, 23, 24, 25, 26, 27, 28] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [21, 22, 23, 24, 25, 26, 27, 28, 29] hz0_2 (AllS_one hb0) (by decide)
  have hz0_4 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29, 30] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 8, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) present. -/
theorem leaf_22 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_7_8 : Ab B 7 8) (h_8_9 : ¬ Ab B 8 9) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(7, 8), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5)] ⟨h_7_8, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_8_9 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_6 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [16, 17, 18] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [17, 18, 19, 21, 22, 23] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [21, 22, 23, 24, 25, 26, 27, 28, 29] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  have hz0_3 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29, 30] hz0_2 (AllS_one hb0) (by decide)
  have hz0_4 := AllS_add [23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_4 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 8, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) present. -/
theorem leaf_23 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_7_8 : Ab B 7 8) (h_8_9 : ¬ Ab B 8 9) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(7, 8), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6)] ⟨h_7_8, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_8_9 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_6 Ms
  have hz_0 := AllS_add [4, 7, 8, 11] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo = 8, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent. -/
theorem leaf_24 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_7_8 : Ab B 7 8) (h_8_9 : ¬ Ab B 8 9) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(7, 8), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6)] ⟨h_7_8, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_8_9 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [16, 17, 18] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  refine stepSub 32 [16, 17, 18] _ hz0_0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 10 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 11 [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 6 [1, 2, 3, 4, 5, 7, 8, 9, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 7 [1, 2, 3, 4, 5, 8, 9, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepSub 32 [8, 9] _ (AllS_pair hw0a hw0b) [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 8, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present. -/
theorem leaf_25 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_7_8 : Ab B 7 8) (h_8_9 : ¬ Ab B 8 9) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(7, 8), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5)] ⟨h_7_8, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_8_9 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_6 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [12, 13, 14, 15] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [16, 17, 18, 19, 20, 21] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [20, 21, 22, 23, 24, 25, 26, 27] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_3 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 8, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) present. -/
theorem leaf_26 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_7_8 : Ab B 7 8) (h_8_9 : ¬ Ab B 8 9) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(7, 8), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6)] ⟨h_7_8, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_8_9 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_6 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [16, 17, 18] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [19, 20, 21, 22, 23, 24] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29, 30] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_2 (AllS_one hb0) (by decide)
  refine stepSub 32 [23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_3 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 8, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent. -/
theorem leaf_27 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_7_8 : Ab B 7 8) (h_8_9 : ¬ Ab B 8 9) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(7, 8), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6)] ⟨h_7_8, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_8_9 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [16, 17, 18] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  refine stepSub 32 [16, 17, 18] _ hz0_0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 10 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 11 [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 6 [1, 2, 3, 4, 5, 7, 8, 9, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 7 [1, 2, 3, 4, 5, 8, 9, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepSub 32 [8, 9] _ (AllS_pair hw0a hw0b) [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 9, (1,3) present. -/
theorem leaf_28 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9)] ⟨h_8_9, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_3 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [18, 19, 20] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [19, 20, 21, 22, 23] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [20, 21, 22, 23, 24, 25, 26] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [21, 22, 23, 24, 25, 26, 27, 28, 29] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29, 30] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 9, (1,3) absent, (2,4) present. -/
theorem leaf_29 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3)] ⟨h_8_9, h_1_3, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_4 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [11, 12, 13, 14] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [13, 14, 15, 16, 17, 18] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [15, 16, 17, 18, 19, 20, 21, 22] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [17, 18, 19, 20, 21, 22, 23, 24, 25, 26] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) present. -/
theorem leaf_30 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4)] ⟨h_8_9, h_1_3, h_2_4, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_4 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [18, 19, 20] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [19, 20, 21, 22, 23, 24] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [20, 21, 22, 23, 24, 25, 26, 27, 28] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [21, 22, 23, 24, 25, 26, 27, 28, 29] hz0_2 (AllS_one hb0) (by decide)
  have hz0_4 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29, 30] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present. -/
theorem leaf_31 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_5 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [12, 13, 14, 15] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [15, 16, 17, 18, 19, 20] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [18, 19, 20, 21, 22, 23, 24, 25] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [21, 22, 23, 24, 25, 26, 27, 28, 29, 30] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_4 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present. -/
theorem leaf_32 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4), (3, 5)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, h_3_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_5 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [18, 19, 20] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [20, 21, 22, 23, 24, 25] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29, 30] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_2 (AllS_one hb0) (by decide)
  refine stepSub 32 [23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_3 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) present. -/
theorem leaf_33 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_6 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [13, 14, 15, 16] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz0_1 := AllS_add [17, 18, 19, 20, 21, 22] hz0_0 (AllS_pair hw2a hw2b) (by decide)
  have hz0_2 := AllS_add [21, 22, 23, 24, 25, 26, 27, 28] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  have hz0_3 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29] hz0_2 (AllS_one hb0) (by decide)
  have hz0_4 := AllS_add [23, 24, 25, 26, 27, 28, 29, 30] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) present. -/
theorem leaf_34 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_6 Ms
  have hz_0 := AllS_add [4, 7, 8, 11] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) present. -/
theorem leaf_35 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_6 Ms
  have hz_0 := AllS_add [2, 6, 7, 11] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 6 7 (by decide) _ (by omega) (hz 6 (by decide)) (hz 7 (by decide))).elim

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) present. -/
theorem leaf_36 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [14, 15, 16, 17] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz0_1 := AllS_add [19, 20, 21, 22, 23, 24] hz0_0 (AllS_pair hw2a hw2b) (by decide)
  have hz0_2 := AllS_add [24, 25, 26, 27, 28, 29, 30, 31] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  refine stepSub 32 [24, 25, 26, 27, 28, 29, 30, 31] _ hz0_2 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) absent, (4,7) present. -/
theorem leaf_37 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (5, 7)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_5_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_7 Ms
  have hz_0 := AllS_add [5, 8, 9, 12] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) present. -/
theorem leaf_38 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [3, 7, 8, 12] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent. -/
theorem leaf_39 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [10, 11, 14, 15] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [11, 12, 15, 16, 19, 20] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [12, 13, 16, 17, 20, 21, 24, 25] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [13, 14, 17, 18, 21, 22, 25, 26, 29, 30] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [13, 14, 17, 18, 21, 22, 25, 26, 29, 30] _ hz0_3 [1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepCase 32 hU 4 [4, 8, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [1, 5, 8, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_ ?_
  · -- level 4 in the type
    refine stepCase 32 hU 8 [4, 8, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [4, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_ ?_
    · -- level 8 in the type
      refine stepR 32 hC hU H8 hH 7 13 [4, 8, 12, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      refine stepR 32 hC hU H8 hH 7 17 [4, 8, 12, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      refine stepSub 32 [9, 10] _ (AllS_pair hw0a hw0b) [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      exact bad_close 32 H8 hH _ (by decide)
    · -- level 8 not in the type
      refine stepR 32 hC hU H8 hH 2 4 [9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      refine stepR 32 hC hU H8 hH 6 12 [9, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      refine stepR 32 hC hU H8 hH 6 16 [9, 13, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      exact bad_close 32 H8 hH _ (by decide)
  · -- level 4 not in the type
    refine stepCase 32 hU 8 [1, 5, 8, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [1, 5, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_ ?_
    · -- level 8 in the type
      refine stepR 32 hC hU H8 hH 3 5 [1, 8, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      refine stepR 32 hC hU H8 hH 7 13 [1, 8, 12, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      refine stepR 32 hC hU H8 hH 7 17 [1, 8, 12, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      refine stepSub 32 [9, 10] _ (AllS_pair hw0a hw0b) [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      exact bad_close 32 H8 hH _ (by decide)
    · -- level 8 not in the type
      refine stepR 32 hC hU H8 hH 6 12 [1, 5, 9, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      refine stepR 32 hC hU H8 hH 6 16 [1, 5, 9, 13, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      refine stepSub 32 [9, 10] _ (AllS_pair hw0a hw0b) [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present. -/
theorem leaf_40 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_6 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [13, 14, 15, 16] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [17, 18, 19, 20, 21, 22] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [21, 22, 23, 24, 25, 26, 27, 28] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [22, 23, 24, 25, 26, 27, 28, 29] hz0_2 (AllS_one hb0) (by decide)
  have hz0_4 := AllS_add [23, 24, 25, 26, 27, 28, 29, 30] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) present. -/
theorem leaf_41 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_6 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [18, 19, 20] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [21, 22, 23, 24, 25, 26] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_2 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) present. -/
theorem leaf_42 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_6 Ms
  have hz_0 := AllS_add [3, 7, 8, 12] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) present. -/
theorem leaf_43 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [14, 15, 16, 17] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz0_1 := AllS_add [19, 20, 21, 22, 23, 24] hz0_0 (AllS_pair hw2a hw2b) (by decide)
  have hz0_2 := AllS_add [24, 25, 26, 27, 28, 29, 30, 31] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  refine stepSub 32 [24, 25, 26, 27, 28, 29, 30, 31] _ hz0_2 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) present. -/
theorem leaf_44 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [18, 19, 20] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [20, 21, 22, 24, 25, 26] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  refine stepSub 32 [24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_2 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) present. -/
theorem leaf_45 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent. -/
theorem leaf_46 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [11, 12, 15, 16] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [13, 14, 17, 18, 21, 22] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [13, 14, 17, 18, 21, 22] _ hz0_1 [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepCase 32 hU 4 [4, 8, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [1, 2, 3, 5, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_ ?_
  · -- level 4 in the type
    refine stepCase 32 hU 8 [4, 8, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [4, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_ ?_
    · -- level 8 in the type
      refine stepR 32 hC hU H8 hH 7 13 [4, 8, 12, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      refine stepR 32 hC hU H8 hH 7 17 [4, 8, 12, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      refine stepSub 32 [9, 10] _ (AllS_pair hw0a hw0b) [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      exact bad_close 32 H8 hH _ (by decide)
    · -- level 8 not in the type
      refine stepR 32 hC hU H8 hH 2 4 [9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      refine stepR 32 hC hU H8 hH 6 12 [9, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      refine stepR 32 hC hU H8 hH 6 16 [9, 13, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
      exact bad_close 32 H8 hH _ (by decide)
  · -- level 4 not in the type
    refine stepCase 32 hU 5 [5, 8, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [1, 2, 3, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_ ?_
    · -- level 5 in the type
      refine stepCase 32 hU 8 [5, 8, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [5, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_ ?_
      · -- level 8 in the type
        refine stepR 32 hC hU H8 hH 3 5 [8, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
        refine stepR 32 hC hU H8 hH 7 13 [8, 12, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
        refine stepR 32 hC hU H8 hH 7 17 [8, 12, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
        refine stepSub 32 [9, 10] _ (AllS_pair hw0a hw0b) [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
        exact bad_close 32 H8 hH _ (by decide)
      · -- level 8 not in the type
        refine stepR 32 hC hU H8 hH 6 12 [5, 9, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
        refine stepR 32 hC hU H8 hH 6 16 [5, 9, 13, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
        refine stepSub 32 [9, 10] _ (AllS_pair hw0a hw0b) [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
        exact bad_close 32 H8 hH _ (by decide)
    · -- level 5 not in the type
      refine stepCase 32 hU 1 [1, 7, 8, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [2, 3, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_ ?_
      · -- level 1 in the type
        refine stepCase 32 hU 8 [1, 8, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [1, 7, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_ ?_
        · -- level 8 in the type
          refine stepR 32 hC hU H8 hH 7 13 [1, 8, 12, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
          refine stepR 32 hC hU H8 hH 7 17 [1, 8, 12, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
          refine stepSub 32 [9, 10] _ (AllS_pair hw0a hw0b) [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
          exact bad_close 32 H8 hH _ (by decide)
        · -- level 8 not in the type
          refine stepR 32 hC hU H8 hH 6 12 [1, 7, 9, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
          refine stepR 32 hC hU H8 hH 4 7 [1, 9, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
          refine stepR 32 hC hU H8 hH 6 16 [1, 9, 13, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
          refine stepSub 32 [9, 10] _ (AllS_pair hw0a hw0b) [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
          exact bad_close 32 H8 hH _ (by decide)
      · -- level 1 not in the type
        refine stepCase 32 hU 7 [3, 7, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [2, 3, 6, 8, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_ ?_
        · -- level 7 in the type
          refine stepR 32 hC hU H8 hH 6 12 [3, 7, 9, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
          refine stepR 32 hC hU H8 hH 4 7 [3, 9, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
          refine stepR 32 hC hU H8 hH 6 16 [3, 9, 13, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
          refine stepSub 32 [9, 10] _ (AllS_pair hw0a hw0b) [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
          exact bad_close 32 H8 hH _ (by decide)
        · -- level 7 not in the type
          refine stepCase 32 hU 3 [3, 8, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [2, 6, 8, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_ ?_
          · -- level 3 in the type
            refine stepCase 32 hU 8 [3, 8, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [3, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_ ?_
            · -- level 8 in the type
              refine stepR 32 hC hU H8 hH 1 3 [8, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
              refine stepR 32 hC hU H8 hH 7 13 [8, 12, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
              refine stepR 32 hC hU H8 hH 7 17 [8, 12, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
              refine stepSub 32 [9, 10] _ (AllS_pair hw0a hw0b) [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
              exact bad_close 32 H8 hH _ (by decide)
            · -- level 8 not in the type
              refine stepR 32 hC hU H8 hH 6 12 [3, 9, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
              refine stepR 32 hC hU H8 hH 6 16 [3, 9, 13, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
              refine stepSub 32 [9, 10] _ (AllS_pair hw0a hw0b) [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
              exact bad_close 32 H8 hH _ (by decide)
          · -- level 3 not in the type
            refine stepCase 32 hU 8 [2, 6, 8, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [2, 6, 9, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_ ?_
            · -- level 8 in the type
              refine stepR 32 hC hU H8 hH 7 13 [2, 6, 8, 12, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
              refine stepR 32 hC hU H8 hH 7 17 [2, 6, 8, 12, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
              refine stepSub 32 [9, 10] _ (AllS_pair hw0a hw0b) [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
              exact bad_close 32 H8 hH _ (by decide)
            · -- level 8 not in the type
              refine stepR 32 hC hU H8 hH 6 12 [2, 6, 9, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
              refine stepR 32 hC hU H8 hH 3 6 [2, 9, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
              refine stepR 32 hC hU H8 hH 6 16 [2, 9, 13, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
              refine stepSub 32 [9, 10] _ (AllS_pair hw0a hw0b) [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
              exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo = 9, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent. -/
theorem leaf_47 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(8, 9), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6)] ⟨h_8_9, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_9_10 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [18, 19, 20] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  refine stepSub 32 [18, 19, 20] _ hz0_0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 7 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 8 [1, 2, 3, 4, 5, 6, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 9 [1, 2, 3, 4, 5, 6, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 10 [1, 2, 3, 4, 5, 6, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 2 [1, 3, 4, 5, 6, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 3 [1, 4, 5, 6, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 11 [1, 4, 5, 6, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 4 [1, 5, 6, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 5 [1, 6, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 6 [1, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 22 [23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 23 [24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 24 [25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 25 [26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 26 [27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 27 [28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 28 [29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 29 [30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 30 [31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 31 [32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 32 [] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) present, (1,4) present. -/
theorem leaf_48 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : ¬ Ab B 1 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10)] ⟨h_9_10, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_4 Ms
  have hz_0 := AllS_add [2, 4, 5, 7] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 4 5 (by decide) _ (by omega) (hz 4 (by decide)) (hz 5 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) present. -/
theorem leaf_49 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : ¬ Ab B 2 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4)] ⟨h_9_10, h_1_4, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_5 Ms
  have hz_0 := AllS_add [3, 5, 6, 8] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 5 6 (by decide) _ (by omega) (hz 5 (by decide)) (hz 6 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) present. -/
theorem leaf_50 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : ¬ Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5)] ⟨h_9_10, h_1_4, h_2_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_6 Ms
  have hz_0 := AllS_add [4, 6, 7, 9] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 6 7 (by decide) _ (by omega) (hz 6 (by decide)) (hz 7 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) present. -/
theorem leaf_51 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (3, 6)] ⟨h_9_10, h_1_4, h_2_5, h_3_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_6 Ms
  have hz_0 := AllS_add [2, 6, 7, 11] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 6 7 (by decide) _ (by omega) (hz 6 (by decide)) (hz 7 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) present. -/
theorem leaf_52 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (3, 6), (1, 6)] ⟨h_9_10, h_1_4, h_2_5, h_3_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_7 Ms
  have hz_0 := AllS_add [5, 7, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) present. -/
theorem leaf_53 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7)] ⟨h_9_10, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [3, 7, 8, 12] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_54 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7)] ⟨h_9_10, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [6, 8, 9, 11] (AllS_pair hw0a hw0b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) present. -/
theorem leaf_55 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw1a hw1b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) absent. -/
theorem leaf_56 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_57 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [6, 8, 9, 11] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) present. -/
theorem leaf_58 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_59 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) present. -/
theorem leaf_60 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : ¬ Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (1, 5)] ⟨h_9_10, h_1_4, h_2_5, h_1_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_6 Ms
  have hz_0 := AllS_add [4, 6, 7, 9] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 6 7 (by decide) _ (by omega) (hz 6 (by decide)) (hz 7 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (1,6) present. -/
theorem leaf_61 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (1, 5), (3, 6)] ⟨h_9_10, h_1_4, h_2_5, h_1_5, h_3_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_6 Ms
  have hz_0 := AllS_add [2, 4, 6] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz_1 := AllS_add [3, 5, 7, 8, 10, 12] hz_0 (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_1
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (1,6) absent, (4,7) present. -/
theorem leaf_62 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6)] ⟨h_9_10, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_7 Ms
  have hz_0 := AllS_add [5, 7, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) present. -/
theorem leaf_63 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7)] ⟨h_9_10, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [2, 4, 6] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz_1 := AllS_add [4, 6, 8, 9, 11, 13] hz_0 (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_1
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_64 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7)] ⟨h_9_10, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [6, 8, 9, 11] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) present. -/
theorem leaf_65 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) absent. -/
theorem leaf_66 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_67 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [6, 8, 9, 11] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) present. -/
theorem leaf_68 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [2, 4, 6] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz_1 := AllS_add [5, 7, 9, 10, 12, 14] hz_0 (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_1
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_69 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : ¬ Ab B 1 3) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_3 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [3] hR_3 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) present. -/
theorem leaf_70 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3)] ⟨h_9_10, h_1_3, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_4 Ms
  have hz_0 := AllS_add [3, 5, 6, 8] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 5 6 (by decide) _ (by omega) (hz 5 (by decide)) (hz 6 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) present. -/
theorem leaf_71 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : ¬ Ab B 2 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4)] ⟨h_9_10, h_1_3, h_1_4, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_5 Ms
  have hz_0 := AllS_add [4, 6, 7, 9] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 6 7 (by decide) _ (by omega) (hz 6 (by decide)) (hz 7 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) present. -/
theorem leaf_72 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : ¬ Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_6 Ms
  have hz_0 := AllS_add [5, 7, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) present. -/
theorem leaf_73 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (3, 6)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_3_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_6 Ms
  have hz_0 := AllS_add [2, 6, 7, 11] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 6 7 (by decide) _ (by omega) (hz 6 (by decide)) (hz 7 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) present. -/
theorem leaf_74 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (3, 6), (1, 6)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_3_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_7 Ms
  have hz_0 := AllS_add [6, 8, 9, 11] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) present. -/
theorem leaf_75 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [3, 7, 8, 12] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_76 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [7, 9, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) present. -/
theorem leaf_77 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw1a hw1b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) absent. -/
theorem leaf_78 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_79 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [7, 9, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) present. -/
theorem leaf_80 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_81 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) present. -/
theorem leaf_82 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : ¬ Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_6 Ms
  have hz_0 := AllS_add [5, 7, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) present. -/
theorem leaf_83 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_6 Ms
  have hz_0 := AllS_add [3, 7, 8, 12] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) absent, (4,7) present. -/
theorem leaf_84 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_7 Ms
  have hz_0 := AllS_add [6, 8, 9, 11] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) present. -/
theorem leaf_85 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_86 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [7, 9, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) present. -/
theorem leaf_87 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw1a hw1b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) absent. -/
theorem leaf_88 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_89 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [7, 9, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) present. -/
theorem leaf_90 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_91 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) present. -/
theorem leaf_92 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_6 Ms
  have hz_0 := AllS_add [4, 6, 8] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz_1 := AllS_add [5, 7, 9, 10, 12, 14] hz_0 (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_1
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) present. -/
theorem leaf_93 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_7 Ms
  have hz_0 := AllS_add [6, 8, 9, 11] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) present. -/
theorem leaf_94 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_95 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [7, 9, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) present, (5,8) absent, (3,8) present. -/
theorem leaf_96 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw2a hw2b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) present, (5,8) absent, (3,8) absent. -/
theorem leaf_97 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_98 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [7, 9, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) present. -/
theorem leaf_99 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [4, 6, 8] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [6, 8, 10, 12] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [8, 10, 12, 14, 16] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [10, 12, 14, 16, 18, 20] hz0_2 (AllS_pair hw0a hw0b) (by decide)
  have hz0_4 := AllS_add [13, 15, 17, 19, 21, 23, 25, 27] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_pair hw2a hw2b) (by decide)
  refine stepSub 32 [16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_100 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) present. -/
theorem leaf_101 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [4, 6, 8] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [6, 8, 10, 12] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [8, 10, 12, 14, 16] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [10, 12, 14, 15, 16, 17, 18, 19, 21, 23] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_4 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_5 [15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 15 [17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 17 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 22 [23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 23 [24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 24 [25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 25 [26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 26 [27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 27 [28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 28 [29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 29 [30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 30 [31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 31 [32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 32 [] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_102 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [7, 9, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) present. -/
theorem leaf_103 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) absent. -/
theorem leaf_104 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_105 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [7, 9, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) present. -/
theorem leaf_106 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [4, 6, 8] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [6, 8, 10, 12] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [8, 10, 12, 14, 16] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [11, 13, 15, 16, 17, 18, 19, 20, 22, 24] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_4 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_5 [12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) present, (1,4) absent, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_107 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_4 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) present, (3,5) present. -/
theorem leaf_108 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4)] ⟨h_9_10, h_1_3, h_2_4, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_5 Ms
  have hz_0 := AllS_add [4, 6, 7, 9] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 6 7 (by decide) _ (by omega) (hz 6 (by decide)) (hz 7 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) present, (3,5) absent, (1,5) present. -/
theorem leaf_109 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) (h_3_5 : Ab B 3 5) (h_1_5 : ¬ Ab B 1 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (3, 5)] ⟨h_9_10, h_1_3, h_2_4, h_3_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  have hz_0 := AllS_add [2, 5, 6, 9] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 5 6 (by decide) _ (by omega) (hz 5 (by decide)) (hz 6 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) present, (3,5) absent, (1,5) absent, (4,6) present. -/
theorem leaf_110 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) (h_3_5 : Ab B 3 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (3, 5), (1, 5)] ⟨h_9_10, h_1_3, h_2_4, h_3_5, h_1_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_6 Ms
  have hz_0 := AllS_add [5, 7, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) present, (3,5) absent, (1,5) absent, (4,6) absent, (2,6) present. -/
theorem leaf_111 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) (h_3_5 : Ab B 3 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : ¬ Ab B 2 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (3, 5), (1, 5), (4, 6)] ⟨h_9_10, h_1_3, h_2_4, h_3_5, h_1_5, h_4_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  have hz_0 := AllS_add [3, 6, 7, 10] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 6 7 (by decide) _ (by omega) (hz 6 (by decide)) (hz 7 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) present, (3,5) absent, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) present. -/
theorem leaf_112 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) (h_3_5 : Ab B 3 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (3, 5), (1, 5), (4, 6), (2, 6)] ⟨h_9_10, h_1_3, h_2_4, h_3_5, h_1_5, h_4_6, h_2_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_6 Ms
  have hz_0 := AllS_add [2, 5, 8] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz_1 := AllS_add [3, 6, 8, 9, 11, 14] hz_0 (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_1
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) present, (3,5) absent, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) present. -/
theorem leaf_113 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) (h_3_5 : Ab B 3 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6)] ⟨h_9_10, h_1_3, h_2_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  have hz_0 := AllS_add [6, 8, 9, 11] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) present, (3,5) absent, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) present. -/
theorem leaf_114 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) (h_3_5 : Ab B 3 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : ¬ Ab B 3 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7)] ⟨h_9_10, h_1_3, h_2_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  have hz_0 := AllS_add [4, 7, 8, 11] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) present, (3,5) absent, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) present. -/
theorem leaf_115 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) (h_3_5 : Ab B 3 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7)] ⟨h_9_10, h_1_3, h_2_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [2, 5, 8] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz_1 := AllS_add [4, 7, 9, 10, 12, 15] hz_0 (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_1
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) present, (3,5) absent, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) present. -/
theorem leaf_116 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) (h_3_5 : Ab B 3 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_6_8 Ms
  have hz_0 := AllS_add [7, 9, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) present, (3,5) absent, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) absent, (4,8) present. -/
theorem leaf_117 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) (h_3_5 : Ab B 3 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : ¬ Ab B 4 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_6_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_8 Ms
  have hz_0 := AllS_add [5, 8, 9, 12] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) present, (3,5) absent, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) absent, (4,8) absent, (3,8) present. -/
theorem leaf_118 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) (h_3_5 : Ab B 3 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (6, 8), (4, 8)] ⟨h_9_10, h_1_3, h_2_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_6_8, h_4_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) present, (3,5) absent, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) absent, (4,8) absent, (3,8) absent. -/
theorem leaf_119 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) (h_3_5 : Ab B 3 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (6, 8), (4, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_6_8, h_4_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  have hR_3_6 : Reach B [3, 6] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [3, 6] (by decide)
  have hR_4_6 : Reach B [4, 6] := stepI hC hU hH [H8, [3, 6]] ⟨hH, hR_3_6, trivial⟩ [4, 6] (by decide)
  have hR_5_6 : Reach B [5, 6] := stepI hC hU hH [H8, [3, 6], [4, 6]] ⟨hH, hR_3_6, hR_4_6, trivial⟩ [5, 6] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, trivial⟩ [8] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, trivial⟩ [1] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3], [4]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3], [4], [5]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) present, (3,5) absent, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) present. -/
theorem leaf_120 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) (h_3_5 : Ab B 3 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  have hz_0 := AllS_add [7, 9, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) present, (3,5) absent, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (4,8) present. -/
theorem leaf_121 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) (h_3_5 : Ab B 3 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : ¬ Ab B 4 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (1, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_1_7, h_6_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_8 Ms
  have hz_0 := AllS_add [5, 8, 9, 12] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) present, (3,5) absent, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (4,8) absent, (3,8) present. -/
theorem leaf_122 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) (h_3_5 : Ab B 3 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (1, 7), (6, 8), (4, 8)] ⟨h_9_10, h_1_3, h_2_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_1_7, h_6_8, h_4_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_4 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [2, 5, 8] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [3, 6, 9, 12] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [4, 7, 10, 13, 16] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [7, 10, 12, 13, 15, 16, 18, 19, 21, 24] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [10, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 32] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [13, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_4 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [13, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_5 [12, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 17 [12, 15, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 22 [12, 15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 20 [12, 15, 18, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 25 [12, 15, 18, 21, 23, 24, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 23 [12, 15, 18, 21, 24, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 28 [12, 15, 18, 21, 24, 26, 27, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 26 [12, 15, 18, 21, 24, 27, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 31 [12, 15, 18, 21, 24, 27, 29, 30, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 29 [12, 15, 18, 21, 24, 27, 30, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) present, (3,5) absent, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (4,8) absent, (3,8) absent. -/
theorem leaf_123 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : ¬ Ab B 1 4) (h_3_5 : Ab B 3 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (1, 7), (6, 8), (4, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_1_7, h_6_8, h_4_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_4 Ms
  have hR_3_6 : Reach B [3, 6] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [3, 6] (by decide)
  have hR_4_6 : Reach B [4, 6] := stepI hC hU hH [H8, [3, 6]] ⟨hH, hR_3_6, trivial⟩ [4, 6] (by decide)
  have hR_5_6 : Reach B [5, 6] := stepI hC hU hH [H8, [3, 6], [4, 6]] ⟨hH, hR_3_6, hR_4_6, trivial⟩ [5, 6] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, trivial⟩ [8] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, trivial⟩ [1] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3], [4]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3], [4], [5]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) present. -/
theorem leaf_124 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_5 Ms
  have hz_0 := AllS_add [5, 7, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) present, (3,6) present. -/
theorem leaf_125 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : ¬ Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_6 Ms
  have hz_0 := AllS_add [4, 7, 8, 11] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) present, (3,6) absent, (1,6) present. -/
theorem leaf_126 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (3, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_3_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_6 Ms
  have hz_0 := AllS_add [2, 6, 7, 11] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 6 7 (by decide) _ (by omega) (hz 6 (by decide)) (hz 7 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) present. -/
theorem leaf_127 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (3, 6), (1, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_3_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_7 Ms
  have hz_0 := AllS_add [5, 8, 9, 12] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) present. -/
theorem leaf_128 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [3, 7, 8, 12] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_129 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [6, 9, 10, 13] (AllS_pair hw1a hw1b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) present. -/
theorem leaf_130 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw1a hw1b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) absent. -/
theorem leaf_131 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_132 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [6, 9, 10, 13] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) present. -/
theorem leaf_133 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_134 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) present. -/
theorem leaf_135 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : ¬ Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_6 Ms
  have hz_0 := AllS_add [6, 8, 9, 11] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) present. -/
theorem leaf_136 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_6 Ms
  have hz_0 := AllS_add [3, 7, 8, 12] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) absent, (4,7) present. -/
theorem leaf_137 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_7 Ms
  have hz_0 := AllS_add [7, 9, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) present. -/
theorem leaf_138 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_139 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [9, 11, 13, 15] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [14, 16, 17, 18, 19, 20, 21, 23] hz0_1 (AllS_pair hw3a hw3b) (by decide)
  have hz0_3 := AllS_add [19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_2 (AllS_pair hw3a hw3b) (by decide)
  have hz0_4 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) present. -/
theorem leaf_140 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw1a hw1b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) absent. -/
theorem leaf_141 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_142 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [9, 11, 13, 15] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [14, 16, 17, 18, 19, 20, 21, 23] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  have hz0_3 := AllS_add [19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  have hz0_4 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) present. -/
theorem leaf_143 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_144 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) present. -/
theorem leaf_145 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_6 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [9, 11, 13, 15] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [12, 14, 16, 18, 20] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [15, 17, 19, 21, 23, 25] hz0_2 (AllS_pair hw0a hw0b) (by decide)
  have hz0_4 := AllS_add [18, 20, 22, 24, 26, 28, 30] hz0_3 (AllS_pair hw0a hw0b) (by decide)
  have hz0_5 := AllS_add [19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_4 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_5 [10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) present. -/
theorem leaf_146 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_7 Ms
  have hz_0 := AllS_add [7, 9, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) present. -/
theorem leaf_147 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_148 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [9, 11, 13, 15] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [14, 16, 17, 18, 19, 20, 21, 23] hz0_1 (AllS_pair hw3a hw3b) (by decide)
  have hz0_3 := AllS_add [19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_2 (AllS_pair hw3a hw3b) (by decide)
  have hz0_4 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) present, (5,8) absent, (3,8) present. -/
theorem leaf_149 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw2a hw2b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) present, (5,8) absent, (3,8) absent. -/
theorem leaf_150 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_151 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [9, 11, 13, 15] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [14, 16, 17, 18, 19, 20, 21, 23] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  have hz0_3 := AllS_add [19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  have hz0_4 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) present. -/
theorem leaf_152 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [9, 11, 13, 15] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [12, 14, 16, 18, 20] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [15, 17, 19, 21, 23, 25, 27] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_3 (AllS_pair hw2a hw2b) (by decide)
  refine stepSub 32 [18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_4 [11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_153 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) present. -/
theorem leaf_154 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [9, 11, 13, 15] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [12, 14, 16, 18, 20] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [14, 16, 18, 19, 20, 21, 22, 23, 25, 27] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_155 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [9, 11, 13, 15] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [14, 16, 17, 18, 19, 20, 21, 23] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  have hz0_3 := AllS_add [19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  have hz0_4 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (4,8) present, (3,8) present. -/
theorem leaf_156 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : ¬ Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_8 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw1a hw1b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (4,8) present, (3,8) absent. -/
theorem leaf_157 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : ¬ Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_8 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (4,8) absent, (3,8) present. -/
theorem leaf_158 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (5, 8), (4, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_5_8, h_4_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (4,8) absent, (3,8) absent. -/
theorem leaf_159 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (5, 8), (4, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_5_8, h_4_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_160 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [9, 11, 13, 15] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [14, 16, 17, 18, 19, 20, 21, 23] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (4,8) present, (3,8) present. -/
theorem leaf_161 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : ¬ Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_8 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [10, 12, 14, 16, 18] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [14, 16, 18, 20, 22, 24, 26] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  have hz0_4 := AllS_add [18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_4 [11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (4,8) present, (3,8) absent. -/
theorem leaf_162 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : ¬ Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_8 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (4,8) absent, (3,8) present. -/
theorem leaf_163 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7), (5, 8), (4, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, h_5_8, h_4_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 8, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [9, 11, 13, 15] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [12, 14, 16, 18, 20] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [15, 17, 19, 20, 21, 22, 23, 24, 26, 28] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_5 [10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) present, (2,5) absent, (1,5) absent, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (4,8) absent, (3,8) absent. -/
theorem leaf_164 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7), (5, 8), (4, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, h_5_8, h_4_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_5 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present, (1,5) present. -/
theorem leaf_165 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_5 Ms
  have hz_0 := AllS_add [3, 6, 7, 10] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 6 7 (by decide) _ (by omega) (hz 6 (by decide)) (hz 7 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present, (1,5) absent, (4,6) present. -/
theorem leaf_166 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (1, 5)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_1_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_6 Ms
  have hz_0 := AllS_add [6, 8, 9, 11] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present, (1,5) absent, (4,6) absent, (2,6) present. -/
theorem leaf_167 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : ¬ Ab B 2 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (1, 5), (4, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_1_5, h_4_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  have hz_0 := AllS_add [4, 7, 8, 11] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) present. -/
theorem leaf_168 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (1, 5), (4, 6), (2, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_1_5, h_4_6, h_2_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_6 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [4, 7, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [6, 9, 12, 15] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [7, 10, 12, 13, 15, 16, 18, 21] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [8, 11, 13, 14, 16, 17, 18, 19, 21, 22, 24, 27] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [9, 12, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 30] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [10, 13, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31] hz0_4 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [10, 13, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31] _ hz0_5 [5, 10, 15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 10 [5, 15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 5 [15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 15 [18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 18 [20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 20 [21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 21 [23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 23 [24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 24 [25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 25 [26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 26 [27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 27 [28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 28 [29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 29 [30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 30 [31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 31 [32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 32 [] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) present. -/
theorem leaf_169 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  have hz_0 := AllS_add [7, 9, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) present. -/
theorem leaf_170 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : ¬ Ab B 3 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  have hz_0 := AllS_add [5, 8, 9, 12] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) present. -/
theorem leaf_171 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [4, 7, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [6, 9, 12, 15] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [8, 11, 14, 17, 20] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [10, 13, 16, 19, 22, 25] hz0_2 (AllS_pair hw0a hw0b) (by decide)
  have hz0_4 := AllS_add [12, 15, 17, 18, 20, 21, 23, 24, 26, 27, 29, 32] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [11, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) present. -/
theorem leaf_172 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_6_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [4, 7, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [6, 9, 12, 15] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [12, 14, 15, 17, 18, 20, 21, 23] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  have hz0_3 := AllS_add [18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  have hz0_4 := AllS_add [19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) absent, (4,8) present. -/
theorem leaf_173 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : ¬ Ab B 4 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_6_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_8 Ms
  have hz_0 := AllS_add [6, 9, 10, 13] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) absent, (4,8) absent, (3,8) present. -/
theorem leaf_174 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (6, 8), (4, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_6_8, h_4_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) absent, (4,8) absent, (3,8) absent. -/
theorem leaf_175 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (6, 8), (4, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_6_8, h_4_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  have hR_3_6 : Reach B [3, 6] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [3, 6] (by decide)
  have hR_4_6 : Reach B [4, 6] := stepI hC hU hH [H8, [3, 6]] ⟨hH, hR_3_6, trivial⟩ [4, 6] (by decide)
  have hR_5_6 : Reach B [5, 6] := stepI hC hU hH [H8, [3, 6], [4, 6]] ⟨hH, hR_3_6, hR_4_6, trivial⟩ [5, 6] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, trivial⟩ [8] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, trivial⟩ [1] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3], [4]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3], [4], [5]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) present. -/
theorem leaf_176 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [4, 7, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [6, 9, 12, 15] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [12, 14, 15, 17, 18, 20, 21, 23] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (4,8) present. -/
theorem leaf_177 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : ¬ Ab B 4 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (1, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_1_7, h_6_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_8 Ms
  have hz_0 := AllS_add [6, 9, 10, 13] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (4,8) absent, (3,8) present. -/
theorem leaf_178 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (1, 7), (6, 8), (4, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_1_7, h_6_8, h_4_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [4, 7, 10] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [6, 9, 12, 15] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [8, 11, 14, 17, 20] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [11, 14, 16, 17, 19, 20, 22, 23, 25, 28] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31] _ hz0_4 [3, 11, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 3 [11, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 16 [11, 14, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 21 [11, 14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 19 [11, 14, 17, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 11 [14, 17, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 14 [17, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 17 [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 20 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 22 [23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 23 [24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 24 [25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 25 [26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 26 [27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 27 [28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 28 [29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 29 [30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 30 [31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 31 [32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 32 [] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) present, (1,5) absent, (4,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (4,8) absent, (3,8) absent. -/
theorem leaf_179 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : ¬ Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (1, 7), (6, 8), (4, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_1_7, h_6_8, h_4_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_5 Ms
  have hR_3_6 : Reach B [3, 6] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [3, 6] (by decide)
  have hR_4_6 : Reach B [4, 6] := stepI hC hU hH [H8, [3, 6]] ⟨hH, hR_3_6, trivial⟩ [4, 6] (by decide)
  have hR_5_6 : Reach B [5, 6] := stepI hC hU hH [H8, [3, 6], [4, 6]] ⟨hH, hR_3_6, hR_4_6, trivial⟩ [5, 6] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, trivial⟩ [8] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, trivial⟩ [1] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3], [4]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3], [4], [5]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) present, (3,6) present. -/
theorem leaf_180 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_6 Ms
  have hz_0 := AllS_add [4, 7, 8, 11] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) present, (3,6) absent, (1,6) present. -/
theorem leaf_181 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (3, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_3_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_6 Ms
  have hz_0 := AllS_add [2, 6, 7, 11] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 6 7 (by decide) _ (by omega) (hz 6 (by decide)) (hz 7 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) present, (3,6) absent, (1,6) absent, (4,7) present. -/
theorem leaf_182 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (3, 6), (1, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_3_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_7 Ms
  have hz_0 := AllS_add [5, 8, 9, 12] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) present. -/
theorem leaf_183 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (3, 6), (1, 6), (4, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_3_6, h_1_6, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [3, 7, 8, 12] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_184 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [6, 9, 10, 13] (AllS_pair hw0a hw0b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) present. -/
theorem leaf_185 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw0a hw0b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) absent. -/
theorem leaf_186 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_187 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [6, 9, 10, 13] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) present. -/
theorem leaf_188 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) present, (3,6) absent, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_189 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_6 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) present. -/
theorem leaf_190 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_6 Ms
  have hz_0 := AllS_add [4, 7, 8, 11] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) present. -/
theorem leaf_191 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_6 Ms
  have hz_0 := AllS_add [2, 6, 7, 11] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 6 7 (by decide) _ (by omega) (hz 6 (by decide)) (hz 7 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) present, (4,7) present. -/
theorem leaf_192 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_7 Ms
  have hz_0 := AllS_add [5, 8, 9, 12] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (2,7) present. -/
theorem leaf_193 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (4, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [3, 7, 8, 12] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_194 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (4, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [6, 9, 10, 13] (AllS_pair hw0a hw0b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) present. -/
theorem leaf_195 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw0a hw0b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) absent. -/
theorem leaf_196 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_197 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [6, 9, 10, 13] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) present. -/
theorem leaf_198 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_199 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) absent, (4,7) present. -/
theorem leaf_200 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (5, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_5_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_7 Ms
  have hz_0 := AllS_add [5, 8, 9, 12] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) present. -/
theorem leaf_201 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [3, 7, 8, 12] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_202 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [6, 9, 10, 13] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) present. -/
theorem leaf_203 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) absent. -/
theorem leaf_204 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_2_5_6_8 : Reach B [2, 5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [2, 5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) absent, (6,8) present, (5,8) present. -/
theorem leaf_205 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [6, 9, 10, 13] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) absent, (6,8) present, (5,8) absent, (3,8) present. -/
theorem leaf_206 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) absent, (6,8) present, (5,8) absent, (3,8) absent. -/
theorem leaf_207 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_2_5_6_8 : Reach B [2, 5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [2, 5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (5,8) present. -/
theorem leaf_208 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (1, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_1_7, h_6_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_8 Ms
  have hz_0 := AllS_add [6, 9, 10, 13] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (5,8) absent, (3,8) present. -/
theorem leaf_209 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (1, 7), (6, 8), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_1_7, h_6_8, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) present, (4,6) absent, (3,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_210 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (1, 7), (6, 8), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_1_7, h_6_8, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_5 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_2_5_6_8 : Reach B [2, 5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [2, 5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) present. -/
theorem leaf_211 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_6 Ms
  have hz_0 := AllS_add [7, 9, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) present, (1,6) present. -/
theorem leaf_212 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_6 Ms
  have hz_0 := AllS_add [3, 7, 8, 12] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) present, (1,6) absent, (4,7) present. -/
theorem leaf_213 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (1, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_7 Ms
  have hz_0 := AllS_add [6, 9, 10, 13] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) present. -/
theorem leaf_214 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_215 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [12, 14, 16, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [16, 18, 20, 22, 24] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_2 (AllS_pair hw3a hw3b) (by decide)
  have hz0_4 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_4 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) present. -/
theorem leaf_216 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw1a hw1b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) absent. -/
theorem leaf_217 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_218 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [12, 14, 16, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [16, 18, 20, 22, 24] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  have hz0_4 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_4 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) present. -/
theorem leaf_219 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) present, (1,6) absent, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_220 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) present. -/
theorem leaf_221 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_6 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [12, 14, 16, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [16, 18, 20, 22, 24] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [17, 19, 21, 22, 23, 24, 25, 26, 28, 30] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_4 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_5 [10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) present. -/
theorem leaf_222 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [12, 14, 16, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [16, 18, 20, 22, 24] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) present. -/
theorem leaf_223 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_224 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [12, 14, 16, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [16, 18, 20, 22, 24] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_2 (AllS_pair hw3a hw3b) (by decide)
  have hz0_4 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_4 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) present, (5,8) absent, (3,8) present. -/
theorem leaf_225 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw2a hw2b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) present, (5,8) absent, (3,8) absent. -/
theorem leaf_226 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_227 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [12, 14, 16, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [16, 18, 20, 22, 24] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  have hz0_4 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_4 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) present. -/
theorem leaf_228 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [12, 14, 16, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [15, 17, 19, 21, 23, 25] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  have hz0_4 := AllS_add [19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [20, 22, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [20, 22, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_229 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) present. -/
theorem leaf_230 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [12, 14, 16, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [16, 18, 20, 22, 24] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [18, 20, 22, 23, 24, 25, 26, 27, 29, 31] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_4 [9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_231 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [12, 14, 16, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [16, 18, 20, 22, 24] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  have hz0_4 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_4 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (4,8) present, (3,8) present. -/
theorem leaf_232 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : ¬ Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_8 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw1a hw1b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (4,8) present, (3,8) absent. -/
theorem leaf_233 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : ¬ Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_8 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_3_4_6_8 : Reach B [3, 4, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [3, 4, 6, 8] (by decide)
  have hR_4_5_6_8 : Reach B [4, 5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, trivial⟩ [4, 5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (4,8) absent, (3,8) present. -/
theorem leaf_234 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (5, 8), (4, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_5_8, h_4_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (4,8) absent, (3,8) absent. -/
theorem leaf_235 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (5, 8), (4, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_5_8, h_4_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_3_4_6_8 : Reach B [3, 4, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [3, 4, 6, 8] (by decide)
  have hR_4_5_6_8 : Reach B [4, 5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, trivial⟩ [4, 5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_236 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [12, 14, 16, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [16, 18, 20, 22, 24] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_4 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (4,8) present, (3,8) present. -/
theorem leaf_237 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : ¬ Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_8 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [12, 14, 16, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [16, 18, 20, 22, 24, 26] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  have hz0_4 := AllS_add [20, 22, 24, 25, 26, 27, 28, 29, 30, 31] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [20, 22, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_4 [9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (4,8) present, (3,8) absent. -/
theorem leaf_238 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : ¬ Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_8 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_3_4_6_8 : Reach B [3, 4, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [3, 4, 6, 8] (by decide)
  have hR_4_5_6_8 : Reach B [4, 5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, trivial⟩ [4, 5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (4,8) absent, (3,8) present. -/
theorem leaf_239 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7), (5, 8), (4, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, h_5_8, h_4_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [11, 13, 15, 16, 18, 20] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [14, 16, 18, 19, 21, 23, 24, 26, 28] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [15, 17, 19, 20, 22, 24, 25, 27, 29] hz0_2 (AllS_one hb0) (by decide)
  refine stepSub 32 [15, 17, 19, 20, 22, 24, 25, 27, 29] _ hz0_3 [1, 2, 4, 6, 9, 11, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 6 [1, 2, 4, 9, 11, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 11 [1, 2, 4, 9, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 4 [1, 2, 9, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 9 [1, 2, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [2, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 2 [14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) present, (3,6) absent, (2,6) absent, (1,6) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (4,8) absent, (3,8) absent. -/
theorem leaf_240 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7), (5, 8), (4, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, h_5_8, h_4_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_6 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_3_4_6_8 : Reach B [3, 4, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [3, 4, 6, 8] (by decide)
  have hR_4_5_6_8 : Reach B [4, 5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, trivial⟩ [4, 5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) present, (2,6) present. -/
theorem leaf_241 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_6 Ms
  have hz_0 := AllS_add [5, 8, 9, 12] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) present, (2,6) absent, (1,6) present. -/
theorem leaf_242 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (2, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_2_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_6 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 9, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [9, 12, 15, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [12, 15, 18, 21, 24] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [13, 16, 18, 19, 21, 22, 24, 25, 27, 30] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_4 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_5 [10, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) present, (2,6) absent, (1,6) absent, (5,7) present. -/
theorem leaf_243 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (2, 6), (1, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_2_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 9, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [11, 13, 14, 16, 17, 19] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [16, 18, 19, 20, 21, 22, 23, 24, 26] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_3 [10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) present, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) present. -/
theorem leaf_244 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : ¬ Ab B 3 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  have hz_0 := AllS_add [6, 9, 10, 13] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) present, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) present. -/
theorem leaf_245 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 9, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [8, 11, 13, 14, 16, 19] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [10, 13, 15, 16, 18, 20, 21, 23, 26] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [10, 13, 15, 16, 18, 20, 21, 23, 26] _ hz0_2 [1, 2, 3, 4, 5, 7, 8, 10, 13, 15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 13 [1, 2, 3, 4, 5, 7, 8, 10, 15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 5 [1, 2, 3, 4, 7, 8, 10, 15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 7 [1, 2, 3, 4, 8, 10, 15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 8 [1, 2, 3, 4, 10, 15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [2, 3, 4, 10, 15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 10 [2, 3, 4, 15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 2 [3, 4, 15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 3 [4, 15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 4 [15, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 15 [18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 18 [20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 20 [21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 21 [23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 23 [24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 24 [25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 25 [26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 26 [27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 27 [28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 28 [29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 29 [30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 30 [31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 31 [32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 32 [] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) present, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) present. -/
theorem leaf_246 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_6_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [4, 7, 10, 13] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [10, 12, 13, 15, 16, 18, 19, 21] hz0_0 (AllS_pair hw2a hw2b) (by decide)
  have hz0_2 := AllS_add [16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  have hz0_3 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_3 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) present, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) absent, (4,8) present. -/
theorem leaf_247 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : ¬ Ab B 4 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_6_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 9, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [7, 10, 13, 16, 19] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [11, 14, 15, 17, 18, 20, 21, 23, 24, 27] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  have hz0_3 := AllS_add [15, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  have hz0_4 := AllS_add [16, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [10, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) present, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) absent, (4,8) absent, (3,8) present. -/
theorem leaf_248 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (6, 8), (4, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_6_8, h_4_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) present, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) absent, (4,8) absent, (3,8) absent. -/
theorem leaf_249 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (6, 8), (4, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_6_8, h_4_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  have hR_3_6 : Reach B [3, 6] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [3, 6] (by decide)
  have hR_4_6 : Reach B [4, 6] := stepI hC hU hH [H8, [3, 6]] ⟨hH, hR_3_6, trivial⟩ [4, 6] (by decide)
  have hR_5_6 : Reach B [5, 6] := stepI hC hU hH [H8, [3, 6], [4, 6]] ⟨hH, hR_3_6, hR_4_6, trivial⟩ [5, 6] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, trivial⟩ [8] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, trivial⟩ [1] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3], [4]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3], [4], [5]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) present, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) present. -/
theorem leaf_250 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 9, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [9, 12, 15, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [15, 17, 18, 20, 21, 23, 24, 26] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_4 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) present, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (4,8) present. -/
theorem leaf_251 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : ¬ Ab B 4 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (1, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_1_7, h_6_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 9, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [10, 13, 14, 16, 17, 20] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [14, 17, 18, 20, 21, 22, 24, 25, 28] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [15, 18, 19, 21, 22, 23, 25, 26, 29] hz0_2 (AllS_one hb0) (by decide)
  refine stepSub 32 [15, 18, 19, 21, 22, 23, 25, 26, 29] _ hz0_3 [1, 2, 4, 5, 8, 12, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 2 [1, 4, 5, 8, 12, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 4 [1, 5, 8, 12, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 8 [1, 5, 12, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [5, 12, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 5 [12, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) present, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (4,8) absent, (3,8) present. -/
theorem leaf_252 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (1, 7), (6, 8), (4, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_1_7, h_6_8, h_4_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 9, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [9, 12, 15, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [12, 15, 17, 18, 20, 21, 23, 26] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [15, 18, 20, 21, 23, 24, 25, 26, 28, 29, 31] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [15, 18, 20, 21, 23, 24, 25, 26, 28, 29, 31] _ hz0_3 [2, 5, 10, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 5 [2, 10, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 15 [2, 10, 13, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 20 [2, 10, 13, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 18 [2, 10, 13, 16, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 10 [2, 13, 16, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 2 [13, 16, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 13 [16, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 16 [19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 19 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 22 [23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 23 [24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 24 [25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 25 [26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 26 [27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 27 [28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 28 [29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 29 [30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 30 [31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 31 [32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 32 [] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) present, (2,6) absent, (1,6) absent, (5,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (4,8) absent, (3,8) absent. -/
theorem leaf_253 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : ¬ Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (1, 7), (6, 8), (4, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_1_7, h_6_8, h_4_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_6 Ms
  have hR_3_6 : Reach B [3, 6] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [3, 6] (by decide)
  have hR_4_6 : Reach B [4, 6] := stepI hC hU hH [H8, [3, 6]] ⟨hH, hR_3_6, trivial⟩ [4, 6] (by decide)
  have hR_5_6 : Reach B [5, 6] := stepI hC hU hH [H8, [3, 6], [4, 6]] ⟨hH, hR_3_6, hR_4_6, trivial⟩ [5, 6] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, trivial⟩ [8] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, trivial⟩ [1] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3], [4]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3], [4], [5]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) present. -/
theorem leaf_254 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_6 Ms
  have hz_0 := AllS_add [3, 7, 8, 12] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) present, (4,7) present. -/
theorem leaf_255 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_7 Ms
  have hz_0 := AllS_add [6, 9, 10, 13] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) present, (4,7) absent, (2,7) present. -/
theorem leaf_256 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (4, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) present, (4,7) absent, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_257 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (4, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [7, 9, 11, 13] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [12, 14, 16, 18, 20] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [17, 19, 21, 23, 25, 27] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_2 (AllS_pair hw3a hw3b) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_3 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) present, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) present. -/
theorem leaf_258 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw0a hw0b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) present, (4,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (3,8) absent. -/
theorem leaf_259 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) present, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_260 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [7, 9, 11, 13] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [12, 14, 16, 18, 20] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [17, 19, 21, 23, 25, 27] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_3 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) present, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) present. -/
theorem leaf_261 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) present, (4,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_262 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) present. -/
theorem leaf_263 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_7 Ms
  have hz_0 := AllS_add [6, 9, 10, 13] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) present. -/
theorem leaf_264 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) present, (6,8) present, (5,8) present. -/
theorem leaf_265 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_6_8 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 12, 14] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz0_1 := AllS_add [14, 16, 18, 20, 22] hz0_0 (AllS_pair hw2a hw2b) (by decide)
  have hz0_2 := AllS_add [19, 21, 22, 23, 24, 25, 26, 27, 28, 30] hz0_1 (AllS_pair hw3a hw3b) (by decide)
  have hz0_3 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_2 (AllS_one hb0) (by decide)
  have hz0_4 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) present, (6,8) present, (5,8) absent, (3,8) present. -/
theorem leaf_266 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_6_8 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw0a hw0b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) present, (6,8) present, (5,8) absent, (3,8) absent. -/
theorem leaf_267 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_6_8 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_2_5_6_8 : Reach B [2, 5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [2, 5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) present, (6,8) absent, (5,8) present. -/
theorem leaf_268 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_6_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [4, 8, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [6, 10, 14, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [7, 11, 13, 15, 17, 19, 21, 25] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [8, 12, 14, 16, 18, 20, 22, 24, 26, 28, 32] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [13, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_3 (AllS_pair hw2a hw2b) (by decide)
  have hz0_5 := AllS_add [18, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_4 (AllS_pair hw2a hw2b) (by decide)
  refine stepSub 32 [18, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_5 [9, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) present, (6,8) absent, (5,8) absent, (3,8) present. -/
theorem leaf_269 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (6, 8), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_6_8, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) present, (6,8) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_270 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (6, 8), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_6_8, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_2_5_6_8 : Reach B [2, 5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [2, 5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) absent, (6,8) present, (5,8) present. -/
theorem leaf_271 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 12, 14] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [14, 16, 18, 20, 22] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [19, 21, 22, 23, 24, 25, 26, 27, 28, 30] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  have hz0_3 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_2 (AllS_one hb0) (by decide)
  have hz0_4 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) absent, (6,8) present, (5,8) absent, (3,8) present. -/
theorem leaf_272 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) absent, (6,8) present, (5,8) absent, (3,8) absent. -/
theorem leaf_273 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_2_5_6_8 : Reach B [2, 5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [2, 5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (5,8) present. -/
theorem leaf_274 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (1, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_1_7, h_6_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [4, 8, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [9, 12, 13, 16, 17, 20] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [14, 17, 18, 20, 21, 22, 24, 25, 28] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [15, 18, 19, 21, 22, 23, 25, 26, 29] hz0_2 (AllS_one hb0) (by decide)
  have hz0_4 := AllS_add [16, 19, 20, 22, 23, 24, 26, 27, 30] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [17, 20, 21, 23, 24, 25, 27, 28, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [17, 20, 21, 23, 24, 25, 27, 28, 31] _ hz0_5 [2, 3, 6, 10, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 13 [2, 3, 6, 10, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepSub 32 [5, 8] _ (AllS_pair hw1a hw1b) [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (5,8) absent, (3,8) present. -/
theorem leaf_275 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (1, 7), (6, 8), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_1_7, h_6_8, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) present, (1,6) absent, (5,7) absent, (4,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_276 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : ¬ Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (1, 6), (5, 7), (4, 7), (2, 7), (1, 7), (6, 8), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_1_6, h_5_7, h_4_7, h_2_7, h_1_7, h_6_8, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_6 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_2_5_6_8 : Reach B [2, 5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [2, 5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) present, (5,7) present, (4,7) present. -/
theorem leaf_277 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [10, 12, 14] (AllS_pair hw1a hw1b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [14, 16, 17, 18, 19, 21] hz0_0 (AllS_pair hw2a hw2b) (by decide)
  have hz0_2 := AllS_add [18, 20, 21, 22, 23, 24, 25, 26, 28] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  have hz0_3 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_3 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) present, (5,7) present, (4,7) absent, (3,7) present. -/
theorem leaf_278 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (4, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_7 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) present, (5,7) present, (4,7) absent, (3,7) absent, (1,7) present. -/
theorem leaf_279 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_1_7 : ¬ Ab B 1 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (4, 7), (3, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_4_7, h_3_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  have hz_0 := AllS_add [2, 7, 8, 13] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) present, (5,7) present, (4,7) absent, (3,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_280 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (4, 7), (3, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_4_7, h_3_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [2, 7, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [7, 9, 12, 14, 17, 19] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [12, 14, 16, 17, 19, 21, 22, 24, 26] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [17, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_3 (AllS_pair hw2a hw2b) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_4 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) present, (5,7) present, (4,7) absent, (3,7) absent, (1,7) absent, (5,8) absent. -/
theorem leaf_281 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (4, 7), (3, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_4_7, h_3_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [2, 7, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [3, 8, 13, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [4, 9, 14, 19, 24] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [5, 10, 15, 20, 25, 30] hz0_2 (AllS_pair hw0a hw0b) (by decide)
  have hz0_4 := AllS_add [10, 12, 15, 17, 20, 22, 25, 27, 30, 32] hz0_3 (AllS_pair hw1a hw1b) (by decide)
  have hz0_5 := AllS_add [15, 17, 19, 20, 22, 24, 25, 27, 29, 30, 32] hz0_4 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [15, 17, 19, 20, 22, 24, 25, 27, 29, 30, 32] _ hz0_5 [1, 4, 6, 9, 11, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 11 [1, 4, 6, 9, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 6 [1, 4, 9, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 9 [1, 4, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [4, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 4 [14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) present, (5,7) absent, (4,7) present. -/
theorem leaf_282 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (5, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_5_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [2, 7, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [3, 8, 13, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [7, 10, 12, 15, 17, 20, 22, 25] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [11, 14, 16, 17, 19, 21, 22, 24, 26, 27, 29, 32] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [11, 14, 16, 17, 19, 21, 22, 24, 26, 27, 29, 32] _ hz0_3 [1, 2, 4, 7, 9, 12, 14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 12 [1, 2, 4, 7, 9, 14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 7 [1, 2, 4, 9, 14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 9 [1, 2, 4, 14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [2, 4, 14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 2 [4, 14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 4 [14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 14 [17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 17 [19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 19 [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 20 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 22 [23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 23 [24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 24 [25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 25 [26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 26 [27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 27 [28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 28 [29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 29 [30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 30 [31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 31 [32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 32 [] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) present, (5,7) absent, (4,7) absent, (3,7) present. -/
theorem leaf_283 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (5, 7), (4, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_5_7, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  have hz_0 := AllS_add [4, 8, 9, 13] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) present, (5,7) absent, (4,7) absent, (3,7) absent, (1,7) present. -/
theorem leaf_284 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_1_7 : ¬ Ab B 1 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (5, 7), (4, 7), (3, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_5_7, h_4_7, h_3_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  have hz_0 := AllS_add [2, 7, 8, 13] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 7 8 (by decide) _ (by omega) (hz 7 (by decide)) (hz 8 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) present, (5,7) absent, (4,7) absent, (3,7) absent, (1,7) absent, (6,8) present. -/
theorem leaf_285 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (5, 7), (4, 7), (3, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_5_7, h_4_7, h_3_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_6 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [2, 7, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [8, 10, 13, 15, 18, 20] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [14, 16, 18, 19, 21, 23, 24, 26, 28] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [14, 16, 18, 19, 21, 23, 24, 26, 28] _ hz0_2 [1, 2, 3, 5, 7, 10, 12, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [2, 3, 5, 7, 10, 12, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 10 [2, 3, 5, 7, 12, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 3 [2, 5, 7, 12, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 5 [2, 7, 12, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepSub 32 [6, 8] _ (AllS_pair hw1a hw1b) [9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) present, (5,7) absent, (4,7) absent, (3,7) absent, (1,7) absent, (6,8) absent. -/
theorem leaf_286 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : ¬ Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (5, 7), (4, 7), (3, 7), (1, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_5_7, h_4_7, h_3_7, h_1_7, h_6_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_6 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 29 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 26 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 23 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 20 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 17 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 14 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 11 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [2, 7, 12] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [3, 8, 13, 18] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  refine stepSub 32 [3, 8, 13, 18] _ hz0_1 [22, 25, 27, 28, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 22 [25, 27, 28, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 25 [27, 28, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 27 [28, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 28 [30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 30 [31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 31 [32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 32 [] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) present. -/
theorem leaf_287 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [10, 12, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [14, 16, 17, 18, 19, 21] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [18, 20, 21, 22, 23, 24, 25, 26, 28] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_3 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) present, (2,7) present. -/
theorem leaf_288 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) present, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_289 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 12, 14] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [13, 15, 16, 17, 18, 19, 20, 22] hz0_0 (AllS_pair hw3a hw3b) (by decide)
  have hz0_2 := AllS_add [18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30] hz0_1 (AllS_pair hw3a hw3b) (by decide)
  have hz0_3 := AllS_add [19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_2 (AllS_one hb0) (by decide)
  have hz0_4 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) present, (2,7) absent, (1,7) present, (5,8) absent, (3,8) present. -/
theorem leaf_290 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw2a hw2b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) present, (2,7) absent, (1,7) present, (5,8) absent, (3,8) absent. -/
theorem leaf_291 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) present, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_292 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 12, 14] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [13, 15, 16, 17, 18, 19, 20, 22] hz0_0 (AllS_pair hw2a hw2b) (by decide)
  have hz0_2 := AllS_add [18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  have hz0_3 := AllS_add [19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_2 (AllS_one hb0) (by decide)
  have hz0_4 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [21, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) present, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) present. -/
theorem leaf_293 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [10, 12, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [13, 15, 17, 19, 21] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [16, 18, 20, 22, 24, 26, 28] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  have hz0_4 := AllS_add [20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_4 [9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) present, (2,7) absent, (1,7) absent, (5,8) absent, (3,8) absent. -/
theorem leaf_294 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) absent, (2,7) present, (1,7) present. -/
theorem leaf_295 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_1_7 Ms
  have hz_0 := AllS_add [3, 8, 9, 14] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) absent, (2,7) present, (1,7) absent, (5,8) present. -/
theorem leaf_296 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [10, 12, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [15, 17, 19, 21] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [17, 19, 21, 22, 23, 24, 26, 28] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_3 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) absent, (2,7) present, (1,7) absent, (5,8) absent. -/
theorem leaf_297 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [10, 12, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [12, 14, 16, 17, 19, 21] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [14, 16, 18, 19, 21, 23, 24, 26, 28] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [15, 17, 19, 20, 22, 24, 25, 27, 29] hz0_2 (AllS_one hb0) (by decide)
  refine stepSub 32 [15, 17, 19, 20, 22, 24, 25, 27, 29] _ hz0_3 [1, 2, 4, 6, 9, 11, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 11 [1, 2, 4, 6, 9, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 4 [1, 2, 6, 9, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 6 [1, 2, 9, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 9 [1, 2, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [2, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 2 [14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) present. -/
theorem leaf_298 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [10, 12, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [15, 17, 19, 21] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [16, 18, 20, 22, 24, 26, 28] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  have hz0_3 := AllS_add [17, 19, 21, 23, 25, 27, 29, 31] hz0_2 (AllS_pair hw1a hw1b) (by decide)
  have hz0_4 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_3 (AllS_pair hw2a hw2b) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_4 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (4,8) present, (3,8) present. -/
theorem leaf_299 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : ¬ Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_8 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw1a hw1b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (4,8) present, (3,8) absent. -/
theorem leaf_300 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : ¬ Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_8 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_3_4_6_8 : Reach B [3, 4, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [3, 4, 6, 8] (by decide)
  have hR_4_5_6_8 : Reach B [4, 5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, trivial⟩ [4, 5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (5,8) absent, (4,8) absent. -/
theorem leaf_301 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : Ab B 4 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (5, 8), (4, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_5_8, h_4_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 27 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 22 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 17 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 7 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [10, 12, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [11, 13, 15, 17, 19, 21] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [12, 14, 16, 18, 20, 22] hz0_1 (AllS_one hb0) (by decide)
  have hz0_3 := AllS_add [13, 15, 17, 19, 21, 23] hz0_2 (AllS_one hb0) (by decide)
  have hz0_4 := AllS_add [14, 16, 18, 20, 22, 24] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [15, 17, 19, 21, 23, 25] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [15, 17, 19, 21, 23, 25] _ hz0_5 [14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) present. -/
theorem leaf_302 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [10, 12, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [15, 17, 18, 19, 20, 22] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 30] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [20, 22, 23, 24, 25, 26, 27, 28, 30] _ hz0_2 [1, 3, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [3, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 3 [11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (4,8) present, (3,8) present. -/
theorem leaf_303 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : ¬ Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_8 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [10, 12, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [14, 16, 18, 20, 22] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [17, 19, 21, 22, 23, 24, 25, 26, 28, 30] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  have hz0_3 := AllS_add [20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32] hz0_2 (AllS_pair hw2a hw2b) (by decide)
  refine stepSub 32 [20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32] _ hz0_3 [9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (4,8) present, (3,8) absent. -/
theorem leaf_304 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : ¬ Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_8 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_3_4_6_8 : Reach B [3, 4, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [3, 4, 6, 8] (by decide)
  have hR_4_5_6_8 : Reach B [4, 5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, trivial⟩ [4, 5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [4, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_4_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) present, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (5,8) absent, (4,8) absent. -/
theorem leaf_305 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : ¬ Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_5_8 : Ab B 5 8) (h_4_8 : Ab B 4 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (4, 7), (3, 7), (2, 7), (1, 7), (5, 8), (4, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_4_7, h_3_7, h_2_7, h_1_7, h_5_8, h_4_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_5_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 27 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 22 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 17 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 7 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [10, 12, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [15, 17, 19, 21] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [20, 22, 24, 26, 28] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  refine stepSub 32 [20, 22, 24, 26, 28] _ hz0_2 [9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) present, (3,7) present. -/
theorem leaf_306 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [7, 10, 11, 14] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [10, 13, 14, 17, 18, 21] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [10, 13, 14, 17, 18, 21] _ hz0_1 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 16, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 16 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 8 [1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 9 [1, 2, 3, 4, 5, 6, 7, 10, 13, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 10 [1, 2, 3, 4, 5, 6, 7, 13, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 2 [1, 3, 4, 5, 6, 7, 13, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 3 [1, 4, 5, 6, 7, 13, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 4 [1, 5, 6, 7, 13, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 5 [1, 6, 7, 13, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 6 [1, 7, 13, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 7 [1, 13, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [13, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 13 [17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 17 [20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 20 [21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 21 [23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 23 [24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 24 [25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 25 [26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 26 [27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 27 [28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 28 [29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 29 [30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 30 [31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 31 [32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 32 [] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) present, (3,7) absent, (2,7) present. -/
theorem leaf_307 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (3, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_3_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 11, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [10, 13, 15, 16, 18, 21] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [11, 14, 16, 17, 19, 22] hz0_1 (AllS_one hb0) (by decide)
  refine stepSub 32 [11, 14, 16, 17, 19, 22] _ hz0_2 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 7 [1, 2, 3, 4, 5, 6, 8, 9, 11, 14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 9 [1, 2, 3, 4, 5, 6, 8, 11, 14, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  have hz1_0 := AllS_add [4, 9, 14] (AllS_pair hw1a hw1b) (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [4, 9, 14] _ hz1_0 [10, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) present, (3,7) absent, (2,7) absent, (1,7) present, (6,8) present. -/
theorem leaf_308 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_6_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [5, 8, 11, 14] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [11, 13, 14, 16, 17, 19, 20, 22] hz0_0 (AllS_pair hw2a hw2b) (by decide)
  have hz0_2 := AllS_add [17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  have hz0_3 := AllS_add [18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_2 (AllS_one hb0) (by decide)
  have hz0_4 := AllS_add [19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_3 (AllS_one hb0) (by decide)
  have hz0_5 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_5 [11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) present, (3,7) absent, (2,7) absent, (1,7) present, (6,8) absent, (4,8) present. -/
theorem leaf_309 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : ¬ Ab B 4 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_6_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 29 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 26 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 23 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 20 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 17 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 14 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 11 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 11, 12, 15] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz0_1 := AllS_add [12, 15, 16, 19, 20, 23] hz0_0 (AllS_pair hw2a hw2b) (by decide)
  have hz0_2 := AllS_add [13, 16, 17, 20, 21, 24] hz0_1 (AllS_one hb0) (by decide)
  have hz0_3 := AllS_add [14, 17, 18, 21, 22, 25] hz0_2 (AllS_one hb0) (by decide)
  have hz0_4 := AllS_add [15, 18, 19, 22, 23, 26] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [15, 18, 19, 22, 23, 26] _ hz0_4 [12, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) present, (3,7) absent, (2,7) absent, (1,7) present, (6,8) absent, (4,8) absent, (3,8) present. -/
theorem leaf_310 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (6, 8), (4, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_6_8, h_4_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw1a hw1b) (AllS_pair hw2a hw2b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) present, (3,7) absent, (2,7) absent, (1,7) present, (6,8) absent, (4,8) absent, (3,8) absent. -/
theorem leaf_311 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (6, 8), (4, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_6_8, h_4_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  have hR_3_6 : Reach B [3, 6] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [3, 6] (by decide)
  have hR_4_6 : Reach B [4, 6] := stepI hC hU hH [H8, [3, 6]] ⟨hH, hR_3_6, trivial⟩ [4, 6] (by decide)
  have hR_5_6 : Reach B [5, 6] := stepI hC hU hH [H8, [3, 6], [4, 6]] ⟨hH, hR_3_6, hR_4_6, trivial⟩ [5, 6] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, trivial⟩ [8] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, trivial⟩ [1] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3], [4]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3], [4], [5]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) present, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) present. -/
theorem leaf_312 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 11, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [14, 16, 17, 19, 20, 22] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 30] hz0_1 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [20, 22, 23, 24, 25, 26, 27, 28, 30] _ hz0_2 [1, 3, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [3, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 3 [11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) present, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (4,8) present. -/
theorem leaf_313 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : ¬ Ab B 4 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (1, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_1_7, h_6_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 29 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 26 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 23 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 20 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 17 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 14 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 11 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 11, 12, 15] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [12, 15, 16, 19, 20, 23] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [13, 16, 17, 20, 21, 24] hz0_1 (AllS_one hb0) (by decide)
  have hz0_3 := AllS_add [14, 17, 18, 21, 22, 25] hz0_2 (AllS_one hb0) (by decide)
  have hz0_4 := AllS_add [15, 18, 19, 22, 23, 26] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [15, 18, 19, 22, 23, 26] _ hz0_4 [12, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) present, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (4,8) absent, (3,8) present. -/
theorem leaf_314 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (1, 7), (6, 8), (4, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_1_7, h_6_8, h_4_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_3_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 29 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 26 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 23 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 20 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 17 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 14 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 11 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [6, 11, 16] (AllS_pair hw1a hw1b) (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [6, 11, 16] _ hz0_0 [2, 19, 22, 24, 25, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 2 [19, 22, 24, 25, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 19 [22, 24, 25, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 22 [24, 25, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 24 [25, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 25 [27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 27 [28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 28 [29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 29 [30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 30 [31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 31 [32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 32 [] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) present, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) absent, (4,8) absent, (3,8) absent. -/
theorem leaf_315 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : ¬ Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) (h_4_8 : Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (3, 7), (2, 7), (1, 7), (6, 8), (4, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_3_7, h_2_7, h_1_7, h_6_8, h_4_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_4_7 Ms
  have hR_3_6 : Reach B [3, 6] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [3, 6] (by decide)
  have hR_4_6 : Reach B [4, 6] := stepI hC hU hH [H8, [3, 6]] ⟨hH, hR_3_6, trivial⟩ [4, 6] (by decide)
  have hR_5_6 : Reach B [5, 6] := stepI hC hU hH [H8, [3, 6], [4, 6]] ⟨hH, hR_3_6, hR_4_6, trivial⟩ [5, 6] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, trivial⟩ [8] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, trivial⟩ [1] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3], [4]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [3, 6], [4, 6], [5, 6], [7], [8], [1], [2], [3], [4], [5]] ⟨hH, hR_3_6, hR_4_6, hR_5_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) present, (2,7) present. -/
theorem leaf_316 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_2_7 Ms
  have hz_0 := AllS_add [5, 9, 10, 14] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) present, (6,8) present, (5,8) present. -/
theorem leaf_317 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_6_8 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [9, 11, 13, 15] (AllS_pair hw0a hw0b) (AllS_pair hw2a hw2b) (by decide)
  have hz0_1 := AllS_add [15, 17, 19, 21, 23] hz0_0 (AllS_pair hw2a hw2b) (by decide)
  have hz0_2 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_1 (AllS_pair hw3a hw3b) (by decide)
  have hz0_3 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_2 (AllS_one hb0) (by decide)
  have hz0_4 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_4 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) present, (6,8) present, (5,8) absent, (3,8) present. -/
theorem leaf_318 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_6_8 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw1a hw1b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) present, (6,8) present, (5,8) absent, (3,8) absent. -/
theorem leaf_319 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_6_8 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_2_5_6_8 : Reach B [2, 5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [2, 5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) present, (6,8) absent. -/
theorem leaf_320 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (2, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_2_7, h_6_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 29 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 26 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 23 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 20 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 17 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 14 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 11 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 8 [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 10 [1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 4 [1, 2, 3, 5, 6, 7, 9, 12, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 12 [1, 2, 3, 5, 6, 7, 9, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 5 [1, 2, 3, 6, 7, 9, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 6 [1, 2, 3, 7, 9, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 7 [1, 2, 3, 9, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 18 [1, 2, 3, 9, 13, 16, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 13 [1, 2, 3, 9, 16, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 9 [1, 2, 3, 16, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [2, 3, 16, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 2 [3, 16, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 3 [16, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 16 [19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 19 [21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 21 [22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 22 [24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 24 [25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 25 [27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 27 [28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 28 [30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 30 [31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 31 [] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) absent, (6,8) present, (5,8) present. -/
theorem leaf_321 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [9, 11, 13, 15] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [15, 17, 19, 21, 23] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  have hz0_2 := AllS_add [20, 22, 23, 24, 25, 26, 27, 28, 29, 31] hz0_1 (AllS_pair hw2a hw2b) (by decide)
  have hz0_3 := AllS_add [21, 23, 24, 25, 26, 27, 28, 29, 30, 32] hz0_2 (AllS_one hb0) (by decide)
  have hz0_4 := AllS_add [22, 24, 25, 26, 27, 28, 29, 30, 31] hz0_3 (AllS_one hb0) (by decide)
  refine stepSub 32 [22, 24, 25, 26, 27, 28, 29, 30, 31] _ hz0_4 [9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) absent, (6,8) present, (5,8) absent, (3,8) present. -/
theorem leaf_322 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : Ab B 5 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 28 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 24 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 20 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 16 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [12, 14, 16] (AllS_pair hw1a hw1b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [15, 17, 19, 20, 22, 24] hz0_0 (AllS_pair hw2a hw2b) (by decide)
  refine stepSub 32 [15, 17, 19, 20, 22, 24] _ hz0_1 [14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) absent, (6,8) present, (5,8) absent, (3,8) absent. -/
theorem leaf_323 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : Ab B 5 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_2_5_6_8 : Reach B [2, 5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [2, 5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [2, 5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_2_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) present, (2,7) absent, (1,7) absent, (6,8) absent. -/
theorem leaf_324 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : ¬ Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (2, 7), (1, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_2_7, h_1_7, h_6_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_3_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 29 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 26 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 23 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 20 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 17 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 14 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 11 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 7 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 8 [1, 2, 3, 4, 5, 6, 9, 10, 12, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 10 [1, 2, 3, 4, 5, 6, 9, 12, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 3 [1, 2, 4, 5, 6, 9, 12, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 4 [1, 2, 5, 6, 9, 12, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 12 [1, 2, 5, 6, 9, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 5 [1, 2, 6, 9, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 6 [1, 2, 9, 13, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 18 [1, 2, 9, 13, 16, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 4 13 [1, 2, 9, 16, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 9 [1, 2, 16, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [2, 16, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 2 [16, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 16 [19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 19 [21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 21 [22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 22 [24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 24 [25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 25 [27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 27 [28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 28 [30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 30 [31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 8 31 [] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) absent, (2,7) present, (1,7) present. -/
theorem leaf_325 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (3, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_3_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_1_7 Ms
  have hz_0 := AllS_add [3, 8, 9, 14] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz := hz_0
  exact (hU 8 9 (by decide) _ (by omega) (hz 8 (by decide)) (hz 9 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) absent, (2,7) present, (1,7) absent, (6,8) present. -/
theorem leaf_326 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (3, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_3_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [8, 10, 13, 15] (AllS_pair hw0a hw0b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [14, 16, 18, 19, 21, 23] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [14, 16, 18, 19, 21, 23] _ hz0_1 [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 6 [1, 2, 3, 4, 5, 7, 8, 10, 12, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 8 [1, 2, 3, 4, 5, 7, 10, 12, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 1 [2, 3, 4, 5, 7, 10, 12, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 10 [2, 3, 4, 5, 7, 12, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 2 [3, 4, 5, 7, 12, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 1 3 [4, 5, 7, 12, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 2 4 [5, 7, 12, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepR 32 hC hU H8 hH 3 5 [7, 12, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  refine stepSub 32 [6, 8] _ (AllS_pair hw1a hw1b) [9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) absent, (2,7) present, (1,7) absent, (6,8) absent. -/
theorem leaf_327 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : ¬ Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (3, 7), (1, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_3_7, h_1_7, h_6_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_2_7 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 29 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 26 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 23 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 20 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 17 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 14 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 6 11 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31] (by decide) ?_
  have hz0_0 := AllS_add [4, 9, 14] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [6, 11, 16, 21] hz0_0 (AllS_pair hw0a hw0b) (by decide)
  have hz0_2 := AllS_add [8, 13, 18, 23, 28] hz0_1 (AllS_pair hw0a hw0b) (by decide)
  have hz0_3 := AllS_add [10, 15, 20, 25, 30] hz0_2 (AllS_pair hw0a hw0b) (by decide)
  have hz0_4 := AllS_add [12, 17, 22, 27, 32] hz0_3 (AllS_pair hw0a hw0b) (by decide)
  have hz0_5 := AllS_add [13, 18, 23, 28] hz0_4 (AllS_one hb0) (by decide)
  refine stepSub 32 [13, 18, 23, 28] _ hz0_5 [12, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) present, (5,8) present. -/
theorem leaf_328 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (3, 7), (2, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_3_7, h_2_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 30 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 28 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 26 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 24 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 29, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 22 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27, 29, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 20 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 27, 29, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 18 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 25, 27, 29, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 16 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 14 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] (by decide) ?_
  have hz0_0 := AllS_add [12, 14, 16] (AllS_pair hw1a hw1b) (AllS_pair hw1a hw1b) (by decide)
  have hz0_1 := AllS_add [17, 19, 20, 21, 22, 24] hz0_0 (AllS_pair hw2a hw2b) (by decide)
  refine stepSub 32 [17, 19, 20, 21, 22, 24] _ hz0_1 [14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) present, (5,8) absent, (4,8) present, (3,8) present. -/
theorem leaf_329 {B : Nat → Prop} (hC : Ctx B) (_hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : Ab B 5 8) (h_4_8 : ¬ Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (3, 7), (2, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_3_7, h_2_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_8 Ms
  obtain ⟨w3, hw3m, hw3a, hw3b⟩ := pres_wit h_3_8 Ms
  have hz_0 := AllS_add [4, 9, 10, 15] (AllS_pair hw0a hw0b) (AllS_pair hw3a hw3b) (by decide)
  have hz := hz_0
  exact (hU 9 10 (by decide) _ (by omega) (hz 9 (by decide)) (hz 10 (by decide))).elim

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) present, (5,8) absent, (4,8) present, (3,8) absent. -/
theorem leaf_330 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : Ab B 5 8) (h_4_8 : ¬ Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (3, 7), (2, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_3_7, h_2_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_4_8 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_3_4_6_8 : Reach B [3, 4, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [3, 4, 6, 8] (by decide)
  have hR_5_6_8 : Reach B [5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, trivial⟩ [5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) present, (5,8) absent, (4,8) absent. -/
theorem leaf_331 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : Ab B 5 8) (h_4_8 : Ab B 4 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (3, 7), (2, 7), (5, 8), (4, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_3_7, h_2_7, h_5_8, h_4_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_7 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_6_8 Ms
  have hR_4 : Reach B [4] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [4]] ⟨hH, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [4], [5]] ⟨hH, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [4], [5], [6]] ⟨hH, hR_4, hR_5, hR_6, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [4], [5], [6], [7]] ⟨hH, hR_4, hR_5, hR_6, hR_7, trivial⟩ [8] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [4], [5], [6], [7], [8]] ⟨hH, hR_4, hR_5, hR_6, hR_7, hR_8, trivial⟩ [1] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [4], [5], [6], [7], [8], [1]] ⟨hH, hR_4, hR_5, hR_6, hR_7, hR_8, hR_1, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [4], [5], [6], [7], [8], [1], [2]] ⟨hH, hR_4, hR_5, hR_6, hR_7, hR_8, hR_1, hR_2, trivial⟩ [3] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 31 [] (by decide) ?_
  exact bad_close 32 [4] hR_4 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) present, (6,8) absent. -/
theorem leaf_332 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : ¬ Ab B 1 7) (h_6_8 : Ab B 6 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (3, 7), (2, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_3_7, h_2_7, h_6_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_1_7 Ms
  have hR_6 : Reach B [6] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [6] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [6]] ⟨hH, hR_6, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [6], [7]] ⟨hH, hR_6, hR_7, trivial⟩ [8] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [6], [7], [8]] ⟨hH, hR_6, hR_7, hR_8, trivial⟩ [1] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [6], [7], [8], [1]] ⟨hH, hR_6, hR_7, hR_8, hR_1, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [6], [7], [8], [1], [2]] ⟨hH, hR_6, hR_7, hR_8, hR_1, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [6], [7], [8], [1], [2], [3]] ⟨hH, hR_6, hR_7, hR_8, hR_1, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [6], [7], [8], [1], [2], [3], [4]] ⟨hH, hR_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [1] hR_1 1 31 [] (by decide) ?_
  exact bad_close 32 [6] hR_6 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) present, (5,8) present. -/
theorem leaf_333 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : ¬ Ab B 5 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (3, 7), (2, 7), (1, 7)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_3_7, h_2_7, h_1_7, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_6_8 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_5_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 30 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 28 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 26 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 24 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 29, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 22 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27, 29, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 20 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 27, 29, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 18 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 25, 27, 29, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 16 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 14 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] (by decide) ?_
  have hz0_0 := AllS_add [12, 14, 16] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [17, 19, 20, 21, 22, 24] hz0_0 (AllS_pair hw1a hw1b) (by decide)
  refine stepSub 32 [17, 19, 20, 21, 22, 24] _ hz0_1 [14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) present, (5,8) absent, (4,8) present, (3,8) present. -/
theorem leaf_334 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : Ab B 5 8) (h_4_8 : ¬ Ab B 4 8) (h_3_8 : ¬ Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (3, 7), (2, 7), (1, 7), (5, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_3_7, h_2_7, h_1_7, h_5_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_6_8 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_8 Ms
  obtain ⟨w2, hw2m, hw2a, hw2b⟩ := pres_wit h_3_8 Ms
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 28 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 24 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 20 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 16 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 14 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 5 10 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 18 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 22 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 26, 27, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 26 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU H8 hH 7 30 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] (by decide) ?_
  have hz0_0 := AllS_add [12, 14, 16] (AllS_pair hw0a hw0b) (AllS_pair hw0a hw0b) (by decide)
  have hz0_1 := AllS_add [15, 17, 19, 20, 22, 24] hz0_0 (AllS_pair hw2a hw2b) (by decide)
  refine stepSub 32 [15, 17, 19, 20, 22, 24] _ hz0_1 [14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide) ?_
  exact bad_close 32 H8 hH _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) present, (5,8) absent, (4,8) present, (3,8) absent. -/
theorem leaf_335 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : Ab B 5 8) (h_4_8 : ¬ Ab B 4 8) (h_3_8 : Ab B 3 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (3, 7), (2, 7), (1, 7), (5, 8), (3, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_3_7, h_2_7, h_1_7, h_5_8, h_3_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_6_8 Ms
  obtain ⟨w1, hw1m, hw1a, hw1b⟩ := pres_wit h_4_8 Ms
  have hR_2_4_6_8 : Reach B [2, 4, 6, 8] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [2, 4, 6, 8] (by decide)
  have hR_3_4_6_8 : Reach B [3, 4, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8]] ⟨hH, hR_2_4_6_8, trivial⟩ [3, 4, 6, 8] (by decide)
  have hR_5_6_8 : Reach B [5, 6, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, trivial⟩ [5, 6, 8] (by decide)
  have hR_7_8 : Reach B [7, 8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, trivial⟩ [7, 8] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8], [7, 8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, hR_7_8, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8], [7, 8], [7]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, hR_7_8, hR_7, trivial⟩ [8] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8], [7, 8], [7], [8]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, hR_7_8, hR_7, hR_8, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8], [7, 8], [7], [8], [2]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, hR_7_8, hR_7, hR_8, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8], [7, 8], [7], [8], [2], [3]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8], [7, 8], [7], [8], [2], [3], [4]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [2, 4, 6, 8], [3, 4, 6, 8], [5, 6, 8], [7, 8], [7], [8], [2], [3], [4], [5], [6]] ⟨hH, hR_2_4_6_8, hR_3_4_6_8, hR_5_6_8, hR_7_8, hR_7, hR_8, hR_2, hR_3, hR_4, hR_5, hR_6, trivial⟩ [1] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [8] hR_8 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [7] hR_7 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [2] hR_2 1 31 [] (by decide) ?_
  exact bad_close 32 [7] hR_7 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) present, (5,8) absent, (4,8) absent. -/
theorem leaf_336 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : ¬ Ab B 6 8) (h_5_8 : Ab B 5 8) (h_4_8 : Ab B 4 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (3, 7), (2, 7), (1, 7), (5, 8), (4, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_3_7, h_2_7, h_1_7, h_5_8, h_4_8, trivial⟩
  obtain ⟨w0, hw0m, hw0a, hw0b⟩ := pres_wit h_6_8 Ms
  have hR_4 : Reach B [4] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [4]] ⟨hH, hR_4, trivial⟩ [5] (by decide)
  have hR_6 : Reach B [6] := stepI hC hU hH [H8, [4], [5]] ⟨hH, hR_4, hR_5, trivial⟩ [6] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [4], [5], [6]] ⟨hH, hR_4, hR_5, hR_6, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [4], [5], [6], [7]] ⟨hH, hR_4, hR_5, hR_6, hR_7, trivial⟩ [8] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [4], [5], [6], [7], [8]] ⟨hH, hR_4, hR_5, hR_6, hR_7, hR_8, trivial⟩ [1] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [4], [5], [6], [7], [8], [1]] ⟨hH, hR_4, hR_5, hR_6, hR_7, hR_8, hR_1, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [4], [5], [6], [7], [8], [1], [2]] ⟨hH, hR_4, hR_5, hR_6, hR_7, hR_8, hR_1, hR_2, trivial⟩ [3] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [4] hR_4 1 31 [] (by decide) ?_
  exact bad_close 32 [4] hR_4 _ (by decide)

/-- Case: first echo ≥ 10, (1,3) absent, (2,4) absent, (1,4) absent, (3,5) absent, (2,5) absent, (1,5) absent, (4,6) absent, (3,6) absent, (2,6) absent, (1,6) absent, (5,7) absent, (4,7) absent, (3,7) absent, (2,7) absent, (1,7) absent, (6,8) absent. -/
theorem leaf_337 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) (h_4_7 : Ab B 4 7) (h_3_7 : Ab B 3 7) (h_2_7 : Ab B 2 7) (h_1_7 : Ab B 1 7) (h_6_8 : Ab B 6 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨b0, hb0, _⟩ := hC.2 0
  obtain ⟨Ms, hU⟩ := unif_of_all hb0 [(9, 10), (1, 3), (2, 4), (1, 4), (3, 5), (2, 5), (1, 5), (4, 6), (3, 6), (2, 6), (1, 6), (5, 7), (4, 7), (3, 7), (2, 7), (1, 7), (6, 8)] ⟨h_9_10, h_1_3, h_2_4, h_1_4, h_3_5, h_2_5, h_1_5, h_4_6, h_3_6, h_2_6, h_1_6, h_5_7, h_4_7, h_3_7, h_2_7, h_1_7, h_6_8, trivial⟩
  have hR_6 : Reach B [6] := stepI hC hU hH [H8] ⟨hH, trivial⟩ [6] (by decide)
  have hR_7 : Reach B [7] := stepI hC hU hH [H8, [6]] ⟨hH, hR_6, trivial⟩ [7] (by decide)
  have hR_8 : Reach B [8] := stepI hC hU hH [H8, [6], [7]] ⟨hH, hR_6, hR_7, trivial⟩ [8] (by decide)
  have hR_1 : Reach B [1] := stepI hC hU hH [H8, [6], [7], [8]] ⟨hH, hR_6, hR_7, hR_8, trivial⟩ [1] (by decide)
  have hR_2 : Reach B [2] := stepI hC hU hH [H8, [6], [7], [8], [1]] ⟨hH, hR_6, hR_7, hR_8, hR_1, trivial⟩ [2] (by decide)
  have hR_3 : Reach B [3] := stepI hC hU hH [H8, [6], [7], [8], [1], [2]] ⟨hH, hR_6, hR_7, hR_8, hR_1, hR_2, trivial⟩ [3] (by decide)
  have hR_4 : Reach B [4] := stepI hC hU hH [H8, [6], [7], [8], [1], [2], [3]] ⟨hH, hR_6, hR_7, hR_8, hR_1, hR_2, hR_3, trivial⟩ [4] (by decide)
  have hR_5 : Reach B [5] := stepI hC hU hH [H8, [6], [7], [8], [1], [2], [3], [4]] ⟨hH, hR_6, hR_7, hR_8, hR_1, hR_2, hR_3, hR_4, trivial⟩ [5] (by decide)
  refine bad_final 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 1 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 3 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 4 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 5 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 6 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 7 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 8 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 9 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 10 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 11 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 12 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 13 [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 14 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 15 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 16 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 17 [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 18 [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 19 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 20 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 21 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 22 [23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 23 [24, 25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 24 [25, 26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 25 [26, 27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 26 [27, 28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 27 [28, 29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 28 [29, 30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 29 [30, 31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 30 [31] (by decide) ?_
  refine stepR 32 hC hU [6] hR_6 1 31 [] (by decide) ?_
  exact bad_close 32 [6] hR_6 _ (by decide)

theorem node_0 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_2_3 : ¬ Ab B 2 3) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  exact leaf_0 hC hH h_2_3

theorem node_1 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_2_3 : Ab B 2 3) (h_3_4 : ¬ Ab B 3 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  exact leaf_1 hC hH h_2_3 h_3_4

theorem node_2 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_3_4 : Ab B 3 4) (h_4_5 : ¬ Ab B 4 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  exact leaf_2 hC hH h_3_4 h_4_5

theorem node_3 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_4_5 : Ab B 4 5) (h_5_6 : ¬ Ab B 5 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_1_3 : Ab B 1 3
  · -- (1,3) absent
    by_cases h_2_4 : Ab B 2 4
    · -- (2,4) absent
      exact leaf_5 hC hH h_4_5 h_5_6 h_1_3 h_2_4
    · -- (2,4) present
      exact leaf_4 hC hH h_4_5 h_5_6 h_1_3 h_2_4
  · -- (1,3) present
    exact leaf_3 hC hH h_4_5 h_5_6 h_1_3

theorem node_4 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_5_6 : Ab B 5 6) (h_6_7 : ¬ Ab B 6 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_1_3 : Ab B 1 3
  · -- (1,3) absent
    by_cases h_2_4 : Ab B 2 4
    · -- (2,4) absent
      by_cases h_1_4 : Ab B 1 4
      · -- (1,4) absent
        by_cases h_3_5 : Ab B 3 5
        · -- (3,5) absent
          exact leaf_10 hC hH h_5_6 h_6_7 h_1_3 h_2_4 h_1_4 h_3_5
        · -- (3,5) present
          exact leaf_9 hC hH h_5_6 h_6_7 h_1_3 h_2_4 h_1_4 h_3_5
      · -- (1,4) present
        exact leaf_8 hC hH h_5_6 h_6_7 h_1_3 h_2_4 h_1_4
    · -- (2,4) present
      exact leaf_7 hC hH h_5_6 h_6_7 h_1_3 h_2_4
  · -- (1,3) present
    exact leaf_6 hC hH h_5_6 h_6_7 h_1_3

theorem node_5 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_6_7 : Ab B 6 7) (h_7_8 : ¬ Ab B 7 8) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_1_3 : Ab B 1 3
  · -- (1,3) absent
    by_cases h_2_4 : Ab B 2 4
    · -- (2,4) absent
      by_cases h_1_4 : Ab B 1 4
      · -- (1,4) absent
        by_cases h_3_5 : Ab B 3 5
        · -- (3,5) absent
          by_cases h_2_5 : Ab B 2 5
          · -- (2,5) absent
            exact leaf_16 hC hH h_6_7 h_7_8 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5
          · -- (2,5) present
            exact leaf_15 hC hH h_6_7 h_7_8 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5
        · -- (3,5) present
          exact leaf_14 hC hH h_6_7 h_7_8 h_1_3 h_2_4 h_1_4 h_3_5
      · -- (1,4) present
        exact leaf_13 hC hH h_6_7 h_7_8 h_1_3 h_2_4 h_1_4
    · -- (2,4) present
      exact leaf_12 hC hH h_6_7 h_7_8 h_1_3 h_2_4
  · -- (1,3) present
    exact leaf_11 hC hH h_6_7 h_7_8 h_1_3

theorem node_6 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_7_8 : Ab B 7 8) (h_8_9 : ¬ Ab B 8 9) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_1_3 : Ab B 1 3
  · -- (1,3) absent
    by_cases h_2_4 : Ab B 2 4
    · -- (2,4) absent
      by_cases h_1_4 : Ab B 1 4
      · -- (1,4) absent
        by_cases h_3_5 : Ab B 3 5
        · -- (3,5) absent
          by_cases h_2_5 : Ab B 2 5
          · -- (2,5) absent
            by_cases h_1_5 : Ab B 1 5
            · -- (1,5) absent
              by_cases h_4_6 : Ab B 4 6
              · -- (4,6) absent
                by_cases h_3_6 : Ab B 3 6
                · -- (3,6) absent
                  exact leaf_27 hC hH h_7_8 h_8_9 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6
                · -- (3,6) present
                  exact leaf_26 hC hH h_7_8 h_8_9 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6
              · -- (4,6) present
                exact leaf_25 hC hH h_7_8 h_8_9 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6
            · -- (1,5) present
              by_cases h_4_6 : Ab B 4 6
              · -- (4,6) absent
                by_cases h_3_6 : Ab B 3 6
                · -- (3,6) absent
                  exact leaf_24 hC hH h_7_8 h_8_9 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6
                · -- (3,6) present
                  exact leaf_23 hC hH h_7_8 h_8_9 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6
              · -- (4,6) present
                exact leaf_22 hC hH h_7_8 h_8_9 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6
          · -- (2,5) present
            exact leaf_21 hC hH h_7_8 h_8_9 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5
        · -- (3,5) present
          exact leaf_20 hC hH h_7_8 h_8_9 h_1_3 h_2_4 h_1_4 h_3_5
      · -- (1,4) present
        exact leaf_19 hC hH h_7_8 h_8_9 h_1_3 h_2_4 h_1_4
    · -- (2,4) present
      exact leaf_18 hC hH h_7_8 h_8_9 h_1_3 h_2_4
  · -- (1,3) present
    exact leaf_17 hC hH h_7_8 h_8_9 h_1_3

theorem node_7 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_8_9 : Ab B 8 9) (h_9_10 : ¬ Ab B 9 10) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_1_3 : Ab B 1 3
  · -- (1,3) absent
    by_cases h_2_4 : Ab B 2 4
    · -- (2,4) absent
      by_cases h_1_4 : Ab B 1 4
      · -- (1,4) absent
        by_cases h_3_5 : Ab B 3 5
        · -- (3,5) absent
          by_cases h_2_5 : Ab B 2 5
          · -- (2,5) absent
            by_cases h_1_5 : Ab B 1 5
            · -- (1,5) absent
              by_cases h_4_6 : Ab B 4 6
              · -- (4,6) absent
                by_cases h_3_6 : Ab B 3 6
                · -- (3,6) absent
                  by_cases h_2_6 : Ab B 2 6
                  · -- (2,6) absent
                    exact leaf_47 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6
                  · -- (2,6) present
                    by_cases h_1_6 : Ab B 1 6
                    · -- (1,6) absent
                      by_cases h_5_7 : Ab B 5 7
                      · -- (5,7) absent
                        by_cases h_4_7 : Ab B 4 7
                        · -- (4,7) absent
                          by_cases h_2_7 : Ab B 2 7
                          · -- (2,7) absent
                            exact leaf_46 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7
                          · -- (2,7) present
                            exact leaf_45 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7
                        · -- (4,7) present
                          exact leaf_44 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7
                      · -- (5,7) present
                        exact leaf_43 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7
                    · -- (1,6) present
                      exact leaf_42 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6
                · -- (3,6) present
                  exact leaf_41 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6
              · -- (4,6) present
                exact leaf_40 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6
            · -- (1,5) present
              by_cases h_4_6 : Ab B 4 6
              · -- (4,6) absent
                by_cases h_3_6 : Ab B 3 6
                · -- (3,6) absent
                  by_cases h_1_6 : Ab B 1 6
                  · -- (1,6) absent
                    by_cases h_5_7 : Ab B 5 7
                    · -- (5,7) absent
                      by_cases h_4_7 : Ab B 4 7
                      · -- (4,7) absent
                        by_cases h_2_7 : Ab B 2 7
                        · -- (2,7) absent
                          exact leaf_39 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7
                        · -- (2,7) present
                          exact leaf_38 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7
                      · -- (4,7) present
                        exact leaf_37 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7
                    · -- (5,7) present
                      exact leaf_36 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7
                  · -- (1,6) present
                    exact leaf_35 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6
                · -- (3,6) present
                  exact leaf_34 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6
              · -- (4,6) present
                exact leaf_33 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6
          · -- (2,5) present
            exact leaf_32 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5
        · -- (3,5) present
          exact leaf_31 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4 h_3_5
      · -- (1,4) present
        exact leaf_30 hC hH h_8_9 h_9_10 h_1_3 h_2_4 h_1_4
    · -- (2,4) present
      exact leaf_29 hC hH h_8_9 h_9_10 h_1_3 h_2_4
  · -- (1,3) present
    exact leaf_28 hC hH h_8_9 h_9_10 h_1_3

theorem node_19 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) (h_5_7 : Ab B 5 7) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_4_7 : Ab B 4 7
  · -- (4,7) absent
    by_cases h_3_7 : Ab B 3 7
    · -- (3,7) absent
      by_cases h_2_7 : Ab B 2 7
      · -- (2,7) absent
        by_cases h_1_7 : Ab B 1 7
        · -- (1,7) absent
          by_cases h_6_8 : Ab B 6 8
          · -- (6,8) absent
            exact leaf_337 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8
          · -- (6,8) present
            by_cases h_5_8 : Ab B 5 8
            · -- (5,8) absent
              by_cases h_4_8 : Ab B 4 8
              · -- (4,8) absent
                exact leaf_336 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_5_8 h_4_8
              · -- (4,8) present
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_335 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_5_8 h_4_8 h_3_8
                · -- (3,8) present
                  exact leaf_334 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_5_8 h_4_8 h_3_8
            · -- (5,8) present
              exact leaf_333 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_5_8
        · -- (1,7) present
          by_cases h_6_8 : Ab B 6 8
          · -- (6,8) absent
            exact leaf_332 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8
          · -- (6,8) present
            by_cases h_5_8 : Ab B 5 8
            · -- (5,8) absent
              by_cases h_4_8 : Ab B 4 8
              · -- (4,8) absent
                exact leaf_331 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_5_8 h_4_8
              · -- (4,8) present
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_330 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_5_8 h_4_8 h_3_8
                · -- (3,8) present
                  exact leaf_329 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_5_8 h_4_8 h_3_8
            · -- (5,8) present
              exact leaf_328 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_5_8
      · -- (2,7) present
        by_cases h_1_7 : Ab B 1 7
        · -- (1,7) absent
          by_cases h_6_8 : Ab B 6 8
          · -- (6,8) absent
            exact leaf_327 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8
          · -- (6,8) present
            exact leaf_326 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8
        · -- (1,7) present
          exact leaf_325 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7
    · -- (3,7) present
      by_cases h_2_7 : Ab B 2 7
      · -- (2,7) absent
        by_cases h_1_7 : Ab B 1 7
        · -- (1,7) absent
          by_cases h_6_8 : Ab B 6 8
          · -- (6,8) absent
            exact leaf_324 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8
          · -- (6,8) present
            by_cases h_5_8 : Ab B 5 8
            · -- (5,8) absent
              by_cases h_3_8 : Ab B 3 8
              · -- (3,8) absent
                exact leaf_323 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_5_8 h_3_8
              · -- (3,8) present
                exact leaf_322 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_5_8 h_3_8
            · -- (5,8) present
              exact leaf_321 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_5_8
        · -- (1,7) present
          by_cases h_6_8 : Ab B 6 8
          · -- (6,8) absent
            exact leaf_320 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8
          · -- (6,8) present
            by_cases h_5_8 : Ab B 5 8
            · -- (5,8) absent
              by_cases h_3_8 : Ab B 3 8
              · -- (3,8) absent
                exact leaf_319 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_5_8 h_3_8
              · -- (3,8) present
                exact leaf_318 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_5_8 h_3_8
            · -- (5,8) present
              exact leaf_317 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_5_8
      · -- (2,7) present
        exact leaf_316 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7
  · -- (4,7) present
    by_cases h_3_7 : Ab B 3 7
    · -- (3,7) absent
      by_cases h_2_7 : Ab B 2 7
      · -- (2,7) absent
        by_cases h_1_7 : Ab B 1 7
        · -- (1,7) absent
          by_cases h_6_8 : Ab B 6 8
          · -- (6,8) absent
            by_cases h_4_8 : Ab B 4 8
            · -- (4,8) absent
              by_cases h_3_8 : Ab B 3 8
              · -- (3,8) absent
                exact leaf_315 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8 h_3_8
              · -- (3,8) present
                exact leaf_314 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8 h_3_8
            · -- (4,8) present
              exact leaf_313 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8
          · -- (6,8) present
            exact leaf_312 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8
        · -- (1,7) present
          by_cases h_6_8 : Ab B 6 8
          · -- (6,8) absent
            by_cases h_4_8 : Ab B 4 8
            · -- (4,8) absent
              by_cases h_3_8 : Ab B 3 8
              · -- (3,8) absent
                exact leaf_311 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8 h_3_8
              · -- (3,8) present
                exact leaf_310 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8 h_3_8
            · -- (4,8) present
              exact leaf_309 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8
          · -- (6,8) present
            exact leaf_308 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_6_8
      · -- (2,7) present
        exact leaf_307 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7
    · -- (3,7) present
      exact leaf_306 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7

theorem node_18 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) (h_1_6 : Ab B 1 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_5_7 : Ab B 5 7
  · -- (5,7) absent
    exact node_19 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7
  · -- (5,7) present
    by_cases h_4_7 : Ab B 4 7
    · -- (4,7) absent
      by_cases h_3_7 : Ab B 3 7
      · -- (3,7) absent
        by_cases h_2_7 : Ab B 2 7
        · -- (2,7) absent
          by_cases h_1_7 : Ab B 1 7
          · -- (1,7) absent
            by_cases h_5_8 : Ab B 5 8
            · -- (5,8) absent
              by_cases h_4_8 : Ab B 4 8
              · -- (4,8) absent
                exact leaf_305 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8
              · -- (4,8) present
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_304 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
                · -- (3,8) present
                  exact leaf_303 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
            · -- (5,8) present
              exact leaf_302 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
          · -- (1,7) present
            by_cases h_5_8 : Ab B 5 8
            · -- (5,8) absent
              by_cases h_4_8 : Ab B 4 8
              · -- (4,8) absent
                exact leaf_301 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8
              · -- (4,8) present
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_300 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
                · -- (3,8) present
                  exact leaf_299 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
            · -- (5,8) present
              exact leaf_298 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
        · -- (2,7) present
          by_cases h_1_7 : Ab B 1 7
          · -- (1,7) absent
            by_cases h_5_8 : Ab B 5 8
            · -- (5,8) absent
              exact leaf_297 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
            · -- (5,8) present
              exact leaf_296 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
          · -- (1,7) present
            exact leaf_295 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7
      · -- (3,7) present
        by_cases h_2_7 : Ab B 2 7
        · -- (2,7) absent
          by_cases h_1_7 : Ab B 1 7
          · -- (1,7) absent
            by_cases h_5_8 : Ab B 5 8
            · -- (5,8) absent
              by_cases h_3_8 : Ab B 3 8
              · -- (3,8) absent
                exact leaf_294 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (3,8) present
                exact leaf_293 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
            · -- (5,8) present
              exact leaf_292 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
          · -- (1,7) present
            by_cases h_5_8 : Ab B 5 8
            · -- (5,8) absent
              by_cases h_3_8 : Ab B 3 8
              · -- (3,8) absent
                exact leaf_291 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (3,8) present
                exact leaf_290 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
            · -- (5,8) present
              exact leaf_289 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
        · -- (2,7) present
          exact leaf_288 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_2_7
    · -- (4,7) present
      exact leaf_287 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7

theorem node_17 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) (h_2_6 : Ab B 2 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_1_6 : Ab B 1 6
  · -- (1,6) absent
    exact node_18 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6
  · -- (1,6) present
    by_cases h_5_7 : Ab B 5 7
    · -- (5,7) absent
      by_cases h_4_7 : Ab B 4 7
      · -- (4,7) absent
        by_cases h_3_7 : Ab B 3 7
        · -- (3,7) absent
          by_cases h_1_7 : Ab B 1 7
          · -- (1,7) absent
            by_cases h_6_8 : Ab B 6 8
            · -- (6,8) absent
              exact leaf_286 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_1_7 h_6_8
            · -- (6,8) present
              exact leaf_285 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_1_7 h_6_8
          · -- (1,7) present
            exact leaf_284 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_1_7
        · -- (3,7) present
          exact leaf_283 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7
      · -- (4,7) present
        exact leaf_282 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7
    · -- (5,7) present
      by_cases h_4_7 : Ab B 4 7
      · -- (4,7) absent
        by_cases h_3_7 : Ab B 3 7
        · -- (3,7) absent
          by_cases h_1_7 : Ab B 1 7
          · -- (1,7) absent
            by_cases h_5_8 : Ab B 5 8
            · -- (5,8) absent
              exact leaf_281 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_1_7 h_5_8
            · -- (5,8) present
              exact leaf_280 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_1_7 h_5_8
          · -- (1,7) present
            exact leaf_279 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7 h_1_7
        · -- (3,7) present
          exact leaf_278 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_3_7
      · -- (4,7) present
        exact leaf_277 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7

theorem node_16 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) (h_3_6 : Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_2_6 : Ab B 2 6
  · -- (2,6) absent
    exact node_17 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6
  · -- (2,6) present
    by_cases h_1_6 : Ab B 1 6
    · -- (1,6) absent
      by_cases h_5_7 : Ab B 5 7
      · -- (5,7) absent
        by_cases h_4_7 : Ab B 4 7
        · -- (4,7) absent
          by_cases h_2_7 : Ab B 2 7
          · -- (2,7) absent
            by_cases h_1_7 : Ab B 1 7
            · -- (1,7) absent
              by_cases h_6_8 : Ab B 6 8
              · -- (6,8) absent
                by_cases h_5_8 : Ab B 5 8
                · -- (5,8) absent
                  by_cases h_3_8 : Ab B 3 8
                  · -- (3,8) absent
                    exact leaf_276 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8 h_3_8
                  · -- (3,8) present
                    exact leaf_275 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8 h_3_8
                · -- (5,8) present
                  exact leaf_274 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8
              · -- (6,8) present
                by_cases h_5_8 : Ab B 5 8
                · -- (5,8) absent
                  by_cases h_3_8 : Ab B 3 8
                  · -- (3,8) absent
                    exact leaf_273 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8 h_3_8
                  · -- (3,8) present
                    exact leaf_272 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8 h_3_8
                · -- (5,8) present
                  exact leaf_271 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8
            · -- (1,7) present
              by_cases h_6_8 : Ab B 6 8
              · -- (6,8) absent
                by_cases h_5_8 : Ab B 5 8
                · -- (5,8) absent
                  by_cases h_3_8 : Ab B 3 8
                  · -- (3,8) absent
                    exact leaf_270 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8 h_3_8
                  · -- (3,8) present
                    exact leaf_269 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8 h_3_8
                · -- (5,8) present
                  exact leaf_268 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8
              · -- (6,8) present
                by_cases h_5_8 : Ab B 5 8
                · -- (5,8) absent
                  by_cases h_3_8 : Ab B 3 8
                  · -- (3,8) absent
                    exact leaf_267 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8 h_3_8
                  · -- (3,8) present
                    exact leaf_266 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8 h_3_8
                · -- (5,8) present
                  exact leaf_265 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8
          · -- (2,7) present
            exact leaf_264 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7
        · -- (4,7) present
          exact leaf_263 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7
      · -- (5,7) present
        by_cases h_4_7 : Ab B 4 7
        · -- (4,7) absent
          by_cases h_2_7 : Ab B 2 7
          · -- (2,7) absent
            by_cases h_1_7 : Ab B 1 7
            · -- (1,7) absent
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_262 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (3,8) present
                  exact leaf_261 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (5,8) present
                exact leaf_260 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_5_8
            · -- (1,7) present
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_259 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (3,8) present
                  exact leaf_258 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (5,8) present
                exact leaf_257 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_5_8
          · -- (2,7) present
            exact leaf_256 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7 h_2_7
        · -- (4,7) present
          exact leaf_255 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_4_7
    · -- (1,6) present
      exact leaf_254 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6

theorem node_15 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : Ab B 4 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_3_6 : Ab B 3 6
  · -- (3,6) absent
    exact node_16 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6
  · -- (3,6) present
    by_cases h_2_6 : Ab B 2 6
    · -- (2,6) absent
      by_cases h_1_6 : Ab B 1 6
      · -- (1,6) absent
        by_cases h_5_7 : Ab B 5 7
        · -- (5,7) absent
          by_cases h_3_7 : Ab B 3 7
          · -- (3,7) absent
            by_cases h_2_7 : Ab B 2 7
            · -- (2,7) absent
              by_cases h_1_7 : Ab B 1 7
              · -- (1,7) absent
                by_cases h_6_8 : Ab B 6 8
                · -- (6,8) absent
                  by_cases h_4_8 : Ab B 4 8
                  · -- (4,8) absent
                    by_cases h_3_8 : Ab B 3 8
                    · -- (3,8) absent
                      exact leaf_253 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8 h_3_8
                    · -- (3,8) present
                      exact leaf_252 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8 h_3_8
                  · -- (4,8) present
                    exact leaf_251 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8
                · -- (6,8) present
                  exact leaf_250 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8
              · -- (1,7) present
                by_cases h_6_8 : Ab B 6 8
                · -- (6,8) absent
                  by_cases h_4_8 : Ab B 4 8
                  · -- (4,8) absent
                    by_cases h_3_8 : Ab B 3 8
                    · -- (3,8) absent
                      exact leaf_249 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8 h_3_8
                    · -- (3,8) present
                      exact leaf_248 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8 h_3_8
                  · -- (4,8) present
                    exact leaf_247 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8
                · -- (6,8) present
                  exact leaf_246 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8
            · -- (2,7) present
              exact leaf_245 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7
          · -- (3,7) present
            exact leaf_244 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7 h_3_7
        · -- (5,7) present
          exact leaf_243 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_5_7
      · -- (1,6) present
        exact leaf_242 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6
    · -- (2,6) present
      exact leaf_241 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6

theorem node_21 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) (h_3_6 : Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_2_6 : Ab B 2 6
  · -- (2,6) absent
    by_cases h_1_6 : Ab B 1 6
    · -- (1,6) absent
      by_cases h_4_7 : Ab B 4 7
      · -- (4,7) absent
        by_cases h_3_7 : Ab B 3 7
        · -- (3,7) absent
          by_cases h_2_7 : Ab B 2 7
          · -- (2,7) absent
            by_cases h_1_7 : Ab B 1 7
            · -- (1,7) absent
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_4_8 : Ab B 4 8
                · -- (4,8) absent
                  by_cases h_3_8 : Ab B 3 8
                  · -- (3,8) absent
                    exact leaf_240 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
                  · -- (3,8) present
                    exact leaf_239 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
                · -- (4,8) present
                  by_cases h_3_8 : Ab B 3 8
                  · -- (3,8) absent
                    exact leaf_238 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
                  · -- (3,8) present
                    exact leaf_237 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
              · -- (5,8) present
                exact leaf_236 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
            · -- (1,7) present
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_4_8 : Ab B 4 8
                · -- (4,8) absent
                  by_cases h_3_8 : Ab B 3 8
                  · -- (3,8) absent
                    exact leaf_235 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
                  · -- (3,8) present
                    exact leaf_234 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
                · -- (4,8) present
                  by_cases h_3_8 : Ab B 3 8
                  · -- (3,8) absent
                    exact leaf_233 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
                  · -- (3,8) present
                    exact leaf_232 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
              · -- (5,8) present
                exact leaf_231 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
          · -- (2,7) present
            exact leaf_230 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7
        · -- (3,7) present
          by_cases h_2_7 : Ab B 2 7
          · -- (2,7) absent
            by_cases h_1_7 : Ab B 1 7
            · -- (1,7) absent
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_229 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (3,8) present
                  exact leaf_228 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (5,8) present
                exact leaf_227 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
            · -- (1,7) present
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_226 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (3,8) present
                  exact leaf_225 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (5,8) present
                exact leaf_224 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
          · -- (2,7) present
            exact leaf_223 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7
      · -- (4,7) present
        exact leaf_222 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7
    · -- (1,6) present
      exact leaf_221 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6
  · -- (2,6) present
    by_cases h_1_6 : Ab B 1 6
    · -- (1,6) absent
      by_cases h_4_7 : Ab B 4 7
      · -- (4,7) absent
        by_cases h_2_7 : Ab B 2 7
        · -- (2,7) absent
          by_cases h_1_7 : Ab B 1 7
          · -- (1,7) absent
            by_cases h_5_8 : Ab B 5 8
            · -- (5,8) absent
              by_cases h_3_8 : Ab B 3 8
              · -- (3,8) absent
                exact leaf_220 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (3,8) present
                exact leaf_219 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
            · -- (5,8) present
              exact leaf_218 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8
          · -- (1,7) present
            by_cases h_5_8 : Ab B 5 8
            · -- (5,8) absent
              by_cases h_3_8 : Ab B 3 8
              · -- (3,8) absent
                exact leaf_217 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (3,8) present
                exact leaf_216 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
            · -- (5,8) present
              exact leaf_215 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8
        · -- (2,7) present
          exact leaf_214 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7
      · -- (4,7) present
        exact leaf_213 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6 h_4_7
    · -- (1,6) present
      exact leaf_212 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_2_6 h_1_6

theorem node_20 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_4_6 : ¬ Ab B 4 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_3_6 : Ab B 3 6
  · -- (3,6) absent
    exact node_21 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6
  · -- (3,6) present
    exact leaf_211 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6

theorem node_14 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_4_6 : Ab B 4 6
  · -- (4,6) absent
    exact node_15 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6
  · -- (4,6) present
    exact node_20 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6

theorem node_22 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : ¬ Ab B 1 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_4_6 : Ab B 4 6
  · -- (4,6) absent
    by_cases h_3_6 : Ab B 3 6
    · -- (3,6) absent
      by_cases h_1_6 : Ab B 1 6
      · -- (1,6) absent
        by_cases h_5_7 : Ab B 5 7
        · -- (5,7) absent
          by_cases h_4_7 : Ab B 4 7
          · -- (4,7) absent
            by_cases h_2_7 : Ab B 2 7
            · -- (2,7) absent
              by_cases h_1_7 : Ab B 1 7
              · -- (1,7) absent
                by_cases h_6_8 : Ab B 6 8
                · -- (6,8) absent
                  by_cases h_5_8 : Ab B 5 8
                  · -- (5,8) absent
                    by_cases h_3_8 : Ab B 3 8
                    · -- (3,8) absent
                      exact leaf_210 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8 h_3_8
                    · -- (3,8) present
                      exact leaf_209 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8 h_3_8
                  · -- (5,8) present
                    exact leaf_208 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8
                · -- (6,8) present
                  by_cases h_5_8 : Ab B 5 8
                  · -- (5,8) absent
                    by_cases h_3_8 : Ab B 3 8
                    · -- (3,8) absent
                      exact leaf_207 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8 h_3_8
                    · -- (3,8) present
                      exact leaf_206 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8 h_3_8
                  · -- (5,8) present
                    exact leaf_205 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_6_8 h_5_8
              · -- (1,7) present
                by_cases h_5_8 : Ab B 5 8
                · -- (5,8) absent
                  by_cases h_3_8 : Ab B 3 8
                  · -- (3,8) absent
                    exact leaf_204 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                  · -- (3,8) present
                    exact leaf_203 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (5,8) present
                  exact leaf_202 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_5_8
            · -- (2,7) present
              exact leaf_201 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7
          · -- (4,7) present
            exact leaf_200 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7
        · -- (5,7) present
          by_cases h_4_7 : Ab B 4 7
          · -- (4,7) absent
            by_cases h_2_7 : Ab B 2 7
            · -- (2,7) absent
              by_cases h_1_7 : Ab B 1 7
              · -- (1,7) absent
                by_cases h_5_8 : Ab B 5 8
                · -- (5,8) absent
                  by_cases h_3_8 : Ab B 3 8
                  · -- (3,8) absent
                    exact leaf_199 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                  · -- (3,8) present
                    exact leaf_198 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (5,8) present
                  exact leaf_197 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_5_8
              · -- (1,7) present
                by_cases h_5_8 : Ab B 5 8
                · -- (5,8) absent
                  by_cases h_3_8 : Ab B 3 8
                  · -- (3,8) absent
                    exact leaf_196 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                  · -- (3,8) present
                    exact leaf_195 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (5,8) present
                  exact leaf_194 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7 h_1_7 h_5_8
            · -- (2,7) present
              exact leaf_193 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7 h_2_7
          · -- (4,7) present
            exact leaf_192 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_5_7 h_4_7
      · -- (1,6) present
        exact leaf_191 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6
    · -- (3,6) present
      exact leaf_190 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6
  · -- (4,6) present
    by_cases h_3_6 : Ab B 3 6
    · -- (3,6) absent
      by_cases h_1_6 : Ab B 1 6
      · -- (1,6) absent
        by_cases h_4_7 : Ab B 4 7
        · -- (4,7) absent
          by_cases h_2_7 : Ab B 2 7
          · -- (2,7) absent
            by_cases h_1_7 : Ab B 1 7
            · -- (1,7) absent
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_189 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (3,8) present
                  exact leaf_188 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (5,8) present
                exact leaf_187 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8
            · -- (1,7) present
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_186 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (3,8) present
                  exact leaf_185 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (5,8) present
                exact leaf_184 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8
          · -- (2,7) present
            exact leaf_183 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_4_7 h_2_7
        · -- (4,7) present
          exact leaf_182 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6 h_4_7
      · -- (1,6) present
        exact leaf_181 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6 h_1_6
    · -- (3,6) present
      exact leaf_180 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_3_6

theorem node_13 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) (h_2_5 : Ab B 2 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_1_5 : Ab B 1 5
  · -- (1,5) absent
    exact node_14 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5
  · -- (1,5) present
    exact node_22 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5

theorem node_12 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : Ab B 3 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_2_5 : Ab B 2 5
  · -- (2,5) absent
    exact node_13 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5
  · -- (2,5) present
    by_cases h_1_5 : Ab B 1 5
    · -- (1,5) absent
      by_cases h_4_6 : Ab B 4 6
      · -- (4,6) absent
        by_cases h_2_6 : Ab B 2 6
        · -- (2,6) absent
          by_cases h_1_6 : Ab B 1 6
          · -- (1,6) absent
            by_cases h_5_7 : Ab B 5 7
            · -- (5,7) absent
              by_cases h_3_7 : Ab B 3 7
              · -- (3,7) absent
                by_cases h_2_7 : Ab B 2 7
                · -- (2,7) absent
                  by_cases h_1_7 : Ab B 1 7
                  · -- (1,7) absent
                    by_cases h_6_8 : Ab B 6 8
                    · -- (6,8) absent
                      by_cases h_4_8 : Ab B 4 8
                      · -- (4,8) absent
                        by_cases h_3_8 : Ab B 3 8
                        · -- (3,8) absent
                          exact leaf_179 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8 h_3_8
                        · -- (3,8) present
                          exact leaf_178 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8 h_3_8
                      · -- (4,8) present
                        exact leaf_177 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8
                    · -- (6,8) present
                      exact leaf_176 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8
                  · -- (1,7) present
                    by_cases h_6_8 : Ab B 6 8
                    · -- (6,8) absent
                      by_cases h_4_8 : Ab B 4 8
                      · -- (4,8) absent
                        by_cases h_3_8 : Ab B 3 8
                        · -- (3,8) absent
                          exact leaf_175 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8 h_3_8
                        · -- (3,8) present
                          exact leaf_174 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8 h_3_8
                      · -- (4,8) present
                        exact leaf_173 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8
                    · -- (6,8) present
                      exact leaf_172 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8
                · -- (2,7) present
                  exact leaf_171 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7
              · -- (3,7) present
                exact leaf_170 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7
            · -- (5,7) present
              exact leaf_169 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7
          · -- (1,6) present
            exact leaf_168 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_2_6 h_1_6
        · -- (2,6) present
          exact leaf_167 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6 h_2_6
      · -- (4,6) present
        exact leaf_166 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_4_6
    · -- (1,5) present
      exact leaf_165 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5

theorem node_26 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_2_6 : Ab B 2 6
  · -- (2,6) absent
    by_cases h_1_6 : Ab B 1 6
    · -- (1,6) absent
      by_cases h_4_7 : Ab B 4 7
      · -- (4,7) absent
        by_cases h_3_7 : Ab B 3 7
        · -- (3,7) absent
          by_cases h_2_7 : Ab B 2 7
          · -- (2,7) absent
            by_cases h_1_7 : Ab B 1 7
            · -- (1,7) absent
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_4_8 : Ab B 4 8
                · -- (4,8) absent
                  by_cases h_3_8 : Ab B 3 8
                  · -- (3,8) absent
                    exact leaf_164 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
                  · -- (3,8) present
                    exact leaf_163 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
                · -- (4,8) present
                  by_cases h_3_8 : Ab B 3 8
                  · -- (3,8) absent
                    exact leaf_162 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
                  · -- (3,8) present
                    exact leaf_161 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
              · -- (5,8) present
                exact leaf_160 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
            · -- (1,7) present
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_4_8 : Ab B 4 8
                · -- (4,8) absent
                  by_cases h_3_8 : Ab B 3 8
                  · -- (3,8) absent
                    exact leaf_159 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
                  · -- (3,8) present
                    exact leaf_158 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
                · -- (4,8) present
                  by_cases h_3_8 : Ab B 3 8
                  · -- (3,8) absent
                    exact leaf_157 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
                  · -- (3,8) present
                    exact leaf_156 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_4_8 h_3_8
              · -- (5,8) present
                exact leaf_155 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
          · -- (2,7) present
            exact leaf_154 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7
        · -- (3,7) present
          by_cases h_2_7 : Ab B 2 7
          · -- (2,7) absent
            by_cases h_1_7 : Ab B 1 7
            · -- (1,7) absent
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_153 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (3,8) present
                  exact leaf_152 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (5,8) present
                exact leaf_151 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
            · -- (1,7) present
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_150 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (3,8) present
                  exact leaf_149 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (5,8) present
                exact leaf_148 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
          · -- (2,7) present
            exact leaf_147 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7
      · -- (4,7) present
        exact leaf_146 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7
    · -- (1,6) present
      exact leaf_145 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6
  · -- (2,6) present
    by_cases h_1_6 : Ab B 1 6
    · -- (1,6) absent
      by_cases h_4_7 : Ab B 4 7
      · -- (4,7) absent
        by_cases h_2_7 : Ab B 2 7
        · -- (2,7) absent
          by_cases h_1_7 : Ab B 1 7
          · -- (1,7) absent
            by_cases h_5_8 : Ab B 5 8
            · -- (5,8) absent
              by_cases h_3_8 : Ab B 3 8
              · -- (3,8) absent
                exact leaf_144 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (3,8) present
                exact leaf_143 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
            · -- (5,8) present
              exact leaf_142 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8
          · -- (1,7) present
            by_cases h_5_8 : Ab B 5 8
            · -- (5,8) absent
              by_cases h_3_8 : Ab B 3 8
              · -- (3,8) absent
                exact leaf_141 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (3,8) present
                exact leaf_140 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
            · -- (5,8) present
              exact leaf_139 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8
        · -- (2,7) present
          exact leaf_138 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7
      · -- (4,7) present
        exact leaf_137 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7
    · -- (1,6) present
      exact leaf_136 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6

theorem node_25 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_3_6 : Ab B 3 6
  · -- (3,6) absent
    exact node_26 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6
  · -- (3,6) present
    exact leaf_135 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6

theorem node_24 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) (h_2_5 : Ab B 2 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_1_5 : Ab B 1 5
  · -- (1,5) absent
    exact node_25 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5
  · -- (1,5) present
    by_cases h_3_6 : Ab B 3 6
    · -- (3,6) absent
      by_cases h_1_6 : Ab B 1 6
      · -- (1,6) absent
        by_cases h_4_7 : Ab B 4 7
        · -- (4,7) absent
          by_cases h_2_7 : Ab B 2 7
          · -- (2,7) absent
            by_cases h_1_7 : Ab B 1 7
            · -- (1,7) absent
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_134 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (3,8) present
                  exact leaf_133 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (5,8) present
                exact leaf_132 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8
            · -- (1,7) present
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_131 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (3,8) present
                  exact leaf_130 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (5,8) present
                exact leaf_129 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8
          · -- (2,7) present
            exact leaf_128 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7
        · -- (4,7) present
          exact leaf_127 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7
      · -- (1,6) present
        exact leaf_126 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6 h_1_6
    · -- (3,6) present
      exact leaf_125 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5 h_1_5 h_3_6

theorem node_23 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) (h_3_5 : ¬ Ab B 3 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_2_5 : Ab B 2 5
  · -- (2,5) absent
    exact node_24 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5
  · -- (2,5) present
    exact leaf_124 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_2_5

theorem node_11 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) (h_1_4 : Ab B 1 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_3_5 : Ab B 3 5
  · -- (3,5) absent
    exact node_12 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5
  · -- (3,5) present
    exact node_23 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5

theorem node_10 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : Ab B 2 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_1_4 : Ab B 1 4
  · -- (1,4) absent
    exact node_11 hC hH h_9_10 h_1_3 h_2_4 h_1_4
  · -- (1,4) present
    by_cases h_3_5 : Ab B 3 5
    · -- (3,5) absent
      by_cases h_1_5 : Ab B 1 5
      · -- (1,5) absent
        by_cases h_4_6 : Ab B 4 6
        · -- (4,6) absent
          by_cases h_2_6 : Ab B 2 6
          · -- (2,6) absent
            by_cases h_1_6 : Ab B 1 6
            · -- (1,6) absent
              by_cases h_5_7 : Ab B 5 7
              · -- (5,7) absent
                by_cases h_3_7 : Ab B 3 7
                · -- (3,7) absent
                  by_cases h_2_7 : Ab B 2 7
                  · -- (2,7) absent
                    by_cases h_1_7 : Ab B 1 7
                    · -- (1,7) absent
                      by_cases h_6_8 : Ab B 6 8
                      · -- (6,8) absent
                        by_cases h_4_8 : Ab B 4 8
                        · -- (4,8) absent
                          by_cases h_3_8 : Ab B 3 8
                          · -- (3,8) absent
                            exact leaf_123 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8 h_3_8
                          · -- (3,8) present
                            exact leaf_122 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8 h_3_8
                        · -- (4,8) present
                          exact leaf_121 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8
                      · -- (6,8) present
                        exact leaf_120 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8
                    · -- (1,7) present
                      by_cases h_6_8 : Ab B 6 8
                      · -- (6,8) absent
                        by_cases h_4_8 : Ab B 4 8
                        · -- (4,8) absent
                          by_cases h_3_8 : Ab B 3 8
                          · -- (3,8) absent
                            exact leaf_119 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8 h_3_8
                          · -- (3,8) present
                            exact leaf_118 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8 h_3_8
                        · -- (4,8) present
                          exact leaf_117 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8 h_4_8
                      · -- (6,8) present
                        exact leaf_116 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7 h_1_7 h_6_8
                  · -- (2,7) present
                    exact leaf_115 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7 h_2_7
                · -- (3,7) present
                  exact leaf_114 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7 h_3_7
              · -- (5,7) present
                exact leaf_113 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_1_5 h_4_6 h_2_6 h_1_6 h_5_7
            · -- (1,6) present
              exact leaf_112 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_1_5 h_4_6 h_2_6 h_1_6
          · -- (2,6) present
            exact leaf_111 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_1_5 h_4_6 h_2_6
        · -- (4,6) present
          exact leaf_110 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_1_5 h_4_6
      · -- (1,5) present
        exact leaf_109 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5 h_1_5
    · -- (3,5) present
      exact leaf_108 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_3_5

theorem node_31 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) (h_3_6 : Ab B 3 6) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_2_6 : Ab B 2 6
  · -- (2,6) absent
    by_cases h_1_6 : Ab B 1 6
    · -- (1,6) absent
      by_cases h_4_7 : Ab B 4 7
      · -- (4,7) absent
        by_cases h_3_7 : Ab B 3 7
        · -- (3,7) absent
          by_cases h_2_7 : Ab B 2 7
          · -- (2,7) absent
            by_cases h_1_7 : Ab B 1 7
            · -- (1,7) absent
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_107 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (3,8) present
                  exact leaf_106 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (5,8) present
                exact leaf_105 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
            · -- (1,7) present
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_104 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (3,8) present
                  exact leaf_103 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (5,8) present
                exact leaf_102 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
          · -- (2,7) present
            exact leaf_101 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7
        · -- (3,7) present
          by_cases h_2_7 : Ab B 2 7
          · -- (2,7) absent
            by_cases h_1_7 : Ab B 1 7
            · -- (1,7) absent
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_100 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (3,8) present
                  exact leaf_99 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (5,8) present
                exact leaf_98 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
            · -- (1,7) present
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_97 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (3,8) present
                  exact leaf_96 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (5,8) present
                exact leaf_95 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7 h_1_7 h_5_8
          · -- (2,7) present
            exact leaf_94 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_3_7 h_2_7
      · -- (4,7) present
        exact leaf_93 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7
    · -- (1,6) present
      exact leaf_92 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6
  · -- (2,6) present
    by_cases h_1_6 : Ab B 1 6
    · -- (1,6) absent
      by_cases h_4_7 : Ab B 4 7
      · -- (4,7) absent
        by_cases h_2_7 : Ab B 2 7
        · -- (2,7) absent
          by_cases h_1_7 : Ab B 1 7
          · -- (1,7) absent
            by_cases h_5_8 : Ab B 5 8
            · -- (5,8) absent
              by_cases h_3_8 : Ab B 3 8
              · -- (3,8) absent
                exact leaf_91 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (3,8) present
                exact leaf_90 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
            · -- (5,8) present
              exact leaf_89 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8
          · -- (1,7) present
            by_cases h_5_8 : Ab B 5 8
            · -- (5,8) absent
              by_cases h_3_8 : Ab B 3 8
              · -- (3,8) absent
                exact leaf_88 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (3,8) present
                exact leaf_87 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
            · -- (5,8) present
              exact leaf_86 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8
        · -- (2,7) present
          exact leaf_85 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7 h_2_7
      · -- (4,7) present
        exact leaf_84 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6 h_4_7
    · -- (1,6) present
      exact leaf_83 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_2_6 h_1_6

theorem node_30 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) (h_1_5 : Ab B 1 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_3_6 : Ab B 3 6
  · -- (3,6) absent
    exact node_31 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6
  · -- (3,6) present
    exact leaf_82 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6

theorem node_29 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) (h_2_5 : Ab B 2 5) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_1_5 : Ab B 1 5
  · -- (1,5) absent
    exact node_30 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5
  · -- (1,5) present
    by_cases h_3_6 : Ab B 3 6
    · -- (3,6) absent
      by_cases h_1_6 : Ab B 1 6
      · -- (1,6) absent
        by_cases h_4_7 : Ab B 4 7
        · -- (4,7) absent
          by_cases h_2_7 : Ab B 2 7
          · -- (2,7) absent
            by_cases h_1_7 : Ab B 1 7
            · -- (1,7) absent
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_81 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (3,8) present
                  exact leaf_80 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (5,8) present
                exact leaf_79 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8
            · -- (1,7) present
              by_cases h_5_8 : Ab B 5 8
              · -- (5,8) absent
                by_cases h_3_8 : Ab B 3 8
                · -- (3,8) absent
                  exact leaf_78 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                · -- (3,8) present
                  exact leaf_77 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
              · -- (5,8) present
                exact leaf_76 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8
          · -- (2,7) present
            exact leaf_75 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7
        · -- (4,7) present
          exact leaf_74 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7
      · -- (1,6) present
        exact leaf_73 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6
    · -- (3,6) present
      exact leaf_72 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5 h_1_5 h_3_6

theorem node_28 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) (h_1_4 : Ab B 1 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_2_5 : Ab B 2 5
  · -- (2,5) absent
    exact node_29 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5
  · -- (2,5) present
    exact leaf_71 hC hH h_9_10 h_1_3 h_2_4 h_1_4 h_2_5

theorem node_27 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) (h_2_4 : ¬ Ab B 2 4) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_1_4 : Ab B 1 4
  · -- (1,4) absent
    exact node_28 hC hH h_9_10 h_1_3 h_2_4 h_1_4
  · -- (1,4) present
    exact leaf_70 hC hH h_9_10 h_1_3 h_2_4 h_1_4

theorem node_9 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) (h_1_3 : Ab B 1 3) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_2_4 : Ab B 2 4
  · -- (2,4) absent
    exact node_10 hC hH h_9_10 h_1_3 h_2_4
  · -- (2,4) present
    exact node_27 hC hH h_9_10 h_1_3 h_2_4

theorem node_8 {B : Nat → Prop} (hC : Ctx B) (hH : Reach B H8) (h_9_10 : Ab B 9 10) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  by_cases h_1_3 : Ab B 1 3
  · -- (1,3) absent
    exact node_9 hC hH h_9_10 h_1_3
  · -- (1,3) present
    by_cases h_1_4 : Ab B 1 4
    · -- (1,4) absent
      by_cases h_2_5 : Ab B 2 5
      · -- (2,5) absent
        by_cases h_1_5 : Ab B 1 5
        · -- (1,5) absent
          by_cases h_3_6 : Ab B 3 6
          · -- (3,6) absent
            by_cases h_1_6 : Ab B 1 6
            · -- (1,6) absent
              by_cases h_4_7 : Ab B 4 7
              · -- (4,7) absent
                by_cases h_2_7 : Ab B 2 7
                · -- (2,7) absent
                  by_cases h_1_7 : Ab B 1 7
                  · -- (1,7) absent
                    by_cases h_5_8 : Ab B 5 8
                    · -- (5,8) absent
                      by_cases h_3_8 : Ab B 3 8
                      · -- (3,8) absent
                        exact leaf_69 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                      · -- (3,8) present
                        exact leaf_68 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                    · -- (5,8) present
                      exact leaf_67 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8
                  · -- (1,7) present
                    by_cases h_5_8 : Ab B 5 8
                    · -- (5,8) absent
                      by_cases h_3_8 : Ab B 3 8
                      · -- (3,8) absent
                        exact leaf_66 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                      · -- (3,8) present
                        exact leaf_65 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                    · -- (5,8) present
                      exact leaf_64 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8
                · -- (2,7) present
                  exact leaf_63 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7
              · -- (4,7) present
                exact leaf_62 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7
            · -- (1,6) present
              exact leaf_61 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6
          · -- (3,6) present
            exact leaf_60 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6
        · -- (1,5) present
          by_cases h_3_6 : Ab B 3 6
          · -- (3,6) absent
            by_cases h_1_6 : Ab B 1 6
            · -- (1,6) absent
              by_cases h_4_7 : Ab B 4 7
              · -- (4,7) absent
                by_cases h_2_7 : Ab B 2 7
                · -- (2,7) absent
                  by_cases h_1_7 : Ab B 1 7
                  · -- (1,7) absent
                    by_cases h_5_8 : Ab B 5 8
                    · -- (5,8) absent
                      by_cases h_3_8 : Ab B 3 8
                      · -- (3,8) absent
                        exact leaf_59 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                      · -- (3,8) present
                        exact leaf_58 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                    · -- (5,8) present
                      exact leaf_57 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8
                  · -- (1,7) present
                    by_cases h_5_8 : Ab B 5 8
                    · -- (5,8) absent
                      by_cases h_3_8 : Ab B 3 8
                      · -- (3,8) absent
                        exact leaf_56 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                      · -- (3,8) present
                        exact leaf_55 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8 h_3_8
                    · -- (5,8) present
                      exact leaf_54 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7 h_1_7 h_5_8
                · -- (2,7) present
                  exact leaf_53 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7 h_2_7
              · -- (4,7) present
                exact leaf_52 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6 h_4_7
            · -- (1,6) present
              exact leaf_51 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6 h_1_6
          · -- (3,6) present
            exact leaf_50 hC hH h_9_10 h_1_3 h_1_4 h_2_5 h_1_5 h_3_6
      · -- (2,5) present
        exact leaf_49 hC hH h_9_10 h_1_3 h_1_4 h_2_5
    · -- (1,4) present
      exact leaf_48 hC hH h_9_10 h_1_3 h_1_4

theorem unbounded_of_reach {B : Nat → Prop} {N0 : Nat}
    (reach : ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n ∨ S B 5 n ∨ S B 6 n ∨ S B 7 n ∨ S B 8 n) :
    ∀ K, ∃ b, B b ∧ K ≤ b := by
  intro K
  rcases reach (N0 + 8 * K) (by omega) with h | h | h | h | h | h | h | h
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩

/-- Reach(8) + Spread ⟹ 32B contains every sufficiently large integer. -/
theorem erdos336_h8 (B : Nat → Prop)
    (reach : ∃ N0, ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n ∨ S B 5 n ∨ S B 6 n ∨ S B 7 n ∨ S B 8 n)
    (spread : ∀ d, (∀ b b', B b → B b' → b' ≤ b → d ∣ b - b') → d = 1) :
    ∃ N, ∀ n, N ≤ n → S B 32 n := by
  obtain ⟨N0, reach⟩ := reach
  have hC : Ctx B := ⟨bezout spread, unbounded_of_reach reach⟩
  have hH : Reach B H8 := by
    refine ⟨N0, ?_⟩
    intro x hx
    rcases reach x hx with h | h | h | h | h | h | h | h
    · exact ⟨1, rfl, h⟩
    · exact ⟨2, rfl, h⟩
    · exact ⟨3, rfl, h⟩
    · exact ⟨4, rfl, h⟩
    · exact ⟨5, rfl, h⟩
    · exact ⟨6, rfl, h⟩
    · exact ⟨7, rfl, h⟩
    · exact ⟨8, rfl, h⟩
  by_cases h_2_3 : Ab B 2 3
  · -- (2,3) absent
    by_cases h_3_4 : Ab B 3 4
    · -- (3,4) absent
      by_cases h_4_5 : Ab B 4 5
      · -- (4,5) absent
        by_cases h_5_6 : Ab B 5 6
        · -- (5,6) absent
          by_cases h_6_7 : Ab B 6 7
          · -- (6,7) absent
            by_cases h_7_8 : Ab B 7 8
            · -- (7,8) absent
              by_cases h_8_9 : Ab B 8 9
              · -- (8,9) absent
                by_cases h_9_10 : Ab B 9 10
                · -- (9,10) absent
                  exact node_8 hC hH h_9_10
                · -- first echo = 9
                  exact node_7 hC hH h_8_9 h_9_10
              · -- first echo = 8
                exact node_6 hC hH h_7_8 h_8_9
            · -- first echo = 7
              exact node_5 hC hH h_6_7 h_7_8
          · -- first echo = 6
            exact node_4 hC hH h_5_6 h_6_7
        · -- first echo = 5
          exact node_3 hC hH h_4_5 h_5_6
      · -- first echo = 4
        exact node_2 hC hH h_3_4 h_4_5
    · -- first echo = 3
      exact node_1 hC hH h_2_3 h_3_4
  · -- first echo ≤ 2
    exact node_0 hC hH h_2_3

#print axioms erdos336_h8
