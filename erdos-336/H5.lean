/-
  Erdős problem 336, case r = 5.

  B is a set of natural numbers (a predicate).  `S B j n` means: n is a sum of exactly j elements of B.
  Reach(5):  from some N0 on, every n is a sum of exactly 1, 2, 3, 4 or 5 elements of B.
  Spread:    the only d dividing every difference b - b' (b' ≤ b in B) is d = 1.
  Theorem:   from some N on, every n is a sum of exactly 15 elements of B.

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

theorem ruleC {B : Nat → Prop} {a j c n Z σ τ b' : Nat} (hZ : S B a Z) (h : S B j (σ - b'))
    (hτ : S B c τ) (hb' : B b') (hle : b' ≤ σ) (hn : n = Z + (σ + τ)) (hsum : a + j + (c + 1) = 15) :
    S B 15 n :=
  S_c (S_add (S_add hZ h) (S_succ hb' hτ)) hsum (by omega)

/-! ### Ladder, unboundedness, drift to infinity -/

theorem ladder {B : Nat → Prop} {N0 : Nat}
    (reach : ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n ∨ S B 5 n)
    {y : Nat} (h10 : S B 10 y) (h11 : S B 11 y) (h12 : S B 12 y) (h13 : S B 13 y) (h14 : S B 14 y) :
    ∀ n, N0 + y ≤ n → S B 15 n := by
  intro n hn
  rcases reach (n - y) (by omega) with h | h | h | h | h
  · exact S_a h h14 (by omega) (by omega)
  · exact S_a h h13 (by omega) (by omega)
  · exact S_a h h12 (by omega) (by omega)
  · exact S_a h h11 (by omega) (by omega)
  · exact S_a h h10 (by omega) (by omega)

theorem unbounded {B : Nat → Prop} {N0 : Nat}
    (reach : ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n ∨ S B 5 n) :
    ∀ K, ∃ b, B b ∧ K ≤ b := by
  intro K
  rcases reach (N0 + 5 * K) (by omega) with h | h | h | h | h
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩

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
    (E0 : ∀ x, S B (q+1) x → S B (q+2) x → False)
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
  exact E0 (bs + u' + bs) hfin.1 (S_c (S_succ hbs (S_succ hbs hu')) (by omega) (by omega))

/-! ### Engine instances -/

/-- s = 2, k = 5, frozen part Z ∈ 6B ∩ 7B ∩ 8B. -/
theorem eng25 {B : Nat → Prop} {N0 : Nat}
    (reach : ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n ∨ S B 5 n)
    (l : List (Nat × Nat)) (hV : V B l) (hl : P l = Q l + 1) (M : Nat) (hM : M = P l + Q l)
    (bs : Nat) (hbs : B bs) (hbsL : N0 + M + M ≤ bs)
    (h12 : ∀ x, S B 1 x → S B 2 x → False)
    (h23 : ∀ x, S B 2 x → S B 3 x → False) :
    ∀ Z n W, S B 6 Z → S B 7 Z → S B 8 Z → S B 5 W → n = Z + W →
      5 * (bs + 2*M + 4*(N0+M) + 1) + bs ≤ W → S B 15 n := by
  intro Z n W h6 h7 h8 hW hn hbig
  apply Classical.byContradiction
  intro hfail
  apply engine_core l hV hl M hM 0 2 bs hbs hbsL (fun x a b => h12 x a b) W hW (by omega)
  intro σ τ b' hσ hτ hs hb' hle
  rcases reach (σ - b') (by omega) with h | h | h | h | h
  · exact h
  · exact (h23 σ hσ (ruleA hb' (by omega) h)).elim
  · exact (hfail (ruleC h8 h hτ hb' (by omega) (by omega) rfl)).elim
  · exact (hfail (ruleC h7 h hτ hb' (by omega) (by omega) rfl)).elim
  · exact (hfail (ruleC h6 h hτ hb' (by omega) (by omega) rfl)).elim

/-- s = 3, k = 8, frozen part Z ∈ 4B ∩ 5B. -/
theorem eng38 {B : Nat → Prop} {N0 : Nat}
    (reach : ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n ∨ S B 5 n)
    (l : List (Nat × Nat)) (hV : V B l) (hl : P l = Q l + 1) (M : Nat) (hM : M = P l + Q l)
    (bs : Nat) (hbs : B bs) (hbsL : N0 + M + M ≤ bs)
    (h23 : ∀ x, S B 2 x → S B 3 x → False)
    (h34 : ∀ x, S B 3 x → S B 4 x → False) :
    ∀ Z n W, S B 4 Z → S B 5 Z → S B 8 W → n = Z + W →
      8 * (bs + 2*M + 6*(N0+M) + 1) + bs ≤ W → S B 15 n := by
  intro Z n W h4 h5 hW hn hbig
  apply Classical.byContradiction
  intro hfail
  apply engine_core l hV hl M hM 1 3 bs hbs hbsL (fun x a b => h23 x a b) W hW (by omega)
  intro σ τ b' hσ hτ hs hb' hle
  rcases reach (σ - b') (by omega) with h | h | h | h | h
  · exact (h23 σ (ruleA hb' (by omega) h) hσ).elim
  · exact h
  · exact (h34 σ hσ (ruleA hb' (by omega) h)).elim
  · exact (hfail (ruleC h5 h hτ hb' (by omega) (by omega) rfl)).elim
  · exact (hfail (ruleC h4 h hτ hb' (by omega) (by omega) rfl)).elim

/-- s = 3, k = 7, frozen part Z ∈ 5B ∩ 6B. -/
theorem eng37 {B : Nat → Prop} {N0 : Nat}
    (reach : ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n ∨ S B 5 n)
    (l : List (Nat × Nat)) (hV : V B l) (hl : P l = Q l + 1) (M : Nat) (hM : M = P l + Q l)
    (bs : Nat) (hbs : B bs) (hbsL : N0 + M + M ≤ bs)
    (h23 : ∀ x, S B 2 x → S B 3 x → False)
    (h34 : ∀ x, S B 3 x → S B 4 x → False) :
    ∀ Z n W, S B 5 Z → S B 6 Z → S B 7 W → n = Z + W →
      7 * (bs + 2*M + 5*(N0+M) + 1) + bs ≤ W → S B 15 n := by
  intro Z n W h5 h6 hW hn hbig
  apply Classical.byContradiction
  intro hfail
  apply engine_core l hV hl M hM 1 2 bs hbs hbsL (fun x a b => h23 x a b) W hW (by omega)
  intro σ τ b' hσ hτ hs hb' hle
  rcases reach (σ - b') (by omega) with h | h | h | h | h
  · exact (h23 σ (ruleA hb' (by omega) h) hσ).elim
  · exact h
  · exact (h34 σ hσ (ruleA hb' (by omega) h)).elim
  · exact (hfail (ruleC h6 h hτ hb' (by omega) (by omega) rfl)).elim
  · exact (hfail (ruleC h5 h hτ hb' (by omega) (by omega) rfl)).elim

/-- s = 5, k = 11, frozen part Z ∈ 6B ∩ 7B. -/
theorem eng511 {B : Nat → Prop} {N0 : Nat}
    (reach : ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n ∨ S B 5 n)
    (l : List (Nat × Nat)) (hV : V B l) (hl : P l = Q l + 1) (M : Nat) (hM : M = P l + Q l)
    (bs : Nat) (hbs : B bs) (hbsL : N0 + M + M ≤ bs)
    (h45 : ∀ x, S B 4 x → S B 5 x → False)
    (h56 : ∀ x, S B 5 x → S B 6 x → False) :
    ∀ Z n W, S B 6 Z → S B 7 Z → S B 11 W → n = Z + W →
      11 * (bs + 2*M + 7*(N0+M) + 1) + bs ≤ W → S B 15 n := by
  intro Z n W h6 h7 hW hn hbig
  apply Classical.byContradiction
  intro hfail
  apply engine_core l hV hl M hM 3 2 bs hbs hbsL (fun x a b => h45 x a b) W hW (by omega)
  intro σ τ b' hσ hτ hs hb' hle
  rcases reach (σ - b') (by omega) with h | h | h | h | h
  · exact (hfail (ruleC h7 h hτ hb' (by omega) (by omega) rfl)).elim
  · exact (hfail (ruleC h6 h hτ hb' (by omega) (by omega) rfl)).elim
  · exact (h45 σ (ruleA hb' (by omega) h) hσ).elim
  · exact h
  · exact (h56 σ hσ (ruleA hb' (by omega) h)).elim

/-- s = 4, k = 13, no frozen part (Z = 0). -/
theorem eng413 {B : Nat → Prop} {N0 : Nat}
    (reach : ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n ∨ S B 5 n)
    (l : List (Nat × Nat)) (hV : V B l) (hl : P l = Q l + 1) (M : Nat) (hM : M = P l + Q l)
    (bs : Nat) (hbs : B bs) (hbsL : N0 + M + M ≤ bs)
    (h24 : ∀ x, S B 2 x → S B 4 x → False)
    (h34 : ∀ x, S B 3 x → S B 4 x → False)
    (h45 : ∀ x, S B 4 x → S B 5 x → False) :
    ∀ n, S B 13 n → 13 * (bs + 2*M + 10*(N0+M) + 1) + bs ≤ n → S B 15 n := by
  intro n hW hbig
  apply Classical.byContradiction
  intro hfail
  apply engine_core l hV hl M hM 2 6 bs hbs hbsL (fun x a b => h34 x a b) n hW (by omega)
  intro σ τ b' hσ hτ hs hb' hle
  have h0 : S B 0 0 := rfl
  rcases reach (σ - b') (by omega) with h | h | h | h | h
  · exact (h24 σ (ruleA hb' (by omega) h) hσ).elim
  · exact (h34 σ (ruleA hb' (by omega) h) hσ).elim
  · exact h
  · exact (h45 σ hσ (ruleA hb' (by omega) h)).elim
  · exact (hfail (ruleC h0 h hτ hb' (by omega) (by omega) rfl)).elim

/-! ### Main theorem -/

theorem erdos336_h5 (B : Nat → Prop)
    (reach : ∃ N0, ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n ∨ S B 5 n)
    (spread : ∀ d, (∀ b b', B b → B b' → b' ≤ b → d ∣ b - b') → d = 1) :
    ∃ N, ∀ n, N ≤ n → S B 15 n := by
  obtain ⟨N0, reach⟩ := reach
  obtain ⟨l, hV, hl⟩ := bezout spread
  obtain ⟨M, hM⟩ : ∃ M, M = P l + Q l := ⟨_, rfl⟩
  obtain ⟨bs, hbs, hbsL⟩ := unbounded reach (N0 + M + M)
  obtain ⟨TH, hTH⟩ : ∃ TH, TH = 13 * (bs + 2*M + 10*(N0+M) + 1) + bs := ⟨_, rfl⟩
  -- Case e ≤ 2
  by_cases e23 : ∃ m, S B 2 m ∧ S B 3 m
  · obtain ⟨m, hm2, hm3⟩ := e23
    have a4 : S B 4 (m + m) := S_a hm2 hm2 (by omega) rfl
    have a5 : S B 5 (m + m) := S_a hm2 hm3 (by omega) rfl
    have a6 : S B 6 (m + m) := S_a hm3 hm3 (by omega) rfl
    have h8 : S B 8 (m + m + m + m) := S_a a4 a4 (by omega) (by omega)
    have h9 : S B 9 (m + m + m + m) := S_a a4 a5 (by omega) (by omega)
    have h10 : S B 10 (m + m + m + m) := S_a a5 a5 (by omega) (by omega)
    have h11 : S B 11 (m + m + m + m) := S_a a5 a6 (by omega) (by omega)
    have h12 : S B 12 (m + m + m + m) := S_a a6 a6 (by omega) (by omega)
    have hbb : S B 2 (bs + bs) := S2_of hbs hbs
    refine ⟨N0 + (m + m + m + m) + (bs + bs), ?_⟩
    intro n hn
    rcases reach (n - (m + m + m + m) - (bs + bs)) (by omega) with h | h | h | h | h
    · exact S_a (S_add h h12) hbb (by omega) (by omega)
    · exact S_a (S_add h h11) hbb (by omega) (by omega)
    · exact S_a (S_add h h10) hbb (by omega) (by omega)
    · exact S_a (S_add h h9) hbb (by omega) (by omega)
    · exact S_a (S_add h h8) hbb (by omega) (by omega)
  have h23 : ∀ x, S B 2 x → S B 3 x → False := fun x a b => e23 ⟨x, a, b⟩
  have h12 : ∀ x, S B 1 x → S B 2 x → False := by
    intro x a b
    exact h23 (bs + x) (S_succ hbs a) (S_succ hbs b)
  -- Case e = 3
  by_cases e34 : ∃ m, S B 3 m ∧ S B 4 m
  · obtain ⟨m, hm3, hm4⟩ := e34
    have h6 : S B 6 (m + m) := S_a hm3 hm3 (by omega) rfl
    have h7 : S B 7 (m + m) := S_a hm3 hm4 (by omega) rfl
    have h8 : S B 8 (m + m) := S_a hm4 hm4 (by omega) rfl
    have k10 : S B 10 (m + m + m) := S_a h6 hm4 (by omega) rfl
    have k11 : S B 11 (m + m + m) := S_a h7 hm4 (by omega) rfl
    have k12 : S B 12 (m + m + m) := S_a h8 hm4 (by omega) rfl
    have E := eng25 reach l hV hl M hM bs hbs hbsL h12 h23
    refine ⟨(m + m + m) + N0 + TH, ?_⟩
    intro n hn
    rcases reach (n - (m + m + m)) (by omega) with h | h | h | h | h
    · exact E (m + m) n (n - (m + m + m) + m) h6 h7 h8 (S_a h hm4 (by omega) rfl) (by omega) (by omega)
    · exact E (m + m) n (n - (m + m + m) + m) h6 h7 h8 (S_a h hm3 (by omega) rfl) (by omega) (by omega)
    · exact S_a h k12 (by omega) (by omega)
    · exact S_a h k11 (by omega) (by omega)
    · exact S_a h k10 (by omega) (by omega)
  have h34 : ∀ x, S B 3 x → S B 4 x → False := fun x a b => e34 ⟨x, a, b⟩
  -- Case e = 4
  by_cases e45 : ∃ w, S B 4 w ∧ S B 5 w
  · obtain ⟨ω, hω4, hω5⟩ := e45
    have h8 : S B 8 (ω + ω) := S_a hω4 hω4 (by omega) rfl
    have h9 : S B 9 (ω + ω) := S_a hω4 hω5 (by omega) rfl
    have h10 : S B 10 (ω + ω) := S_a hω5 hω5 (by omega) rfl
    have E := eng38 reach l hV hl M hM bs hbs hbsL h23 h34
    refine ⟨(ω + ω) + 2 * (N0 + bs) + TH, ?_⟩
    intro n hn
    apply Classical.byContradiction
    intro hfail
    have claim : S B 3 (n - (ω + ω)) ∨ S B 4 (n - (ω + ω)) := by
      rcases reach (n - (ω + ω)) (by omega) with h | h | h | h | h
      · rcases reach (n - (ω + ω) - bs) (by omega) with h' | h' | h' | h' | h'
        · exact (h12 _ h (ruleA hbs (by omega) h')).elim
        · exact Or.inl (ruleA hbs (by omega) h')
        · exact Or.inr (ruleA hbs (by omega) h')
        · exact (hfail (S_a (ruleA hbs (by omega) h') h10 (by omega) (by omega))).elim
        · exact (hfail (S_a (ruleA hbs (by omega) h') h9 (by omega) (by omega))).elim
      · right
        have two : ∀ c c', B c → B c' → n - (ω + ω) = c + c' → N0 + bs ≤ c → S B 4 (n - (ω + ω)) := by
          intro c c' hc hc' ex hcl
          rcases reach (c - bs) (by omega) with h' | h' | h' | h' | h'
          · exact (h23 _ h (S_c (S_succ hc' (S_succ hbs h')) (by omega) (by omega))).elim
          · exact S_c (S_succ hc' (S_succ hbs h')) (by omega) (by omega)
          · exact (hfail (S_a (S_succ hc' (S_succ hbs h')) h10 (by omega) (by omega))).elim
          · exact (hfail (S_a (S_succ hc' (S_succ hbs h')) h9 (by omega) (by omega))).elim
          · exact (hfail (S_a (S_succ hc' (S_succ hbs h')) h8 (by omega) (by omega))).elim
        have hp : ∃ c y, B c ∧ S B 1 y ∧ n - (ω + ω) = c + y := h
        obtain ⟨c, c', hc, hc1, ex⟩ := hp
        have hc' : B c' := S_one.mp hc1
        by_cases hcc : c' ≤ c
        · exact two c c' hc hc' ex (by omega)
        · exact two c' c hc' hc (by omega) (by omega)
      · exact Or.inl h
      · exact Or.inr h
      · exact (hfail (S_a h h10 (by omega) (by omega))).elim
    rcases claim with h | h
    · exact hfail (E ω n (n - (ω + ω) + ω) hω4 hω5 (S_a h hω5 (by omega) rfl) (by omega) (by omega))
    · exact hfail (E ω n (n - (ω + ω) + ω) hω4 hω5 (S_a h hω4 (by omega) rfl) (by omega) (by omega))
  have h45 : ∀ x, S B 4 x → S B 5 x → False := fun x a b => e45 ⟨x, a, b⟩
  -- Case e = 5
  by_cases e56 : ∃ m, S B 5 m ∧ S B 6 m
  · obtain ⟨m, hm5, hm6⟩ := e56
    have h10 : S B 10 (m + m) := S_a hm5 hm5 (by omega) rfl
    have h11 : S B 11 (m + m) := S_a hm5 hm6 (by omega) rfl
    have h12' : S B 12 (m + m) := S_a hm6 hm6 (by omega) rfl
    have E := eng37 reach l hV hl M hM bs hbs hbsL h23 h34
    refine ⟨(m + m) + N0 + TH, ?_⟩
    intro n hn
    rcases reach (n - (m + m)) (by omega) with h | h | h | h | h
    · exact E m n (n - (m + m) + m) hm5 hm6 (S_a h hm6 (by omega) rfl) (by omega) (by omega)
    · exact E m n (n - (m + m) + m) hm5 hm6 (S_a h hm5 (by omega) rfl) (by omega) (by omega)
    · exact S_a h h12' (by omega) (by omega)
    · exact S_a h h11 (by omega) (by omega)
    · exact S_a h h10 (by omega) (by omega)
  have h56 : ∀ x, S B 5 x → S B 6 x → False := fun x a b => e56 ⟨x, a, b⟩
  -- Case e = 6
  by_cases e67 : ∃ m, S B 6 m ∧ S B 7 m
  · obtain ⟨m, hm6, hm7⟩ := e67
    have k12 : S B 12 (m + m) := S_a hm6 hm6 (by omega) rfl
    have k13 : S B 13 (m + m) := S_a hm6 hm7 (by omega) rfl
    have k14 : S B 14 (m + m) := S_a hm7 hm7 (by omega) rfl
    have E := eng511 reach l hV hl M hM bs hbs hbsL h45 h56
    refine ⟨(m + m) + N0 + TH, ?_⟩
    intro n hn
    rcases reach (n - (m + m)) (by omega) with h | h | h | h | h
    · exact S_a h k14 (by omega) (by omega)
    · exact S_a h k13 (by omega) (by omega)
    · exact S_a h k12 (by omega) (by omega)
    · exact E m n (n - (m + m) + m) hm6 hm7 (S_a h hm7 (by omega) rfl) (by omega) (by omega)
    · exact E m n (n - (m + m) + m) hm6 hm7 (S_a h hm6 (by omega) rfl) (by omega) (by omega)
  -- Case e ≥ 7 (the absence of (6,7) is not used below)
  -- Lemma P: 2B ∩ 5B is non-empty
  have lemP : ∃ g, S B 2 g ∧ S B 5 g := by
    apply Classical.byContradiction
    intro e25
    have h25 : ∀ x, S B 2 x → S B 5 x → False := fun x a b => e25 ⟨x, a, b⟩
    have hinv : ∀ c β β', (S B 1 c ∨ S B 3 c ∨ S B 5 c) → N0 + M ≤ c → B β → B β' → β ≤ M → β' ≤ M →
        (S B 1 (c + β - β') ∨ S B 3 (c + β - β') ∨ S B 5 (c + β - β')) := by
      intro c β β' hc h1 hβ hβ' hβM hβ'M
      rcases hc with c1 | c3 | c5
      · have b2 : S B 2 (c + β) := S_c (S_succ hβ c1) rfl (by omega)
        rcases reach (c + β - β') (by omega) with h | h | h | h | h
        · exact Or.inl h
        · exact (h23 _ b2 (ruleA hβ' (by omega) h)).elim
        · exact Or.inr (Or.inl h)
        · exact (h25 _ b2 (ruleA hβ' (by omega) h)).elim
        · exact Or.inr (Or.inr h)
      · have b4 : S B 4 (c + β) := S_c (S_succ hβ c3) rfl (by omega)
        rcases reach (c + β - β') (by omega) with h | h | h | h | h
        · exact Or.inl h
        · exact (h34 _ (ruleA hβ' (by omega) h) b4).elim
        · exact Or.inr (Or.inl h)
        · exact (h45 _ b4 (ruleA hβ' (by omega) h)).elim
        · exact Or.inr (Or.inr h)
      · rcases reach (c - β') (by omega) with h | h | h | h | h
        · exact (h25 _ (ruleA hβ' (by omega) h) c5).elim
        · exact Or.inr (Or.inl (S_c (S_succ hβ h) rfl (by omega)))
        · exact (h45 _ (ruleA hβ' (by omega) h) c5).elim
        · exact Or.inr (Or.inr (S_c (S_succ hβ h) rfl (by omega)))
        · exact (h56 _ c5 (ruleA hβ' (by omega) h)).elim
    have all := drift_all (fun c => S B 1 c ∨ S B 3 c ∨ S B 5 c) l hV hl M hM (N0 + M) hinv bs
      (Or.inl (S_one.mpr hbs)) (by omega) bs
    have hbb : S B 2 (bs + bs) := S2_of hbs hbs
    rcases all with h | h | h
    · exact h12 _ h hbb
    · exact h23 _ hbb h
    · exact h25 _ hbb h
  obtain ⟨g, hg2, hg5⟩ := lemP
  -- (i) (2,4) present: ladder
  by_cases e24 : ∃ h, S B 2 h ∧ S B 4 h
  · obtain ⟨h, hh2, hh4⟩ := e24
    have a4 : S B 4 (h + h) := S_a hh2 hh2 (by omega) rfl
    have a6 : S B 6 (h + h) := S_a hh2 hh4 (by omega) rfl
    have a8 : S B 8 (h + h) := S_a hh4 hh4 (by omega) rfl
    have t6 : S B 6 (h + h + h) := S_a a4 hh2 (by omega) rfl
    have t8 : S B 8 (h + h + h) := S_a a4 hh4 (by omega) rfl
    have t10 : S B 10 (h + h + h) := S_a a6 hh4 (by omega) rfl
    have t12 : S B 12 (h + h + h) := S_a a8 hh4 (by omega) rfl
    exact ⟨N0 + (h + h + h + g), ladder reach
      (S_a t8 hg2 (by omega) rfl) (S_a t6 hg5 (by omega) rfl) (S_a t10 hg2 (by omega) rfl)
      (S_a t8 hg5 (by omega) rfl) (S_a t12 hg2 (by omega) rfl)⟩
  have h24 : ∀ x, S B 2 x → S B 4 x → False := fun x a b => e24 ⟨x, a, b⟩
  -- (iii') (4,6) present: Engine with s = 4, k = 13, Z = 0
  by_cases e46 : ∃ h, S B 4 h ∧ S B 6 h
  · obtain ⟨h, hh4, hh6⟩ := e46
    have g4 : S B 4 (g + g) := S_a hg2 hg2 (by omega) rfl
    have g7 : S B 7 (g + g) := S_a hg2 hg5 (by omega) rfl
    have g10 : S B 10 (g + g) := S_a hg5 hg5 (by omega) rfl
    have z10 : S B 10 (g + g + h) := S_a g4 hh6 (by omega) rfl
    have z11 : S B 11 (g + g + h) := S_a g7 hh4 (by omega) rfl
    have z13 : S B 13 (g + g + h) := S_a g7 hh6 (by omega) rfl
    have z14 : S B 14 (g + g + h) := S_a g10 hh4 (by omega) rfl
    have y8 : S B 8 (g + h) := S_a hg2 hh6 (by omega) rfl
    have E := eng413 reach l hV hl M hM bs hbs hbsL h24 h34 h45
    refine ⟨(g + g + h) + N0 + TH, ?_⟩
    intro n hn
    rcases reach (n - (g + g + h)) (by omega) with u | u | u | u | u
    · exact S_a u z14 (by omega) (by omega)
    · exact S_a u z13 (by omega) (by omega)
    · exact E n (S_a (S_add u hg2) y8 (by omega) (by omega)) (by omega)
    · exact S_a u z11 (by omega) (by omega)
    · exact S_a u z10 (by omega) (by omega)
  have h46 : ∀ x, S B 4 x → S B 6 x → False := fun x a b => e46 ⟨x, a, b⟩
  -- (iv) impossible: 3B would contain a half-line
  exfalso
  have hinv : ∀ c β β', S B 3 c → N0 + M ≤ c → B β → B β' → β ≤ M → β' ≤ M → S B 3 (c + β - β') := by
    intro c β β' c3 h1 hβ hβ' hβM hβ'M
    have b4 : S B 4 (c + β) := S_c (S_succ hβ c3) rfl (by omega)
    rcases reach (c + β - β') (by omega) with h | h | h | h | h
    · exact (h24 _ (ruleA hβ' (by omega) h) b4).elim
    · exact (h34 _ (ruleA hβ' (by omega) h) b4).elim
    · exact h
    · exact (h45 _ b4 (ruleA hβ' (by omega) h)).elim
    · exact (h46 _ b4 (ruleA hβ' (by omega) h)).elim
  have b3 : S B 3 (bs + bs + bs) := S3_of hbs hbs hbs
  have all := drift_all (fun c => S B 3 c) l hV hl M hM (N0 + M) hinv (bs + bs + bs) b3 (by omega) bs
  exact h34 _ all (S_c (S_succ hbs b3) rfl (by omega))

#print axioms erdos336_h5
