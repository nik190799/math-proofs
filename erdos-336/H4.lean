/-
  Erdős problem 336, case r = 4.

  B is a set of natural numbers (a predicate).  `S B j n` means: n is a sum of exactly j elements of B.
  Reach(4):  from some N0 on, every n is a sum of exactly 1, 2, 3 or 4 elements of B.
  Spread:    the only d dividing every difference b - b' (b' ≤ b in B) is d = 1.
  Theorem:   from some N on, every n is a sum of exactly 10 elements of B.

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

/-! ### Ladder lemma -/

theorem ladder {B : Nat → Prop} {N0 : Nat}
    (reach : ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n)
    {y : Nat} (h6 : S B 6 y) (h7 : S B 7 y) (h8 : S B 8 y) (h9 : S B 9 y) :
    ∀ n, N0 + y ≤ n → S B 10 n := by
  intro n hn
  have e : n = (n - y) + y := by omega
  rcases reach (n - y) (by omega) with h | h | h | h
  · rw [e]; exact S_add h h9
  · rw [e]; exact S_add h h8
  · rw [e]; exact S_add h h7
  · rw [e]; exact S_add h h6

theorem unbounded {B : Nat → Prop} {N0 : Nat}
    (reach : ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n) :
    ∀ K, ∃ b, B b ∧ K ≤ b := by
  intro K
  rcases reach (N0 + 4 * K) (by omega) with h | h | h | h
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩
  · obtain ⟨c, hc, _, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, by omega⟩

/-! ### Lemma E (exchange) -/

theorem lemmaE {B : Nat → Prop} {N0 : Nat}
    (reach : ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n)
    (l : List (Nat × Nat)) (hV : V B l) (hl : P l = Q l + 1)
    (h12 : ∀ x, S B 1 x → S B 2 x → False)
    (h23 : ∀ x, S B 2 x → S B 3 x → False) :
    ∀ Z n y1 y2 y3, S B 4 Z → S B 5 Z → B y1 → B y2 → B y3 → n = Z + y1 + y2 + y3 →
      9 * (N0 + 2 * (P l + Q l) + 1) + 2 * (N0 + (P l + Q l)) ≤ y1 + y2 + y3 → S B 10 n := by
  intro Z n y1 y2 y3 hZ4 hZ5 hy1 hy2 hy3 hn hT
  apply Classical.byContradiction
  intro hfail
  obtain ⟨M, hM⟩ : ∃ M, M = P l + Q l := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T, T = y1 + y2 + y3 := ⟨_, rfl⟩
  rw [← hM] at hT
  have claim1 : ∀ z1 z2 z3 b', B z1 → B z2 → B z3 → z1 + z2 + z3 = T → B b' → N0 + b' ≤ z1 + z2 →
      B (z1 + z2 - b') := by
    intro z1 z2 z3 b' hz1 hz2 hz3 hs hb' hlarge
    rcases reach (z1 + z2 - b') (by omega) with h | h | h | h
    · exact S_one.mp h
    · exfalso
      apply h23 (z1 + z2) (S2_of hz1 hz2)
      have h3 := S_succ hb' h
      have e : b' + (z1 + z2 - b') = z1 + z2 := by omega
      rw [e] at h3; exact h3
    · exfalso
      apply hfail
      have h7 : S B 7 (b' + (z3 + Z)) := S_succ hb' (S_succ hz3 hZ5)
      have h10 := S_add h h7
      have e : n = (z1 + z2 - b') + (b' + (z3 + Z)) := by omega
      rw [e]; exact h10
    · exfalso
      apply hfail
      have h6 : S B 6 (b' + (z3 + Z)) := S_succ hb' (S_succ hz3 hZ4)
      have h10 := S_add h h6
      have e : n = (z1 + z2 - b') + (b' + (z3 + Z)) := by omega
      rw [e]; exact h10
  have claim2 : ∀ β, B β → β ≤ M → ∃ α γ, B α ∧ B γ ∧ α + γ + β = T := by
    intro β hβ hβM
    by_cases c1 : N0 + β ≤ y1 + y2
    · exact ⟨y1 + y2 - β, y3, claim1 y1 y2 y3 β hy1 hy2 hy3 (by omega) hβ c1, hy3, by omega⟩
    · by_cases c2 : N0 + β ≤ y1 + y3
      · exact ⟨y1 + y3 - β, y2, claim1 y1 y3 y2 β hy1 hy3 hy2 (by omega) hβ c2, hy2, by omega⟩
      · have c3 : N0 + β ≤ y2 + y3 := by omega
        exact ⟨y2 + y3 - β, y1, claim1 y2 y3 y1 β hy2 hy3 hy1 (by omega) hβ c3, hy1, by omega⟩
  have claim3 : ∀ c β β', B c → N0 + M ≤ c → c ≤ T - M - N0 → B β → B β' → β ≤ M → β' ≤ M →
      B (c + β - β') := by
    intro c β β' hc h1 h2 hβ hβ' hβM hβ'M
    obtain ⟨α, γ, hα, hγ, hs⟩ := claim2 β hβ hβM
    have hρ := claim1 α γ β c hα hγ hβ hs hc (by omega)
    exact claim1 c β (α + γ - c) β' hc hβ hρ (by omega) hβ' (by omega)
  have step : ∀ c, B c → N0 + M + M ≤ c → c + M + M + N0 ≤ T → B (c + 1) := by
    intro c hc h1 h2
    have w := walk B B (N0 + M) (T - M - N0) M claim3 l hV (by omega) c hc (by omega) (by omega)
    have e : c + P l - Q l = c + 1 := by omega
    rw [e] at w; exact w
  obtain ⟨A, hA⟩ : ∃ A, A = N0 + 2 * M + 1 := ⟨_, rfl⟩
  have hbig : ∃ c0, B c0 ∧ c0 ≤ 4 * A ∧ A ≤ c0 := by
    rcases reach (4 * A) (by omega) with h | h | h | h
    · obtain ⟨c, hc, h1, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, h1, by omega⟩
    · obtain ⟨c, hc, h1, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, h1, by omega⟩
    · obtain ⟨c, hc, h1, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, h1, by omega⟩
    · obtain ⟨c, hc, h1, h2⟩ := big_summand _ _ h (by decide); exact ⟨c, hc, h1, by omega⟩
  obtain ⟨c0, hc0, hc0le, hc0ge⟩ := hbig
  have interval : ∀ k, c0 + k + M + M + N0 ≤ T + 1 → B (c0 + k) := by
    intro k
    induction k with
    | zero => intro _; exact hc0
    | succ k ih =>
      intro h
      have hk := ih (by omega)
      exact step (c0 + k) hk (by omega) (by omega)
  have b1 : B (4 * A) := by
    have h := interval (4 * A - c0) (by omega)
    have e : c0 + (4 * A - c0) = 4 * A := by omega
    rw [e] at h; exact h
  have b2 : B (4 * A + 1) := by
    have h := interval (4 * A + 1 - c0) (by omega)
    have e : c0 + (4 * A + 1 - c0) = 4 * A + 1 := by omega
    rw [e] at h; exact h
  have b3 : B (8 * A + 1) := by
    have h := interval (8 * A + 1 - c0) (by omega)
    have e : c0 + (8 * A + 1 - c0) = 8 * A + 1 := by omega
    rw [e] at h; exact h
  have s2 : S B 2 (8 * A + 1) := by
    have h := S2_of b1 b2
    have e : 4 * A + (4 * A + 1) = 8 * A + 1 := by omega
    rw [e] at h; exact h
  exact h12 (8 * A + 1) (S_one.mpr b3) s2

/-! ### The triple rule (one step of Lemma I) -/

theorem tri {B : Nat → Prop} {N0 : Nat}
    (reach : ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n)
    (h23 : ∀ x, S B 2 x → S B 3 x → False)
    (h34 : ∀ x, S B 3 x → S B 4 x → False)
    {n : Nat} (hfail : ¬ S B 10 n) :
    ∀ c c' z b' u, B c → B c' → B z → B b' → S B 5 u → n = c + c' + z + u → N0 + b' ≤ c + c' + z →
      ∃ d d', B d ∧ B d' ∧ d + d' + b' = c + c' + z := by
  intro c c' z b' u hc hc' hz hb' hu hn hlarge
  have h3 : S B 3 (c + c' + z) := S3_of hc hc' hz
  rcases reach (c + c' + z - b') (by omega) with h | h | h | h
  · exfalso
    have h2 := S_succ hb' h
    have e : b' + (c + c' + z - b') = c + c' + z := by omega
    rw [e] at h2
    exact h23 _ h2 h3
  · have h' : ∃ d y, B d ∧ S B 1 y ∧ c + c' + z - b' = d + y := h
    obtain ⟨d, y, hd, hy, e⟩ := h'
    exact ⟨d, y, hd, S_one.mp hy, by omega⟩
  · exfalso
    have h4 := S_succ hb' h
    have e : b' + (c + c' + z - b') = c + c' + z := by omega
    rw [e] at h4
    exact h34 _ h3 h4
  · exfalso
    apply hfail
    have h6 : S B 6 (b' + u) := S_succ hb' hu
    have h10 := S_add h h6
    have e : n = (c + c' + z - b') + (b' + u) := by omega
    rw [e]; exact h10

/-! ### Main theorem -/

theorem erdos336_h4 (B : Nat → Prop)
    (reach : ∃ N0, ∀ n, N0 ≤ n → S B 1 n ∨ S B 2 n ∨ S B 3 n ∨ S B 4 n)
    (spread : ∀ d, (∀ b b', B b → B b' → b' ≤ b → d ∣ b - b') → d = 1) :
    ∃ N, ∀ n, N ≤ n → S B 10 n := by
  obtain ⟨N0, reach⟩ := reach
  obtain ⟨l, hV, hl⟩ := bezout spread
  obtain ⟨M, hM⟩ : ∃ M, M = P l + Q l := ⟨_, rfl⟩
  obtain ⟨b0, hb0, _⟩ := unbounded reach 0
  -- Case e ≤ 2
  by_cases e23 : ∃ m, S B 2 m ∧ S B 3 m
  · obtain ⟨m, hm2, hm3⟩ := e23
    have h6 : S B 6 (m + m + m) := S_add (S_add hm2 hm2) hm2
    have h7 : S B 7 (m + m + m) := S_add (S_add hm2 hm2) hm3
    have h8 : S B 8 (m + m + m) := S_add (S_add hm2 hm3) hm3
    have h9 : S B 9 (m + m + m) := S_add (S_add hm3 hm3) hm3
    exact ⟨N0 + (m + m + m), ladder reach h6 h7 h8 h9⟩
  have h23 : ∀ x, S B 2 x → S B 3 x → False := fun x a b => e23 ⟨x, a, b⟩
  have h12 : ∀ x, S B 1 x → S B 2 x → False := by
    intro x a b
    apply h23 (b0 + x)
    · exact S_succ hb0 a
    · exact S_succ hb0 b
  have E := lemmaE reach l hV hl h12 h23
  rw [← hM] at E
  -- Case e = 3
  by_cases e34 : ∃ m, S B 3 m ∧ S B 4 m
  · obtain ⟨m, hm3, hm4⟩ := e34
    have hm3' : ∃ p x, B p ∧ S B 2 x ∧ m = p + x := hm3
    obtain ⟨p, x, hp, hx, em⟩ := hm3'
    have hx' : ∃ q y, B q ∧ S B 1 y ∧ x = q + y := hx
    obtain ⟨q, r, hq, hr1, ex⟩ := hx'
    have hr : B r := S_one.mp hr1
    have h6 : S B 6 (m + m) := S_add hm3 hm3
    have h7 : S B 7 (m + m) := S_add hm3 hm4
    have h8 : S B 8 (m + m) := S_add hm4 hm4
    refine ⟨m + m + N0 + (9 * (N0 + 2 * M + 1) + 2 * (N0 + M)), ?_⟩
    intro n hn
    apply Classical.byContradiction
    intro hfail
    have en : n = (n - (m + m)) + (m + m) := by omega
    rcases reach (n - (m + m)) (by omega) with h | h | h | h
    · apply hfail
      have hxB : B (n - (m + m)) := S_one.mp h
      exact E (p + m) n q r (n - (m + m)) (S_succ hp hm3) (S_succ hp hm4) hq hr hxB (by omega) (by omega)
    · apply hfail; rw [en]; exact S_add h h8
    · apply hfail; rw [en]; exact S_add h h7
    · apply hfail; rw [en]; exact S_add h h6
  have h34 : ∀ x, S B 3 x → S B 4 x → False := fun x a b => e34 ⟨x, a, b⟩
  -- Case e = 4
  by_cases e45 : ∃ w, S B 4 w ∧ S B 5 w
  · obtain ⟨ω, hω4, hω5⟩ := e45
    -- ω = p1 + p2 + p3 + p4
    have t1 : ∃ p x, B p ∧ S B 3 x ∧ ω = p + x := hω4
    obtain ⟨p1, x1, hp1, hx1, ep1⟩ := t1
    have t2 : ∃ p x, B p ∧ S B 2 x ∧ x1 = p + x := hx1
    obtain ⟨p2, x2, hp2, hx2, ep2⟩ := t2
    have t3 : ∃ p x, B p ∧ S B 1 x ∧ x2 = p + x := hx2
    obtain ⟨p3, p4, hp3, hp4', ep3⟩ := t3
    have hp4 : B p4 := S_one.mp hp4'
    -- ω = q1 + q2 + q3 + q4 + q5
    have u1 : ∃ q x, B q ∧ S B 4 x ∧ ω = q + x := hω5
    obtain ⟨q1, v1, hq1, hv1, eq1⟩ := u1
    have u2 : ∃ q x, B q ∧ S B 3 x ∧ v1 = q + x := hv1
    obtain ⟨q2, v2, hq2, hv2, eq2⟩ := u2
    have u3 : ∃ q x, B q ∧ S B 2 x ∧ v2 = q + x := hv2
    obtain ⟨q3, v3, hq3, hv3, eq3⟩ := u3
    have u4 : ∃ q x, B q ∧ S B 1 x ∧ v3 = q + x := hv3
    obtain ⟨q4, q5, hq4, hq5', eq4⟩ := u4
    have hq5 : B q5 := S_one.mp hq5'
    refine ⟨ω + 2 * b0 + N0 + 2 * ω + (9 * (N0 + 2 * M + 1) + 2 * (N0 + M)) + 1, ?_⟩
    intro n hn
    apply Classical.byContradiction
    intro hfail
    have h6 : S B 6 (b0 + (b0 + ω)) := S_succ hb0 (S_succ hb0 hω4)
    have h7 : S B 7 (b0 + (b0 + ω)) := S_succ hb0 (S_succ hb0 hω5)
    have en : n = (n - ω - 2 * b0) + (b0 + (b0 + ω)) := by omega
    rcases reach (n - ω - 2 * b0) (by omega) with h | h | h | h
    · apply hfail
      have hw : B (n - ω - 2 * b0) := S_one.mp h
      exact E ω n b0 b0 (n - ω - 2 * b0) hω4 hω5 hb0 hb0 hw (by omega) (by omega)
    · -- the remainder is a pair g + g'
      have hg : ∃ g y, B g ∧ S B 1 y ∧ n - ω - 2 * b0 = g + y := h
      obtain ⟨g, g', hg1, hg2', eg⟩ := hg
      have hg2 : B g' := S_one.mp hg2'
      have T := tri reach h23 h34 hfail
      obtain ⟨d1, d1', hd1, hd1', s1⟩ :=
        T g g' p1 q1 (p2 + p3 + p4 + b0 + b0) hg1 hg2 hp1 hq1 (S5_of hp2 hp3 hp4 hb0 hb0) (by omega) (by omega)
      obtain ⟨d2, d2', hd2, hd2', s2⟩ :=
        T d1 d1' p2 q2 (q1 + p3 + p4 + b0 + b0) hd1 hd1' hp2 hq2 (S5_of hq1 hp3 hp4 hb0 hb0) (by omega) (by omega)
      obtain ⟨d3, d3', hd3, hd3', s3⟩ :=
        T d2 d2' p3 q3 (q1 + q2 + p4 + b0 + b0) hd2 hd2' hp3 hq3 (S5_of hq1 hq2 hp4 hb0 hb0) (by omega) (by omega)
      obtain ⟨d4, d4', hd4, hd4', s4⟩ :=
        T d3 d3' p4 q4 (q1 + q2 + q3 + b0 + b0) hd3 hd3' hp4 hq4 (S5_of hq1 hq2 hq3 hb0 hb0) (by omega) (by omega)
      obtain ⟨d5, d5', hd5, hd5', s5⟩ :=
        T d4 d4' b0 q5 (q1 + q2 + q3 + q4 + b0) hd4 hd4' hb0 hq5 (S5_of hq1 hq2 hq3 hq4 hb0) (by omega) (by omega)
      have a3 : S B 3 (n - ω) := by
        have h3 := S3_of hb0 hd5 hd5'
        have e : b0 + d5 + d5' = n - ω := by omega
        rw [e] at h3; exact h3
      have a4 : S B 4 (n - ω) := by
        have h4 := S_add (S2_of hb0 hb0) (S2_of hg1 hg2)
        have e : b0 + b0 + (g + g') = n - ω := by omega
        rw [e] at h4; exact h4
      exact h34 _ a3 a4
    · apply hfail; rw [en]; exact S_add h h7
    · apply hfail; rw [en]; exact S_add h h6
  have h45 : ∀ x, S B 4 x → S B 5 x → False := fun x a b => e45 ⟨x, a, b⟩
  -- Case e ≥ 5: impossible
  exfalso
  have hinvF : ∀ c β β', (S B 2 c ∨ S B 4 c) → N0 + M ≤ c → B β → B β' → β ≤ M → β' ≤ M →
      (S B 2 (c + β - β') ∨ S B 4 (c + β - β')) := by
    intro c β β' hc h1 hβ hβ' hβM hβ'M
    rcases hc with h2 | h4
    · have e : β' + (c + β - β') = β + c := by omega
      rcases reach (c + β - β') (by omega) with h | h | h | h
      · exfalso
        have a := S_succ hβ' h
        rw [e] at a
        exact h23 _ a (S_succ hβ h2)
      · exact Or.inl h
      · exfalso
        have a := S_succ hβ' h
        rw [e] at a
        exact h34 _ (S_succ hβ h2) a
      · exact Or.inr h
    · have e : β' + (c - β') = c := by omega
      have e' : β + (c - β') = c + β - β' := by omega
      rcases reach (c - β') (by omega) with h | h | h | h
      · left
        have a := S_succ hβ h
        rw [e'] at a; exact a
      · exfalso
        have a := S_succ hβ' h
        rw [e] at a
        exact h34 _ a h4
      · right
        have a := S_succ hβ h
        rw [e'] at a; exact a
      · exfalso
        have a := S_succ hβ' h
        rw [e] at a
        exact h45 _ h4 a
  have stepF : ∀ c, (S B 2 c ∨ S B 4 c) → N0 + M + M ≤ c → (S B 2 (c + 1) ∨ S B 4 (c + 1)) := by
    intro c hc h1
    have w := walk B (fun c => S B 2 c ∨ S B 4 c) (N0 + M) (c + M) M
      (fun c β β' hc h1 _ hβ hβ' a b => hinvF c β β' hc h1 hβ hβ' a b) l hV (by omega) c hc (by omega) (by omega)
    have e : c + P l - Q l = c + 1 := by omega
    rw [e] at w; exact w
  obtain ⟨b, hb, hbig⟩ := unbounded reach (N0 + M + M)
  have allF : ∀ k, (S B 2 (b + b + k) ∨ S B 4 (b + b + k)) := by
    intro k
    induction k with
    | zero =>
      have h0 : S B 2 (b + b) := S2_of hb hb
      exact Or.inl h0
    | succ k ih => exact stepF (b + b + k) ih (by omega)
  have h3 : S B 3 (b + b + b) := S3_of hb hb hb
  rcases allF b with h | h
  · exact h23 _ h h3
  · exact h34 _ h3 h

#print axioms erdos336_h4
