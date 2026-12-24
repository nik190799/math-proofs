import TwoLists
open Finset
/- The requested statements, restated from scratch, with the edge sum written out. -/
example {V ι : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype ι] (R : ι → Finset V)
    (hjam : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → ∃ i, Disjoint I (R i))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    1 ≤ (2:ℝ) ^ ((∑ u, ∑ v, if G.Adj u v then w u * w v else 0) / 2) *
      ∑ i, (4:ℝ) ^ (-(∑ v ∈ R i, w v)) := TwoLists.weighted_jam G R hjam w hw
example : ∀ (M N b : ℕ) (A : Fin M → Finset ℕ) (B : Fin N → Finset ℕ)
    (_ : ∀ i, (A i).card = 2) (_ : ∀ j, (B j).card = b)
    (_ : ¬ ∃ (f : Fin M → ℕ) (g : Fin N → ℕ),
      (∀ i, f i ∈ A i) ∧ (∀ j, g j ∈ B j) ∧ ∀ i j, f i ≠ g j),
    (b : ℝ)^2 ≤ (M : ℝ) * Real.logb 2 N := TwoLists.two_lists_bound
example : ∀ k t : ℕ, 1 ≤ k → 1 ≤ t →
    ∃ (A : Fin (k * t^2) → Finset ℕ) (B : Fin (2^k) → Finset ℕ),
      (∀ i, (A i).card = 2) ∧ (∀ j, (B j).card = k * t) ∧
      ¬ ∃ (f : Fin (k * t^2) → ℕ) (g : Fin (2^k) → ℕ),
        (∀ i, f i ∈ A i) ∧ (∀ j, g j ∈ B j) ∧ ∀ i j, f i ≠ g j := TwoLists.two_lists_sharp
#print axioms TwoLists.weighted_jam
#print axioms TwoLists.two_lists_bound
#print axioms TwoLists.two_lists_sharp
