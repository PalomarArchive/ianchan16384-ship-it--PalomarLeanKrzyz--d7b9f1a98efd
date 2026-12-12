module

public import Krzyz

public section

/-!
# Proofs of the Krzyż bound, its equality cases, and sharpness

The first two results use the coefficient and rigidity theorem in
`Krzyz.Conclusion`. The third uses the explicit model with both rotations
equal to one. Each statement uses only standard Mathlib definitions.
-/

/-- The modulus of every positive-order Taylor coefficient is at most 2/e. -/
theorem Krzyz.coefficient_bound (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (Metric.ball 0 1))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ 2 / Real.exp 1 := by
  exact Krzyz.StatementCheck.truthMines_coefficient_bound f hd
    (fun z hz => (h z hz).1) (fun z hz => (h z hz).2) n hn

/-- Equality at order n holds exactly for the indicated rotations on the open disk. -/
theorem Krzyz.equality_iff (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (Metric.ball 0 1))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ = 2 / Real.exp 1 ↔
      ∃ η ξ : ℂ, ‖η‖ = 1 ∧ ‖ξ‖ = 1 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          f z = η * Complex.exp (-((1 - ξ * z ^ n) / (1 + ξ * z ^ n))) := by
  exact (Krzyz.StatementCheck.coefficient_and_equality_of_norm_le_one f hd
    (fun z hz => (h z hz).1) (fun z hz => (h z hz).2) n hn).2

/-- Every positive order admits an extremizer even with the strict pointwise bound. -/
theorem Krzyz.sharp_for_each_order (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ < 1) ∧
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ = 2 / Real.exp 1 := by
  have h := Krzyz.model_admissible hn (η := 1) (ξ := 1) (by simp) (by simp)
  exact ⟨Krzyz.model n 1 1, h.1, h.2,
    Krzyz.norm_coeff_model hn (η := 1) (ξ := 1) (by simp) (by simp)⟩
