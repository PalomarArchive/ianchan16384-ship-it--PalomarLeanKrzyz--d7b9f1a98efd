module

public import Mathlib

public section

/-!
# The Krzyż coefficient problem on the open unit disk

For a holomorphic function without zeros and of modulus at most one, the
modulus of its nth Taylor coefficient at zero is at most 2/e when n ≥ 1.
The next two statements identify all equality cases and show attainment
for every such n. All conditions on a function are local to the disk.
The two parameters of modulus one allow independent rotations of the
value and of the variable raised to the nth power.

These are the three statements for comparison. Each proof belongs to
`Solution`, which is built independently of this module.
-/

/-- The modulus of every positive-order Taylor coefficient is at most 2/e. -/
theorem Krzyz.coefficient_bound (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (Metric.ball 0 1))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ 2 / Real.exp 1 := by
  sorry

/-- Equality at order n holds exactly for the indicated rotations on the open disk. -/
theorem Krzyz.equality_iff (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (Metric.ball 0 1))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ = 2 / Real.exp 1 ↔
      ∃ η ξ : ℂ, ‖η‖ = 1 ∧ ‖ξ‖ = 1 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          f z = η * Complex.exp (-((1 - ξ * z ^ n) / (1 + ξ * z ^ n))) := by
  sorry

/-- Every positive order admits an extremizer even with the strict pointwise bound. -/
theorem Krzyz.sharp_for_each_order (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ < 1) ∧
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ = 2 / Real.exp 1 := by
  sorry
