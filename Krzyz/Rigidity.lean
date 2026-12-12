module

public import Krzyz.RadialComparison

/-! # Herglotz moments, equality rigidity and periodized pairings -/

@[expose] public section

set_option maxHeartbeats 1600000

noncomputable section Replay_HerglotzMoments
namespace Krzyz.HerglotzMoments
open Complex MeasureTheory Metric Set
open scoped ComplexConjugate Real Topology
def angleArc : Set ℝ := Icc 0 (2 * π)
def angularMean (G : ℝ → ℂ) : ℂ := (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ θ in angleArc, G θ
def radialMoment (H : ℂ → ℂ) (r : ℝ) (k : ℕ) : ℂ :=
  angularMean fun θ => ((H (circleMap 0 r θ)).re : ℂ) * (circleMap 0 1 θ)⁻¹ ^ k
theorem circleMap_scale (r θ : ℝ) : circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by
  simp [circleMap]
theorem circleMap_ne_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) : circleMap 0 r θ ≠ 0 := by
  intro hz
  have h := norm_circleMap_zero r θ
  rw [hz, norm_zero, abs_of_pos hr] at h
  exact hr.ne' h.symm
theorem circleMap_unit_conj (θ : ℝ) :
    conj (circleMap 0 1 θ) = (circleMap 0 1 θ)⁻¹ := by
  have hs : Complex.normSq (circleMap 0 1 θ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_circleMap_zero, abs_one, one_pow]
  simp only [Complex.inv_def, hs, inv_one, Complex.ofReal_one, mul_one]
theorem closedBall_subset_disk {r : ℝ} (hr₁ : r < 1) : closedBall (0 : ℂ) r ⊆ disk := by
  intro z hz
  rw [mem_closedBall, dist_zero_right] at hz
  exact mem_disk.mpr (hz.trans_lt hr₁)
theorem angularMean_conj (G : ℝ → ℂ) :
    angularMean (fun θ => conj (G θ)) = conj (angularMean G) := by
  simp only [angularMean, integral_conj, map_mul, Complex.conj_ofReal]
theorem angularMean_add {F G : ℝ → ℂ} (hF : IntegrableOn F angleArc)
    (hG : IntegrableOn G angleArc) :
    angularMean (fun θ => F θ + G θ) = angularMean F + angularMean G := by
  simp only [angularMean, integral_add hF hG, mul_add]
theorem angularMean_div (F : ℝ → ℂ) (c : ℂ) :
    angularMean (fun θ => F θ / c) = angularMean F / c := by
  simp only [angularMean, div_eq_mul_inv, integral_mul_const, mul_assoc]
theorem analyticAngularMoment_eq_coeff {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (k : ℕ) :
    angularMean (fun θ => H (circleMap 0 r θ) * (circleMap 0 1 θ)⁻¹ ^ k) =
      (r : ℂ) ^ k * coeff k H := by
  have hD : DiffContOnCl ℂ H (ball 0 r) :=
    (hH.mono (closure_ball_subset_closedBall.trans (closedBall_subset_disk hr₁))).diffContOnCl
  have hC : (2 * (π : ℂ) * I)⁻¹ * (∫ θ in angleArc,
        (circleMap 0 r θ * I) * ((1 / (circleMap 0 r θ) ^ (k + 1)) * H (circleMap 0 r θ))) =
      coeff k H := by
    simpa only [angleArc, CoefficientProjectionFlow.extract, circleIntegral_def_Icc,
      deriv_circleMap, smul_eq_mul] using CoefficientProjectionFlow.extract_eq_coeff hr k hD
  have hI : (2 * (π : ℂ) * I)⁻¹ * I = (2 * (π : ℂ))⁻¹ := by
    rw [mul_inv_rev]
    calc
      _ = (I⁻¹ * I) * (2 * (π : ℂ))⁻¹ := by ring
      _ = _ := by rw [inv_mul_cancel₀ Complex.I_ne_zero, one_mul]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  calc
    _ = ∫ θ in angleArc, (2 * (π : ℂ))⁻¹ *
        (H (circleMap 0 r θ) * (circleMap 0 1 θ)⁻¹ ^ k) := by
      rw [angularMean, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, integral_const_mul]
    _ = ∫ θ in angleArc, ((r : ℂ) ^ k * (2 * (π : ℂ) * I)⁻¹) *
        ((circleMap 0 r θ * I) * ((1 / (circleMap 0 r θ) ^ (k + 1)) * H (circleMap 0 r θ))) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro θ _
      let z := circleMap 0 r θ
      let ζ := circleMap 0 1 θ
      have hz : z ≠ 0 := circleMap_ne_zero hr θ
      have heq : (r : ℂ) * ζ = z := (circleMap_scale r θ).symm
      have hweight : (r : ℂ) ^ k * z⁻¹ ^ k = ζ⁻¹ ^ k := by
        rw [← mul_pow, ← heq, mul_inv_rev]
        congr 1
        calc
          _ = ((r : ℂ) * (r : ℂ)⁻¹) * ζ⁻¹ := by ring
          _ = _ := by rw [mul_inv_cancel₀ hr0, one_mul]
      have hrec : 1 / z ^ (k + 1) = z⁻¹ ^ k * z⁻¹ := by
        rw [one_div, ← inv_pow, pow_succ]
      have hpoint : (z * I) * ((1 / z ^ (k + 1)) * H z) = I * (z⁻¹ ^ k * H z) := by
        rw [hrec]
        calc
          _ = (z * z⁻¹) * (I * (z⁻¹ ^ k * H z)) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hz, one_mul]
      change (2 * (π : ℂ))⁻¹ * (H z * ζ⁻¹ ^ k) =
        ((r : ℂ) ^ k * (2 * (π : ℂ) * I)⁻¹) * ((z * I) * ((1 / z ^ (k + 1)) * H z))
      rw [hpoint, ← hweight, ← hI]
      ring
    _ = _ := by rw [integral_const_mul, mul_assoc, hC]
theorem positiveAngularMoment_eq_zero {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {k : ℕ} (hk : 0 < k) :
    angularMean (fun θ => H (circleMap 0 r θ) * (circleMap 0 1 θ) ^ k) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let F (z : ℂ) := z ^ m * H z
  have hF : DiffContOnCl ℂ F (ball 0 r) :=
    (((differentiableOn_id.pow m).mul hH).mono
      (closure_ball_subset_closedBall.trans (closedBall_subset_disk hr₁))).diffContOnCl
  have hzero : ∫ θ in angleArc, (circleMap 0 r θ * I) *
      ((circleMap 0 r θ) ^ m * H (circleMap 0 r θ)) = 0 := by
    simpa only [angleArc, F, circleIntegral_def_Icc, deriv_circleMap, smul_eq_mul] using
      hF.circleIntegral_eq_zero hr.le
  let c : ℂ := (r : ℂ) ^ (m + 1) * I
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ hr0) Complex.I_ne_zero
  have hInt : c * (∫ θ in angleArc, H (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (m + 1)) = 0 := by
    calc
      _ = ∫ θ in angleArc, (circleMap 0 r θ * I) *
          ((circleMap 0 r θ) ^ m * H (circleMap 0 r θ)) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Icc
        intro θ _
        simp only [c, circleMap_scale r θ, mul_pow, pow_succ]
        ring
      _ = 0 := hzero
  rw [angularMean, (mul_eq_zero.mp hInt).resolve_left hc, mul_zero]
theorem radialMoment_split {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (k : ℕ) :
    radialMoment H r k =
      (angularMean (fun θ => H (circleMap 0 r θ) * (circleMap 0 1 θ)⁻¹ ^ k) +
        conj (angularMean (fun θ => H (circleMap 0 r θ) * (circleMap 0 1 θ) ^ k))) / 2 := by
  let F (θ : ℝ) := H (circleMap 0 r θ) * (circleMap 0 1 θ)⁻¹ ^ k
  let G (θ : ℝ) := H (circleMap 0 r θ) * (circleMap 0 1 θ) ^ k
  have hHc : ContinuousOn (fun θ => H (circleMap 0 r θ)) angleArc := by
    apply hH.continuousOn.comp (continuous_circleMap 0 r).continuousOn
    intro θ _
    rw [mem_disk, norm_circleMap_zero, abs_of_pos hr]
    exact hr₁
  have hInv : ContinuousOn (fun θ => (circleMap 0 1 θ)⁻¹) angleArc :=
    (continuous_circleMap 0 1).continuousOn.inv₀ (fun θ _ => circleMap_ne_zero zero_lt_one θ)
  have hF : ContinuousOn F angleArc := hHc.mul (hInv.pow k)
  have hG : ContinuousOn G angleArc := hHc.mul ((continuous_circleMap 0 1).continuousOn.pow k)
  have hconjG : ContinuousOn (fun θ => conj (G θ)) angleArc :=
    Complex.continuous_conj.comp_continuousOn hG
  have hFint : IntegrableOn F angleArc := hF.integrableOn_compact isCompact_Icc
  have hGint : IntegrableOn (fun θ => conj (G θ)) angleArc := hconjG.integrableOn_compact isCompact_Icc
  have he (θ : ℝ) : ((H (circleMap 0 r θ)).re : ℂ) * (circleMap 0 1 θ)⁻¹ ^ k =
      (F θ + conj (G θ)) / 2 := by
    simp only [F, G, Complex.re_eq_add_conj, map_mul, map_pow, circleMap_unit_conj]
    ring
  unfold radialMoment
  simp_rw [he]
  rw [angularMean_div, angularMean_add hFint hGint, angularMean_conj]
theorem radialMoment_pos {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {k : ℕ} (hk : 0 < k) :
    radialMoment H r k = (r : ℂ) ^ k * coeff k H / 2 := by
  rw [radialMoment_split hH hr hr₁, analyticAngularMoment_eq_coeff hH hr hr₁,
    positiveAngularMoment_eq_zero hH hr hr₁ hk, map_zero, add_zero]
theorem radialMoment_zero {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) : radialMoment H r 0 = ((H 0).re : ℂ) := by
  have hzero : angularMean (fun θ => H (circleMap 0 r θ)) = H 0 := by
    simpa only [pow_zero, mul_one, one_mul, coeff, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] using analyticAngularMoment_eq_coeff hH hr hr₁ 0
  rw [radialMoment_split hH hr hr₁]
  simp only [pow_zero, mul_one, hzero]
  exact (Complex.re_eq_add_conj _).symm
theorem radialDensity_mean {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    (2 * π)⁻¹ * (∫ θ in angleArc, (H (circleMap 0 r θ)).re) = (H 0).re := by
  have h := congrArg Complex.re (radialMoment_zero hH hr hr₁)
  simpa only [radialMoment, angularMean, pow_zero, mul_one, integral_complex_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re] using h
end Krzyz.HerglotzMoments
end Replay_HerglotzMoments
noncomputable section Replay_HerglotzConcentration
namespace Krzyz.HerglotzConcentration
open Complex Filter HerglotzMoments MeasureTheory Metric Set
open scoped Real Topology
theorem exists_error_majorant {s : Set ℝ} (hs : IsCompact s) {q : ℝ → ℝ} {E : ℝ → ℂ}
    (hq : Continuous q) (hE : Continuous E) (hq0 : ∀ x ∈ s, 0 ≤ q x)
    (hzeros : ∀ x ∈ s, q x = 0 → E x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, ‖E x‖ ≤ δ + C * q x := by
  let A := s ∩ {x | δ ≤ ‖E x‖}
  have hA : IsCompact A := hs.inter_right (isClosed_le continuous_const hE.norm)
  have hpos (x : ℝ) (hx : x ∈ A) : 0 < q x := by
    refine lt_of_le_of_ne (hq0 x hx.1) ?_
    intro h
    have hbound := hx.2
    change δ ≤ ‖E x‖ at hbound
    rw [hzeros x hx.1 h.symm, norm_zero] at hbound
    exact (not_le_of_gt hδ) hbound
  obtain ⟨m, hm, hmin⟩ := hA.exists_forall_le' hq.continuousOn hpos
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hE.continuousOn
  let C := max B 0 / m
  have hC : 0 ≤ C := div_nonneg (le_max_right _ _) hm.le
  refine ⟨C, hC, fun x hx => ?_⟩
  by_cases hlarge : δ ≤ ‖E x‖
  · calc
      ‖E x‖ ≤ B := hB x hx
      _ ≤ max B 0 := le_max_left _ _
      _ = C * m := (div_mul_cancel₀ _ hm.ne').symm
      _ ≤ C * q x := mul_le_mul_of_nonneg_left (hmin x ⟨hx, hlarge⟩) hC
      _ ≤ δ + C * q x := by linarith
  · have hqC := mul_nonneg hC (hq0 x hx)
    linarith [lt_of_not_ge hlarge]
theorem tendsto_weighted_error {ι : Type*} {l : Filter ι} {s : Set ℝ} (hs : IsCompact s)
    {ρ : ι → ℝ → ℝ} (hρc : ∀ i, ContinuousOn (ρ i) s) (hρ0 : ∀ i, ∀ x ∈ s, 0 ≤ ρ i x)
    {M : ℝ} (hM : 0 ≤ M) (hMass : ∀ i, (∫ x in s, ρ i x) ≤ M)
    {q : ℝ → ℝ} {E : ℝ → ℂ} (hq : Continuous q) (hE : Continuous E)
    (hq0 : ∀ x ∈ s, 0 ≤ q x) (hzeros : ∀ x ∈ s, q x = 0 → E x = 0)
    (ht : Tendsto (fun i => ∫ x in s, ρ i x * q x) l (𝓝 0)) :
    Tendsto (fun i => ∫ x in s, (ρ i x : ℂ) * E x) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  let δ := (ε / 2) / (M + 1)
  have hM₁ : 0 < M + 1 := by linarith
  have hδ : 0 < δ := div_pos (by linarith) hM₁
  obtain ⟨C, hC, hmaj⟩ := exists_error_majorant hs hq hE hq0 hzeros hδ
  let η := (ε / 2) / (C + 1)
  have hC₁ : 0 < C + 1 := by linarith
  have hη : 0 < η := div_pos (by linarith) hC₁
  have hsmall : ∀ᶠ i in l, (∫ x in s, ρ i x * q x) < η := ht.eventually (Iio_mem_nhds hη)
  have hae : ∀ᵐ x ∂(volume.restrict s), x ∈ s := ae_restrict_mem hs.measurableSet
  filter_upwards [hsmall] with i hi
  rw [dist_zero_right]
  have hnorm : ∀ᵐ x ∂(volume.restrict s), ‖(ρ i x : ℂ) * E x‖ ≤
      δ * ρ i x + C * (ρ i x * q x) := hae.mono fun x hx => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ0 i x hx)]
    calc
      ρ i x * ‖E x‖ ≤ ρ i x * (δ + C * q x) := mul_le_mul_of_nonneg_left (hmaj x hx) (hρ0 i x hx)
      _ = _ := by ring
  have hIntL : IntegrableOn (fun x => ‖(ρ i x : ℂ) * E x‖) s :=
    (((Complex.continuous_ofReal.comp_continuousOn (hρc i)).mul hE.continuousOn).norm).integrableOn_compact hs
  have hIntδ : IntegrableOn (fun x => δ * ρ i x) s := ((hρc i).const_mul δ).integrableOn_compact hs
  have hIntC : IntegrableOn (fun x => C * (ρ i x * q x)) s :=
    (((hρc i).mul hq.continuousOn).const_mul C).integrableOn_compact hs
  have hIq0 : 0 ≤ ∫ x in s, ρ i x * q x :=
    integral_nonneg_of_ae (hae.mono fun x hx => mul_nonneg (hρ0 i x hx) (hq0 x hx))
  have hA : δ * (∫ x in s, ρ i x) ≤ ε / 2 := by
    calc
      δ * (∫ x in s, ρ i x) ≤ δ * M := mul_le_mul_of_nonneg_left (hMass i) hδ.le
      _ ≤ δ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = _ := div_mul_cancel₀ _ hM₁.ne'
  have hB : C * (∫ x in s, ρ i x * q x) < ε / 2 := by
    calc
      C * (∫ x in s, ρ i x * q x) ≤ (C + 1) * (∫ x in s, ρ i x * q x) :=
        mul_le_mul_of_nonneg_right (by linarith) hIq0
      _ < (C + 1) * η := mul_lt_mul_of_pos_left hi hC₁
      _ = _ := by rw [mul_comm]; exact div_mul_cancel₀ _ hC₁.ne'
  calc
    ‖∫ x in s, (ρ i x : ℂ) * E x‖ ≤ ∫ x in s, ‖(ρ i x : ℂ) * E x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x in s, δ * ρ i x + C * (ρ i x * q x) := integral_mono_ae hIntL (hIntδ.add hIntC) hnorm
    _ = δ * (∫ x in s, ρ i x) + C * (∫ x in s, ρ i x * q x) := by
      rw [integral_add hIntδ hIntC, integral_const_mul, integral_const_mul]
    _ < ε := by linarith
def siteWeight (sites : Finset ℂ) (i x : ℂ) : ℝ := by
  classical
  exact ∏ j ∈ sites.erase i, dist x j / dist i j
theorem continuous_siteWeight (sites : Finset ℂ) (i : ℂ) : Continuous (siteWeight sites i) := by
  classical
  unfold siteWeight
  apply continuous_finsetProd
  intro j _
  exact (continuous_id.dist continuous_const).div_const _
theorem siteWeight_nonneg (sites : Finset ℂ) (i x : ℂ) : 0 ≤ siteWeight sites i x := by
  classical
  unfold siteWeight
  exact Finset.prod_nonneg fun _ _ => div_nonneg dist_nonneg dist_nonneg
theorem siteWeight_at (sites : Finset ℂ) (i : ℂ) {x : ℂ} (hx : x ∈ sites) :
    siteWeight sites i x = if x = i then 1 else 0 := by
  classical
  unfold siteWeight
  by_cases h : x = i
  · subst x
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro j hj
    exact div_self (dist_ne_zero.mpr (Finset.ne_of_mem_erase hj).symm)
  · rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, hx⟩) (by simp)
theorem exists_weight_subsequence {ι : Type*} [Fintype ι] (a : ℕ → ι → ℝ) (B : ι → ℝ)
    (ha : ∀ j i, a j i ∈ Icc 0 (B i)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, Tendsto (fun j => a (φ j) i) atTop (𝓝 (w i)) := by
  let K : Set (ι → ℝ) := Set.pi Set.univ (fun i => Icc 0 (B i))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hamem : ∀ j, a j ∈ K := fun j i _ => ha j i
  obtain ⟨w, hw, φ, hφ, hwlim⟩ := hK.tendsto_subseq hamem
  exact ⟨w, fun i => (hw i trivial).1, φ, hφ, fun i => (tendsto_pi_nhds.1 hwlim) i⟩
theorem exists_finite_weights {s : Set ℝ} (hs : IsCompact s) (sites : Finset ℂ)
    {ρ : ℕ → ℝ → ℝ} (hρc : ∀ j, ContinuousOn (ρ j) s) (hρ0 : ∀ j, ∀ x ∈ s, 0 ≤ ρ j x)
    {M : ℝ} (hM : 0 ≤ M) (hMass : ∀ j, (∫ x in s, ρ j x) ≤ M)
    {ζ : ℝ → ℂ} (hζ : Continuous ζ) {q : ℝ → ℝ} (hq : Continuous q)
    (hq0 : ∀ x ∈ s, 0 ≤ q x) (hzeros : ∀ x ∈ s, q x = 0 → ζ x ∈ sites)
    (ht : Tendsto (fun j => ∫ x in s, ρ j x * q x) atTop (𝓝 0)) :
    ∃ w : sites → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ (g : ℂ → ℂ) (L : ℂ), Continuous (g ∘ ζ) →
        Tendsto (fun j => ∫ x in s, (ρ j x : ℂ) * g (ζ x)) atTop (𝓝 L) →
        (∑ i : sites, (w i : ℂ) * g i.1) = L := by
  classical
  let W (i : sites) (x : ℝ) : ℝ := siteWeight sites i.1 (ζ x)
  let a (j : ℕ) (i : sites) : ℝ := ∫ x in s, ρ j x * W i x
  have hWc (i : sites) : Continuous (W i) := (continuous_siteWeight sites i.1).comp hζ
  have hW0 (i : sites) (x : ℝ) : 0 ≤ W i x := siteWeight_nonneg sites i.1 (ζ x)
  have hBound (i : sites) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ s, W i x ≤ B := by
    obtain ⟨D, hD⟩ := hs.exists_bound_of_continuousOn (hWc i).continuousOn
    refine ⟨max D 0, le_max_right _ _, fun x hx => ?_⟩
    simpa only [Real.norm_of_nonneg (hW0 i x)] using (hD x hx).trans (le_max_left D 0)
  choose B hB0 hB using hBound
  have hae : ∀ᵐ x ∂(volume.restrict s), x ∈ s := ae_restrict_mem hs.measurableSet
  have ha (j : ℕ) (i : sites) : a j i ∈ Icc 0 (B i * M) := by
    constructor
    · exact integral_nonneg_of_ae (hae.mono fun x hx => mul_nonneg (hρ0 j x hx) (hW0 i x))
    · have hL : IntegrableOn (fun x => ρ j x * W i x) s :=
        ((hρc j).mul (hWc i).continuousOn).integrableOn_compact hs
      have hR : IntegrableOn (fun x => B i * ρ j x) s := ((hρc j).const_mul (B i)).integrableOn_compact hs
      calc
        a j i ≤ ∫ x in s, B i * ρ j x := integral_mono_ae hL hR (hae.mono fun x hx => by
          change ρ j x * W i x ≤ B i * ρ j x
          rw [mul_comm (B i)]
          exact mul_le_mul_of_nonneg_left (hB i x hx) (hρ0 j x hx))
        _ = B i * (∫ x in s, ρ j x) := integral_const_mul _ _
        _ ≤ B i * M := mul_le_mul_of_nonneg_left (hMass j) (hB0 i)
  obtain ⟨w, hw, φ, hφ, hlim⟩ := exists_weight_subsequence a (fun i => B i * M) ha
  refine ⟨w, hw, fun g L hg hL => ?_⟩
  let E (x : ℝ) : ℂ := g (ζ x) - ∑ i : sites, (W i x : ℂ) * g i.1
  have hEc : Continuous E := hg.sub (continuous_finsetSum Finset.univ (fun i _ =>
    (Complex.continuous_ofReal.comp (hWc i)).mul continuous_const))
  have hEzero (x : ℝ) (hx : x ∈ s) (hqx : q x = 0) : E x = 0 := by
    let b : sites := ⟨ζ x, hzeros x hx hqx⟩
    unfold E
    rw [Finset.sum_eq_single b]
    · simp [W, b, siteWeight_at sites (ζ x) (hzeros x hx hqx)]
    · intro i _ hi
      have hne : ζ x ≠ i.1 := fun he => hi (Subtype.ext he.symm)
      simp [W, siteWeight_at sites i.1 (hzeros x hx hqx), hne]
    · simp
  have hErr := tendsto_weighted_error hs hρc hρ0 hM hMass hq hEc hq0 hEzero ht
  have hEq (j : ℕ) : (∫ x in s, (ρ j x : ℂ) * E x) =
      (∫ x in s, (ρ j x : ℂ) * g (ζ x)) - ∑ i : sites, (a j i : ℂ) * g i.1 := by
    let term (i : sites) (x : ℝ) : ℂ := (ρ j x : ℂ) * (W i x : ℂ) * g i.1
    have hρcc := Complex.continuous_ofReal.comp_continuousOn (hρc j)
    have hfirst : IntegrableOn (fun x => (ρ j x : ℂ) * g (ζ x)) s :=
      (hρcc.mul hg.continuousOn).integrableOn_compact hs
    have hterm (i : sites) : ContinuousOn (term i) s :=
      (hρcc.mul (Complex.continuous_ofReal.comp (hWc i)).continuousOn).mul continuousOn_const
    have hsum : IntegrableOn (fun x => ∑ i : sites, term i x) s :=
      (continuousOn_finsetSum Finset.univ (fun i _ => hterm i)).integrableOn_compact hs
    have hTermIntegral (i : sites) : (∫ x in s, term i x) = (a j i : ℂ) * g i.1 := by
      simp only [term, integral_mul_const, ← Complex.ofReal_mul, integral_complex_ofReal, a]
    calc
      _ = ∫ x in s, ((ρ j x : ℂ) * g (ζ x) - ∑ i : sites, term i x) := by
        apply setIntegral_congr_fun hs.measurableSet
        intro x _
        simp only [E, term, mul_sub, Finset.mul_sum, mul_assoc]
      _ = _ := by
        rw [integral_sub hfirst hsum,
          integral_finsetSum Finset.univ (fun i _ => (hterm i).integrableOn_compact hs)]
        simp_rw [hTermIntegral]
  have hsumlim : Tendsto (fun j => ∑ i : sites, (a (φ j) i : ℂ) * g i.1) atTop
      (𝓝 (∑ i : sites, (w i : ℂ) * g i.1)) := by
    apply tendsto_finsetSum
    intro i _
    exact ((Complex.continuous_ofReal.tendsto (w i)).comp (hlim i)).mul tendsto_const_nhds
  have hErrSub := hErr.comp hφ.tendsto_atTop
  have hLimSub := (hL.comp hφ.tendsto_atTop).sub hsumlim
  have hEqLimit : L - (∑ i : sites, (w i : ℂ) * g i.1) = 0 := by
    apply tendsto_nhds_unique hLimSub
    simpa only [Function.comp_def, hEq] using hErrSub
  exact (sub_eq_zero.mp hEqLimit).symm
theorem exists_radial_sequence :
    ∃ r : ℕ → ℝ, (∀ j, r j ∈ Ioo 0 1) ∧ Tendsto r atTop (𝓝[Ioo 0 1] 1) := by
  let r (j : ℕ) : ℝ := 1 - ((j : ℝ) + 2)⁻¹
  have hr (j : ℕ) : r j ∈ Ioo 0 1 := by
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hgt : 1 < (j : ℝ) + 2 := by linarith
    exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt),
      sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans hgt))⟩
  have hInv : Tendsto (fun j : ℕ => ((j : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hOrd : Tendsto r atTop (𝓝 1) := by
    simpa only [r, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hInv
  exact ⟨r, hr, tendsto_nhdsWithin_iff.mpr ⟨hOrd, Eventually.of_forall hr⟩⟩
theorem exists_radial_masses {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    (hPos : ∀ z ∈ disk, 0 < (H z).re) (sites : Finset ℂ) {q : ℝ → ℝ}
    (hq : Continuous q) (hq0 : ∀ θ ∈ HerglotzMoments.angleArc, 0 ≤ q θ)
    (hzeros : ∀ θ ∈ HerglotzMoments.angleArc, q θ = 0 → circleMap 0 1 θ ∈ sites)
    (ht : Tendsto (fun r : ℝ => (2 * π)⁻¹ *
      ∫ θ in HerglotzMoments.angleArc, (H (circleMap 0 r θ)).re * q θ)
      (𝓝[Ioo 0 1] 1) (𝓝 0)) :
    ∃ w : sites → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i : sites, w i) = (H 0).re ∧
      ∀ k > 0, (∑ i : sites, (w i : ℂ) * i.1⁻¹ ^ k) = coeff k H / 2 := by
  classical
  obtain ⟨r, hr, hrlim⟩ := exists_radial_sequence
  let ρ (j : ℕ) (θ : ℝ) : ℝ := (2 * π)⁻¹ * (H (circleMap 0 (r j) θ)).re
  have hz (j : ℕ) (θ : ℝ) : circleMap 0 (r j) θ ∈ disk := by
    rw [mem_disk, norm_circleMap_zero, abs_of_pos (hr j).1]
    exact (hr j).2
  have hρc (j : ℕ) : ContinuousOn (ρ j) angleArc := by
    apply ContinuousOn.const_mul
    exact Complex.continuous_re.comp_continuousOn
      (hH.continuousOn.comp (continuous_circleMap 0 (r j)).continuousOn (fun θ _ => hz j θ))
  have hρ0 (j : ℕ) (θ : ℝ) (_ : θ ∈ angleArc) : 0 ≤ ρ j θ :=
    mul_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two Real.pi_pos.le)) (hPos _ (hz j θ)).le
  have hM : 0 ≤ (H 0).re := (hPos 0 (by simp [mem_disk])).le
  have hMass (j : ℕ) : (∫ θ in angleArc, ρ j θ) ≤ (H 0).re := by
    rw [show (fun θ => ρ j θ) = (fun θ => (2 * π)⁻¹ * (H (circleMap 0 (r j) θ)).re) from rfl,
      integral_const_mul, radialDensity_mean hH (hr j).1 (hr j).2]
  have hTest (j : ℕ) : (∫ θ in angleArc, ρ j θ * q θ) =
      (2 * π)⁻¹ * ∫ θ in angleArc, (H (circleMap 0 (r j) θ)).re * q θ := by
    simp only [ρ, mul_assoc, integral_const_mul]
  have htρ : Tendsto (fun j => ∫ θ in angleArc, ρ j θ * q θ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hTest] using ht.comp hrlim
  obtain ⟨w, hw, hRep⟩ := exists_finite_weights (s := angleArc) isCompact_Icc sites hρc hρ0 hM hMass
    (continuous_circleMap 0 1) hq hq0 hzeros htρ
  have hMoment (j k : ℕ) : (∫ θ in angleArc, (ρ j θ : ℂ) * (circleMap 0 1 θ)⁻¹ ^ k) =
      radialMoment H (r j) k := by
    simp only [ρ, radialMoment, angularMean, Complex.ofReal_mul, mul_assoc, integral_const_mul]
  have hMconst : Tendsto (fun j => ∫ θ in angleArc, (ρ j θ : ℂ) * (1 : ℂ)) atTop
      (𝓝 ((H 0).re : ℂ)) := by
    have he (j : ℕ) : (∫ θ in angleArc, (ρ j θ : ℂ) * (1 : ℂ)) = ((H 0).re : ℂ) := by
      simpa only [pow_zero, radialMoment_zero hH (hr j).1 (hr j).2] using hMoment j 0
    simp only [he]
    exact tendsto_const_nhds
  have hWconst := congrArg Complex.re (hRep (fun _ => 1) ((H 0).re : ℂ) continuous_const hMconst)
  refine ⟨w, hw, ?_, fun k hk => ?_⟩
  · simpa only [mul_one, Complex.re_sum, Complex.ofReal_re] using hWconst
  · have hInv : Continuous ((fun z : ℂ => z⁻¹ ^ k) ∘ circleMap 0 1) := by
      apply Continuous.pow
      exact (continuous_circleMap 0 1).inv₀ fun θ he => by
        have hn := norm_circleMap_zero 1 θ
        simp only [he, norm_zero, abs_one, zero_ne_one] at hn
    apply hRep (fun z : ℂ => z⁻¹ ^ k) (coeff k H / 2) hInv
    have hR : Tendsto r atTop (𝓝 (1 : ℝ)) := hrlim.mono_right nhdsWithin_le_nhds
    have hRc : Tendsto (fun j => (r j : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto 1).comp hR
    have hL := ((hRc.pow k).mul_const (coeff k H)).div_const (2 : ℂ)
    have he (j : ℕ) : (∫ θ in angleArc, (ρ j θ : ℂ) * (circleMap 0 1 θ)⁻¹ ^ k) =
        (r j : ℂ) ^ k * coeff k H / 2 :=
      (hMoment j k).trans (radialMoment_pos hH (hr j).1 (hr j).2 hk)
    simpa only [he, one_pow, one_mul] using hL
end Krzyz.HerglotzConcentration
end Replay_HerglotzConcentration
noncomputable section Replay_HerglotzReconstruction
namespace Krzyz.HerglotzReconstruction
open Set
def kernelSum {ι : Type*} [Fintype ι] (ξ : ι → ℂ) (w : ι → ℝ) (z : ℂ) : ℂ :=
  ∑ i, (w i : ℂ) * FirstVariation.pointKernel (ξ i) z
theorem differentiableOn_kernelSum {ι : Type*} [Fintype ι] {ξ : ι → ℂ}
    (hξ : ∀ i, ‖ξ i‖ = 1) (w : ι → ℝ) : DifferentiableOn ℂ (kernelSum ξ w) disk := by
  unfold kernelSum
  exact DifferentiableOn.fun_sum fun i _ =>
    (differentiableOn_const _).mul (FirstVariation.differentiableOn_pointKernel (hξ i))
theorem coeff_kernelSum {ι : Type*} [Fintype ι] {ξ : ι → ℂ}
    (hξ : ∀ i, ‖ξ i‖ = 1) (w : ι → ℝ) (k : ℕ) :
    coeff k (kernelSum ξ w) =
      ∑ i, (w i : ℂ) * (if k = 0 then 1 else 2 * (ξ i)⁻¹ ^ k) := by
  have hterm (i : ι) : ContDiffAt ℂ k
      (fun z => (w i : ℂ) * FirstVariation.pointKernel (ξ i) z) 0 := by
    have hd : DifferentiableOn ℂ (fun z => (w i : ℂ) * FirstVariation.pointKernel (ξ i) z) disk :=
      (differentiableOn_const _).mul (FirstVariation.differentiableOn_pointKernel (hξ i))
    exact (hd.analyticOnNhd Metric.isOpen_ball 0 zero_mem_disk).contDiffAt
  unfold kernelSum
  simp only [coeff, iteratedDeriv_fun_sum (fun i _ => hterm i), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]
  exact congrArg ((w i : ℂ) * ·) (FirstVariation.coeff_pointKernel (hξ i) k)
theorem eqOn_kernelSum_of_moments {ι : Type*} [Fintype ι] {ξ : ι → ℂ}
    (hξ : ∀ i, ‖ξ i‖ = 1) (w : ι → ℝ) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H disk) (hcenter : H 0 = ((H 0).re : ℂ))
    (hmass : ∑ i, (w i : ℂ) = ((H 0).re : ℂ))
    (hmoment : ∀ k : ℕ, 0 < k →
      ∑ i, (w i : ℂ) * (ξ i)⁻¹ ^ k = coeff k H / 2) :
    EqOn H (kernelSum ξ w) disk := by
  have hc (k : ℕ) : coeff k (kernelSum ξ w) = coeff k H := by
    rw [coeff_kernelSum hξ]
    by_cases hk : k = 0
    · subst k
      simpa [coeff] using hmass.trans hcenter.symm
    · simp only [if_neg hk]
      have h := congrArg (fun c : ℂ => 2 * c) (hmoment k (Nat.pos_of_ne_zero hk))
      rw [Finset.mul_sum, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at h
      simpa only [mul_left_comm] using h
  intro z hz
  have htaylor (g : ℂ → ℂ) (hd : DifferentiableOn ℂ g disk) :
      ∑' k : ℕ, coeff k g * z ^ k = g z := by
    simpa only [coeff, sub_zero, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using Complex.taylorSeries_eq_on_ball' (c := 0) (r := 1) (hz := hz) hd
  rw [← htaylor H hH, ← htaylor (kernelSum ξ w) (differentiableOn_kernelSum hξ w)]
  simp only [hc]
theorem exists_positive_shape_of_moments {n : ℕ} (sites : Finset ℂ) (hcard : sites.card ≤ n)
    (hξ : ∀ ξ ∈ sites, ‖ξ‖ = 1) (w : sites → ℝ) (hw : ∀ i, 0 ≤ w i)
    {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk) (hcenter : H 0 = ((H 0).re : ℂ))
    (hpos : 0 < (H 0).re) (hmass : ∑ i, w i = (H 0).re)
    (hmoment : ∀ k : ℕ, 0 < k →
      ∑ i : sites, (w i : ℂ) * (i : ℂ)⁻¹ ^ k = coeff k H / 2) :
    ∃ (support : Finset sites) (p : AtomMotion.Shape support),
      support.Nonempty ∧ support.card ≤ n ∧ (∀ i, 0 < p.2 i) ∧
      (∀ i, AtomMotion.site (p.1 i) = (i.1 : ℂ)) ∧ EqOn H (AtomMotion.exponent p) disk := by
  classical
  let support : Finset sites := Finset.univ.filter fun i => 0 < w i
  let p : AtomMotion.Shape support := (fun i => (i.1 : ℂ).arg, fun i => w i.1)
  have hp (i : support) : 0 < p.2 i := (Finset.mem_filter.mp i.2).2
  have hsite (i : support) : AtomMotion.site (p.1 i) = (i.1 : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (i.1 : ℂ)
    rw [hξ i.1 i.1.2, Complex.ofReal_one, one_mul] at h
    exact h
  have hw0 (i : sites) (hi : ¬ 0 < w i) : w i = 0 := le_antisymm (le_of_not_gt hi) (hw i)
  have hne : support.Nonempty := by
    by_contra hemp
    have hall (i : sites) : w i = 0 := hw0 i (fun hi =>
      hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    have hz : ∑ i, w i = 0 := by simp only [hall, Finset.sum_const_zero]
    linarith only [hmass, hz, hpos]
  have hsize : support.card ≤ n := calc
    _ ≤ (Finset.univ : Finset sites).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = sites.card := by simp
    _ ≤ n := hcard
  have hmassC : ∑ i, (w i : ℂ) = ((H 0).re : ℂ) := by
    simpa only [Complex.ofReal_sum] using congrArg Complex.ofReal hmass
  have hker := eqOn_kernelSum_of_moments (fun i : sites => hξ i i.2) w hH hcenter hmassC hmoment
  refine ⟨support, p, hne, hsize, hp, hsite, ?_⟩
  intro z hz
  rw [hker hz]
  unfold kernelSum AtomMotion.exponent
  have hsum : (∑ i : support, (p.2 i : ℂ) * AtomMotion.kernel (p.1 i) z) =
      ∑ i : support, (w i.1 : ℂ) * FirstVariation.pointKernel (i.1 : ℂ) z := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [AtomMotion.kernel, FirstVariation.pointKernel, hsite, p]
  rw [hsum, Finset.sum_coe_sort_eq_attach (s := support),
    Finset.sum_attach support (fun i : sites => (w i : ℂ) * FirstVariation.pointKernel (i : ℂ) z)]
  unfold support
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · rfl
  · simp only [hw0 i hi, Complex.ofReal_zero, zero_mul]
end Krzyz.HerglotzReconstruction
end Replay_HerglotzReconstruction
noncomputable section Replay_HerglotzScale
namespace Krzyz.HerglotzScale
open Complex Filter Metric Set
open scoped Topology
def rescale (H : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-((1 + t : ℝ) : ℂ) * H z)
@[simp] theorem rescale_zero (H : ℂ → ℂ) : rescale H 0 = fun z => Complex.exp (-H z) := by
  funext z
  simp [rescale]
theorem differentiableOn_rescale {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk) (t : ℝ) :
    DifferentiableOn ℂ (rescale H t) disk :=
  ((differentiableOn_const (-((1 + t : ℝ) : ℂ))).mul hH).cexp
theorem admissible_rescale {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    (hpos : ∀ z ∈ disk, 0 < (H z).re) {t : ℝ} (ht : 0 < 1 + t) : Admissible (rescale H t) := by
  refine ⟨differentiableOn_rescale hH t, fun z hz => ⟨Complex.exp_ne_zero _, ?_⟩⟩
  rw [rescale, Complex.norm_exp, Real.exp_lt_one_iff]
  simpa only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero] using
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (hpos z hz)
theorem hasDerivAt_coeff_rescale (n : ℕ) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk) (t₀ : ℝ) :
    HasDerivAt (fun t => coeff n (rescale H t)) (-coeff n (fun z => rescale H t₀ z * H z)) t₀ := by
  let r : ℝ := 1 / 2
  let F := rescale H
  let D (t : ℝ) (z : ℂ) := -(F t z * H z)
  let E := closedBall t₀ 1 ×ˢ sphere (0 : ℂ) r
  have hr : 0 < r := by norm_num [r]
  have hsub : closedBall (0 : ℂ) r ⊆ disk := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact mem_disk.mpr (hz.trans_lt (by norm_num [r]))
  have hclosure : closure (ball (0 : ℂ) r) ⊆ disk := closure_ball_subset_closedBall.trans hsub
  have hzE : MapsTo Prod.snd E disk := fun _ hp => hsub (sphere_subset_closedBall hp.2)
  have hHc : ContinuousOn (fun p : ℝ × ℂ => H p.2) E :=
    hH.continuousOn.comp continuous_snd.continuousOn hzE
  have htc : Continuous (fun p : ℝ × ℂ => ((1 + p.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)
  have hFc : ContinuousOn (Function.uncurry F) E := (htc.neg.continuousOn.mul hHc).cexp
  have hDc : ContinuousOn (Function.uncurry D) E := (hFc.mul hHc).neg
  have hdiff : ∀ t ∈ closedBall t₀ 1, ∀ z ∈ sphere (0 : ℂ) r,
      HasDerivAt (fun s => F s z) (D t z) t := by
    intro t _ z _
    have ht : HasDerivAt (fun s : ℝ => ((1 + s : ℝ) : ℂ)) (1 : ℂ) t := by
      simpa only [Complex.ofReal_one] using ((hasDerivAt_id' t).const_add (1 : ℝ)).ofReal_comp
    refine (ht.neg.mul_const (H z)).cexp.congr_deriv ?_
    change Complex.exp (-((1 + t : ℝ) : ℂ) * H z) * (-(1 : ℂ) * H z) =
      -(Complex.exp (-((1 + t : ℝ) : ℂ) * H z) * H z)
    ring
  have hhol : ∀ᶠ t in 𝓝 t₀, DiffContOnCl ℂ (F t) (ball 0 r) :=
    Eventually.of_forall fun t => ((differentiableOn_rescale hH t).mono hclosure).diffContOnCl
  have hd := CoefficientProjectionFlow.hasDerivAt_coeff_from_circle hr zero_lt_one n hFc hDc hdiff hhol
  have hDhol : DiffContOnCl ℂ (D t₀) (ball 0 r) :=
    (((differentiableOn_rescale hH t₀).mul hH).neg.mono hclosure).diffContOnCl
  rw [CoefficientProjectionFlow.extract_eq_coeff hr n hDhol] at hd
  simpa only [F, D, coeff, iteratedDeriv_fun_neg, neg_div] using hd
theorem coeff_mul_re_eq_zero_at_max (n : ℕ) {f H : ℂ → ℂ}
    (hmax : ∀ g, Admissible g → (coeff n g).re ≤ (coeff n f).re)
    (hH : DifferentiableOn ℂ H disk) (hpos : ∀ z ∈ disk, 0 < (H z).re)
    (hrep : Set.EqOn f (fun z => Complex.exp (-H z)) disk) :
    (coeff n (fun z => f z * H z)).re = 0 := by
  have hstart : Set.EqOn (rescale H 0) f disk := by
    rw [rescale_zero]
    exact hrep.symm
  have hprod : Set.EqOn (fun z => rescale H 0 z * H z) (fun z => f z * H z) disk := by
    intro z hz
    exact congrArg (fun w => w * H z) (hstart hz)
  have hder := CoefficientProjectionFlow.hasDerivAt_realPart (hasDerivAt_coeff_rescale n hH 0)
  rw [Complex.neg_re, coeff_eq_of_eqOn hprod n] at hder
  have hlocal : IsLocalMax (fun t => (coeff n (rescale H t)).re) 0 := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have ht' : -1 < t := ht
    have htime : 0 < 1 + t := by linarith
    rw [coeff_eq_of_eqOn hstart n]
    exact hmax _ (admissible_rescale hH hpos htime)
  exact neg_eq_zero.mp (hder.deriv.symm.trans hlocal.deriv_eq_zero)
end Krzyz.HerglotzScale
end Replay_HerglotzScale
noncomputable section Replay_HerglotzStationarity
namespace Krzyz.HerglotzStationarity
open Complex Filter MeasureTheory Metric Set
open scoped Real Topology
open HerglotzMoments
theorem exists_positive_real_centered_log {f : ℂ → ℂ}
    (hf : Admissible f) (hphase : f 0 = (‖f 0‖ : ℂ)) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H disk ∧
      (∀ z ∈ disk, 0 < (H z).re) ∧ H 0 = ((H 0).re : ℂ) ∧
      Set.EqOn f (fun z => Complex.exp (-H z)) disk := by
  obtain ⟨g, hg, he⟩ := hf.exists_holomorphic_log
  let h := Real.log ‖f 0‖
  let H (z : ℂ) := -(g z - g 0) - (h : ℂ)
  have h0 : f 0 ≠ 0 := (hf.2 0 zero_mem_disk).1
  have hlog (z : ℂ) (hz : z ∈ disk) : Complex.exp (-H z) = f z := by
    have hez : Complex.exp (g z) = f z := he hz
    have he0 : Complex.exp (g 0) = f 0 := he zero_mem_disk
    have hnorm : Complex.exp (h : ℂ) = f 0 := by
      rw [← Complex.ofReal_exp, show Real.exp h = ‖f 0‖ from
        Real.exp_log (norm_pos_iff.mpr h0), ← hphase]
    calc
      Complex.exp (-H z) = Complex.exp ((g z - g 0) + (h : ℂ)) := by
        congr 1
        simp only [H]
        ring
      _ = f z := by rw [Complex.exp_add, Complex.exp_sub, hez, he0, hnorm, div_mul_cancel₀ _ h0]
  refine ⟨H, ((hg.sub_const _).neg.sub_const _), ?_, ?_, fun z hz => (hlog z hz).symm⟩
  · intro z hz
    have hn := congrArg (fun w : ℂ => ‖w‖) (hlog z hz)
    rw [Complex.norm_exp, Complex.neg_re] at hn
    have hlt : Real.exp (-(H z).re) < 1 := by
      rw [hn]
      exact (hf.2 z hz).2
    exact neg_lt_zero.mp (Real.exp_lt_one_iff.mp hlt)
  · simp [H]
def weightedVariation (n : ℕ) (f H : ℂ → ℂ) (r : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in angleArc,
    (H (circleMap 0 r θ)).re * FirstVariation.V n f (circleMap 0 1 θ)
def momentPolynomial (n : ℕ) (f H : ℂ → ℂ) (r : ℝ) : ℝ :=
  (coeff n f * ((H 0).re : ℂ) +
    ∑ j ∈ Finset.range n, coeff j f * ((r : ℂ) ^ (n - j) * coeff (n - j) H)).re
theorem weightedVariation_eq {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H disk)
    (n : ℕ) (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    weightedVariation n f H r = momentPolynomial n f H r := by
  let d (θ : ℝ) : ℂ := ((H (circleMap 0 r θ)).re : ℂ)
  let z (θ : ℝ) : ℂ := circleMap 0 1 θ
  let T (j : ℕ) (θ : ℝ) : ℂ := d θ * (z θ)⁻¹ ^ (n - j)
  let a := coeff n f
  let G (θ : ℝ) := a * d θ + ∑ j ∈ Finset.range n, (2 * coeff j f) * T j θ
  have hHc : ContinuousOn (fun θ => H (circleMap 0 r θ)) angleArc := by
    apply hH.continuousOn.comp (continuous_circleMap 0 r).continuousOn
    intro θ _
    rw [mem_disk, norm_circleMap_zero, abs_of_pos hr]
    exact hr₁
  have hdc : ContinuousOn d angleArc :=
    Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn hHc)
  have hzne (θ : ℝ) : z θ ≠ 0 := by
    have hz : ‖z θ‖ = 1 := by
      change ‖circleMap 0 1 θ‖ = 1
      rw [norm_circleMap_zero, abs_one]
    exact norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have hzc : ContinuousOn (fun θ => (z θ)⁻¹) angleArc :=
    (continuous_circleMap 0 1).continuousOn.inv₀ (fun θ _ => hzne θ)
  have hTc (j : ℕ) : ContinuousOn (T j) angleArc := hdc.mul (hzc.pow _)
  have hTa (j : ℕ) : ContinuousOn (fun θ => (2 * coeff j f) * T j θ) angleArc :=
    continuousOn_const.mul (hTc j)
  have hAint : IntegrableOn (fun θ => a * d θ) angleArc :=
    (continuousOn_const.mul hdc).integrableOn_compact isCompact_Icc
  have hBint : IntegrableOn (fun θ => ∑ j ∈ Finset.range n, (2 * coeff j f) * T j θ) angleArc :=
    (continuousOn_finsetSum _ fun j _ => hTa j).integrableOn_compact isCompact_Icc
  have hG : IntegrableOn G angleArc := hAint.add hBint
  have he (θ : ℝ) : (G θ).re = (H (circleMap 0 r θ)).re * FirstVariation.V n f (z θ) := by
    have hGb : G θ = d θ *
        (a + 2 * ∑ j ∈ Finset.range n, coeff j f * (z θ)⁻¹ ^ (n - j)) := by
      unfold G
      rw [mul_add, ← mul_assoc, Finset.mul_sum]
      congr 1
      · exact mul_comm _ _
      · apply Finset.sum_congr rfl
        intro j _
        unfold T
        ring
    rw [hGb]
    simp [a, d, FirstVariation.V, Complex.mul_re]
  have hre : (∫ θ in angleArc, G θ).re = ∫ θ in angleArc, (G θ).re :=
    (Complex.reCLM.integral_comp_comm hG).symm
  have hW : weightedVariation n f H r = (angularMean G).re := by
    unfold weightedVariation angularMean
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hre]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro θ _
    exact (he θ).symm
  have hIntSum :
      (∫ θ in angleArc, ∑ j ∈ Finset.range n, (2 * coeff j f) * T j θ) =
        ∑ j ∈ Finset.range n, ∫ θ in angleArc, (2 * coeff j f) * T j θ :=
    integral_finsetSum (μ := volume.restrict angleArc) (Finset.range n)
      (fun j _ => (hTa j).integrableOn_compact (show IsCompact angleArc from isCompact_Icc))
  have hIntA : (∫ θ in angleArc, a * d θ) = a * ∫ θ in angleArc, d θ :=
    integral_const_mul a d
  have hIntTerm (j : ℕ) :
      (∫ θ in angleArc, (2 * coeff j f) * T j θ) =
        (2 * coeff j f) * ∫ θ in angleArc, T j θ := integral_const_mul _ (T j)
  have hsum : angularMean G = a * radialMoment H r 0 +
      ∑ j ∈ Finset.range n, (2 * coeff j f) * radialMoment H r (n - j) := by
    unfold angularMean G
    rw [integral_add hAint hBint, hIntSum, mul_add, Finset.mul_sum, hIntA]
    congr 1
    · simp only [radialMoment, angularMean, pow_zero, mul_one, d]
      ring
    · apply Finset.sum_congr rfl
      intro j _
      rw [hIntTerm j]
      simp only [radialMoment, angularMean, T, z, d]
      ring
  have hterms : (∑ j ∈ Finset.range n, (2 * coeff j f) * radialMoment H r (n - j)) =
      ∑ j ∈ Finset.range n, coeff j f * ((r : ℂ) ^ (n - j) * coeff (n - j) H) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [radialMoment_pos hH hr hr₁ (Nat.sub_pos_of_lt (Finset.mem_range.mp hj))]
    ring
  rw [hW, hsum, radialMoment_zero hH hr hr₁, hterms, momentPolynomial]
theorem weightedVariation_tendsto_zero (n : ℕ) {f H : ℂ → ℂ} (hf : Admissible f)
    (hmax : ∀ g, Admissible g → (coeff n g).re ≤ (coeff n f).re)
    (hH : DifferentiableOn ℂ H disk) (hcenter : H 0 = ((H 0).re : ℂ))
    (hpos : ∀ z ∈ disk, 0 < (H z).re) (hrep : Set.EqOn f (fun z => Complex.exp (-H z)) disk) :
    Tendsto (weightedVariation n f H) (𝓝[Ioo 0 1] 1) (𝓝 0) := by
  have hcont : Continuous (momentPolynomial n f H) := by
    unfold momentPolynomial
    exact Complex.continuous_re.comp (continuous_const.add
      (continuous_finsetSum _ fun j _ => continuous_const.mul
        ((Complex.continuous_ofReal.pow _).mul continuous_const)))
  have hfA := hf.1.analyticOnNhd Metric.isOpen_ball 0 zero_mem_disk
  have hHA := hH.analyticOnNhd Metric.isOpen_ball 0 zero_mem_disk
  have hstat := HerglotzScale.coeff_mul_re_eq_zero_at_max n hmax hH hpos hrep
  have hlast : coeff 0 H = ((H 0).re : ℂ) := by simpa [coeff] using hcenter
  have hlimit : momentPolynomial n f H 1 = 0 := by
    unfold momentPolynomial
    norm_num only [Complex.ofReal_one, one_pow, one_mul]
    rw [← hstat, FirstVariation.coeff_mul_at_zero hfA hHA,
      Finset.sum_range_succ, Nat.sub_self, hlast, add_comm]
  have ht : Tendsto (momentPolynomial n f H) (𝓝[Ioo 0 1] 1) (𝓝 0) := by
    have hm := hcont.continuousAt (x := 1)
    rw [ContinuousAt, hlimit] at hm
    exact hm.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (weightedVariation_eq hH n f hr.1 hr.2).symm
end Krzyz.HerglotzStationarity
end Replay_HerglotzStationarity
noncomputable section Replay_AtomicReduction
namespace Krzyz
open Complex
theorem NormalizedGlobalMaximizer.exists_atom_shape {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (hf : NormalizedGlobalMaximizer n f) :
    ∃ (sites : Finset ℂ) (support : Finset sites) (p : AtomMotion.Shape support),
      support.Nonempty ∧ support.card ≤ n ∧ (∀ i, 0 < p.2 i) ∧
      Function.Injective (fun i => AtomMotion.site (p.1 i)) ∧
      (∀ i, FirstVariation.V n f (AtomMotion.site (p.1 i)) = 0) ∧
      Set.EqOn f (AtomMotion.diskFunction p) disk := by
  have hmax (g : ℂ → ℂ) (hg : Admissible g) : (coeff n g).re ≤ (coeff n f).re :=
    hf.realPartMax hg
  obtain ⟨H, hH, hHpos, hcenter, hrep⟩ :=
    HerglotzStationarity.exists_positive_real_centered_log hf.1.1 hf.2.1
  obtain ⟨sites, hcard, hsites⟩ := exists_finite_variation_zeros hn hf.1.1 hmax
  let q (θ : ℝ) := FirstVariation.V n f (circleMap 0 1 θ)
  have hz (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp [norm_circleMap_zero]
  have hInv : Continuous (fun θ => (circleMap 0 1 θ)⁻¹) :=
    (continuous_circleMap 0 1).inv₀ fun θ =>
      norm_ne_zero_iff.mp ((hz θ).trans_ne one_ne_zero)
  have hq : Continuous q := Complex.continuous_re.comp
    (continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (hInv.pow (n - j)))))
  have hq0 θ : 0 ≤ q θ := FirstVariation.V_nonneg_of_max n hf.1.1 hmax (hz θ)
  have hzeros (θ : ℝ) (h : q θ = 0) : circleMap 0 1 θ ∈ sites :=
    (hsites _).mpr ⟨hz θ, h⟩
  have hlim := HerglotzStationarity.weightedVariation_tendsto_zero n hf.1.1 hmax hH hcenter hHpos hrep
  obtain ⟨w, hw, hmass, hmoment⟩ := HerglotzConcentration.exists_radial_masses hH hHpos
    sites hq (fun θ _ => hq0 θ) (fun θ _ => hzeros θ) hlim
  obtain ⟨support, p, hne, hsize, hp, hsite, hker⟩ :=
    HerglotzReconstruction.exists_positive_shape_of_moments sites hcard
      (fun ξ hξ => ((hsites ξ).mp hξ).1) w hw hH hcenter (hHpos 0 zero_mem_disk) hmass hmoment
  refine ⟨sites, support, p, hne, hsize, hp, ?_, ?_, ?_⟩
  · intro i j hij
    change AtomMotion.site (p.1 i) = AtomMotion.site (p.1 j) at hij
    rw [hsite i, hsite j] at hij
    exact Subtype.ext (Subtype.ext hij)
  · intro i
    rw [hsite i]
    exact ((hsites i.1).mp i.1.2).2
  · intro z hz
    calc
      f z = Complex.exp (-H z) := hrep hz
      _ = AtomMotion.diskFunction p z := by rw [AtomMotion.diskFunction, hker hz]
end Krzyz
end Replay_AtomicReduction
noncomputable section Replay_VariationGrid
namespace Krzyz.VariationGrid
open Complex
open scoped Real
def gridStart (n : ℕ) : ℂ :=
  Complex.exp (((π / (n : ℝ) : ℝ) : ℂ) * I)
def gridStep (n : ℕ) : ℂ :=
  Complex.exp (((2 * π / (n : ℝ) : ℝ) : ℂ) * I)
def gridSite (n j : ℕ) : ℂ := gridStart n * gridStep n ^ j
theorem norm_gridSite (n j : ℕ) : ‖gridSite n j‖ = 1 := by
  simp only [gridSite, gridStart, gridStep, norm_mul, norm_pow, norm_exp_ofReal_mul_I,
    one_pow, mul_one]
theorem gridStep_primitive {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (gridStep n) n := by
  have he : (((2 * π / (n : ℝ) : ℝ) : ℂ) * I) = 2 * (π : ℂ) * I / (n : ℂ) := by
    push_cast
    ring
  rw [gridStep, he]
  exact Complex.isPrimitiveRoot_exp n hn.ne'
theorem gridStart_pow {n : ℕ} (hn : 0 < n) : gridStart n ^ n = -1 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have he : (n : ℂ) * (((π / (n : ℝ) : ℝ) : ℂ) * I) = (π : ℂ) * I := by
    push_cast
    field_simp [hnC]
  rw [gridStart, ← Complex.exp_nat_mul, he, Complex.exp_pi_mul_I]
theorem gridSite_pow {n : ℕ} (hn : 0 < n) (j : ℕ) : gridSite n j ^ n = -1 := by
  rw [gridSite, mul_pow, ← pow_mul, Nat.mul_comm j n, pow_mul,
    (gridStep_primitive hn).pow_eq_one, one_pow, mul_one, gridStart_pow hn]
theorem gridSite_injective_below {n i j : ℕ} (hn : 0 < n) (hi : i < n) (hj : j < n)
    (h : gridSite n i = gridSite n j) : i = j := by
  have hstart : gridStart n ≠ 0 := Complex.exp_ne_zero _
  exact (gridStep_primitive hn).pow_inj hi hj (mul_left_cancel₀ hstart h)
theorem inverse_character (n j k : ℕ) :
    (gridSite n j)⁻¹ ^ k = (gridStart n)⁻¹ ^ k * ((gridStep n)⁻¹ ^ k) ^ j := by
  rw [gridSite, mul_inv_rev, mul_pow, mul_comm ((gridStep n ^ j)⁻¹ ^ k)]
  congr 1
  rw [← inv_pow, ← pow_mul, Nat.mul_comm j k, pow_mul]
theorem sum_inverse_character_zero {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k < n) :
    (∑ j ∈ Finset.range n, (gridSite n j)⁻¹ ^ k) = 0 := by
  have hprim := gridStep_primitive hn
  have hbase : (gridStep n)⁻¹ ^ k ≠ 1 := by
    intro he
    have hstep : gridStep n ^ k = 1 := by
      rw [inv_pow] at he
      simpa only [inv_inv, inv_one] using congrArg Inv.inv he
    exact (not_le_of_gt hkn) (Nat.le_of_dvd hk ((hprim.pow_eq_one_iff_dvd k).mp hstep))
  have hbasepow : ((gridStep n)⁻¹ ^ k) ^ n = 1 := by
    rw [← pow_mul, Nat.mul_comm k n, pow_mul, inv_pow, hprim.pow_eq_one, inv_one, one_pow]
  simp_rw [inverse_character]
  rw [← Finset.mul_sum, geom_sum_eq hbase, hbasepow, sub_self, zero_div, mul_zero]
theorem sum_inverse_character_top {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ Finset.range n, (gridSite n j)⁻¹ ^ n) = -(n : ℂ) := by
  simp only [inv_pow, gridSite_pow hn, inv_neg, inv_one]
  simp
theorem sum_mode_contribution {n : ℕ} (hn : 0 < n) (f : ℂ → ℂ) :
    (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, coeff k f * (gridSite n j)⁻¹ ^ (n - k)) =
      coeff 0 f * -(n : ℂ) := by
  rw [Finset.sum_comm]
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
      (∑ j ∈ Finset.range n, coeff k f * (gridSite n j)⁻¹ ^ (n - k)) =
        if k = 0 then coeff 0 f * -(n : ℂ) else 0 := by
    rw [← Finset.mul_sum]
    by_cases hk0 : k = 0
    · subst k
      rw [if_pos rfl, Nat.sub_zero, sum_inverse_character_top hn]
    · have hkn := Finset.mem_range.mp hk
      have h1 : 0 < n - k := Nat.sub_pos_of_lt hkn
      have h2 : n - k < n := by omega
      rw [if_neg hk0, sum_inverse_character_zero hn h1 h2, mul_zero]
  calc
    _ = ∑ k ∈ Finset.range n, if k = 0 then coeff 0 f * -(n : ℂ) else 0 :=
      Finset.sum_congr rfl hterm
    _ = _ := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        exact if_neg hk
      · intro h
        exact (h (Finset.mem_range.mpr hn)).elim
theorem sum_variations {n : ℕ} (hn : 0 < n) (f : ℂ → ℂ) :
    (∑ j ∈ Finset.range n, FirstVariation.V n f (gridSite n j)) =
      (n : ℝ) * ((coeff n f).re - 2 * (f 0).re) := by
  have hC : (∑ j ∈ Finset.range n, (coeff n f + 2 *
      ∑ k ∈ Finset.range n, coeff k f * (gridSite n j)⁻¹ ^ (n - k))) =
        (n : ℂ) * (coeff n f - 2 * coeff 0 f) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_mode_contribution hn,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have he := congrArg Complex.re hC
  simpa [FirstVariation.V, Complex.re_sum, Complex.mul_re, Complex.sub_re, coeff] using he
theorem grid_nonneg (n : ℕ) {f : ℂ → ℂ} (hf : Admissible f)
    (hmax : ∀ g, Admissible g → (coeff n g).re ≤ (coeff n f).re) (j : ℕ) :
    0 ≤ FirstVariation.V n f (gridSite n j) :=
  FirstVariation.V_nonneg_of_max n hf hmax (norm_gridSite n j)
theorem coeff_zero_bound {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ} (hf : Admissible f)
    (hmax : ∀ g, Admissible g → (coeff n g).re ≤ (coeff n f).re) :
    2 * (f 0).re ≤ (coeff n f).re := by
  have hsum := Finset.sum_nonneg (s := Finset.range n) (fun j _ => grid_nonneg n hf hmax j)
  rw [sum_variations hn f] at hsum
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsum (Nat.cast_pos.mpr hn))
theorem vanishes_on_grid_of_eq {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ} (hf : Admissible f)
    (hmax : ∀ g, Admissible g → (coeff n g).re ≤ (coeff n f).re)
    (heq : 2 * (f 0).re = (coeff n f).re) {j : ℕ} (hj : j < n) :
    FirstVariation.V n f (gridSite n j) = 0 := by
  have hsum : (∑ k ∈ Finset.range n, FirstVariation.V n f (gridSite n k)) = 0 := by
    rw [sum_variations hn f, ← heq, sub_self, mul_zero]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => grid_nonneg n hf hmax k)).mp hsum j
    (Finset.mem_range.mpr hj)
end Krzyz.VariationGrid
end Replay_VariationGrid
noncomputable section Replay_EqualityRigidityPolynomial
namespace Krzyz.EqualityRigidity
open Complex Polynomial
open scoped ComplexConjugate Polynomial
theorem coeff_top_circlePolynomial {n : ℕ} (hn : 0 < n) (f : ℂ → ℂ) :
    (circlePolynomial n f).coeff (2 * n) = conj (Krzyz.coeff 0 f) := by
  unfold circlePolynomial
  rw [coeff_add, coeff_monomial_of_ne _ (by omega : 2 * n ≠ n), zero_add, finsetSum_coeff]
  rw [Finset.sum_eq_single 0]
  · rw [coeff_add, coeff_monomial_of_ne _ (by omega : 2 * n ≠ 0),
      Nat.sub_zero, coeff_monomial_same, zero_add]
  · intro j hj hj0
    have hj' := Finset.mem_range.mp hj
    rw [coeff_add, coeff_monomial_of_ne _ (by omega : 2 * n ≠ j),
      coeff_monomial_of_ne _ (by omega : 2 * n ≠ 2 * n - j), add_zero]
  · exact fun h => (h (Finset.mem_range.mpr hn)).elim
theorem coeff_lower_circlePolynomial {n k : ℕ} (hk : k < n) (f : ℂ → ℂ) :
    (circlePolynomial n f).coeff k = Krzyz.coeff k f := by
  unfold circlePolynomial
  rw [coeff_add, coeff_monomial_of_ne _ hk.ne, zero_add, finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · rw [coeff_add, coeff_monomial_same, coeff_monomial_of_ne _ (by omega : k ≠ 2 * n - k), add_zero]
  · intro j hj hjk
    have hj' := Finset.mem_range.mp hj
    rw [coeff_add, coeff_monomial_of_ne _ hjk.symm,
      coeff_monomial_of_ne _ (by omega : k ≠ 2 * n - j), add_zero]
  · exact fun h => (h (Finset.mem_range.mpr hk)).elim
def gridPolynomial (n : ℕ) (c : ℂ) : ℂ[X] := C c * (X ^ n + 1) ^ 2
theorem gridPolynomial_eq_monomials (n : ℕ) (c : ℂ) :
    gridPolynomial n c = monomial (2 * n) c + monomial n (2 * c) + monomial 0 c := by
  rw [gridPolynomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
    ← C_mul_X_pow_eq_monomial, pow_zero, mul_one, Nat.mul_comm 2 n, pow_mul]
  rw [map_mul, map_ofNat]
  ring
theorem natDegree_gridPolynomial_le (n : ℕ) (c : ℂ) :
    (gridPolynomial n c).natDegree ≤ 2 * n := by
  rw [gridPolynomial_eq_monomials]
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · exact natDegree_monomial_le _
    · exact (natDegree_monomial_le _).trans (by omega)
  · exact (natDegree_monomial_le _).trans (Nat.zero_le _)
theorem coeff_top_gridPolynomial {n : ℕ} (hn : 0 < n) (c : ℂ) :
    (gridPolynomial n c).coeff (2 * n) = c := by
  simp only [gridPolynomial_eq_monomials, coeff_add, coeff_monomial_same,
    coeff_monomial_of_ne _ (by omega : 2 * n ≠ n),
    coeff_monomial_of_ne _ (by omega : 2 * n ≠ 0), add_zero]
theorem gridPolynomial_double_root (n : ℕ) (c : ℂ) {z : ℂ} (hz : z ^ n = -1) :
    (gridPolynomial n c).IsRoot z ∧ (gridPolynomial n c).derivative.IsRoot z := by
  have he : (X ^ n + 1 : ℂ[X]).eval z = 0 := by simp [hz]
  constructor
  · change (C c * (X ^ n + 1) ^ 2).eval z = 0
    rw [eval_mul, eval_pow, he, zero_pow (by decide), mul_zero]
  · change (derivative (C c * (X ^ n + 1) ^ 2)).eval z = 0
    rw [derivative_C_mul, pow_two, derivative_mul]
    simp only [eval_mul, eval_add, he, zero_mul, mul_zero, add_zero]
theorem two_mul_card_le_natDegree {P : ℂ[X]} (hP : P ≠ 0) {sites : Finset ℂ}
    (hsite : ∀ z ∈ sites, P.IsRoot z ∧ P.derivative.IsRoot z) : 2 * sites.card ≤ P.natDegree := by
  classical
  have hs : sites ⊆ P.roots.toFinset := by
    intro z hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (hsite z hz).1)
  calc
    2 * sites.card = ∑ z ∈ sites, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ z ∈ sites, P.roots.count z := Finset.sum_le_sum fun z hz => by
      rw [count_roots]
      exact two_le_rootMultiplicity_of_isRoot_derivative hP (hsite z hz).1 (hsite z hz).2
    _ ≤ ∑ z ∈ P.roots.toFinset, P.roots.count z :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun z _ _ => Nat.zero_le _
    _ = P.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ P.natDegree := card_roots' P
theorem circlePolynomial_eq_square_of_zero_bound_eq {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (hf : Admissible f)
    (hmax : ∀ g, Admissible g → (Krzyz.coeff n g).re ≤ (Krzyz.coeff n f).re)
    (heq : 2 * (f 0).re = (Krzyz.coeff n f).re) :
    circlePolynomial n f = C (conj (Krzyz.coeff 0 f)) * (X ^ n + 1) ^ 2 := by
  let P := circlePolynomial n f
  let c := conj (Krzyz.coeff 0 f)
  let Q := gridPolynomial n c
  let R := P - Q
  let grid : Fin n ↪ ℂ := ⟨fun j => VariationGrid.gridSite n j, fun i j h =>
    Fin.ext (VariationGrid.gridSite_injective_below hn i.isLt j.isLt h)⟩
  let sites := Finset.univ.map grid
  have hcard : sites.card = n := by simp [sites]
  have hdegree : R.natDegree ≤ 2 * n :=
    (natDegree_sub_le P Q).trans (max_le (natDegree_circlePolynomial_le n f) (natDegree_gridPolynomial_le n c))
  have htop : R.coeff (2 * n) = 0 := by
    change (circlePolynomial n f - gridPolynomial n c).coeff (2 * n) = 0
    rw [coeff_sub, coeff_top_circlePolynomial hn, coeff_top_gridPolynomial hn, sub_self]
  have hroots (z : ℂ) (hz : z ∈ sites) : R.IsRoot z ∧ R.derivative.IsRoot z := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz
    have hz' : ‖grid j‖ = 1 := VariationGrid.norm_gridSite n j
    have hv : FirstVariation.V n f (grid j) = 0 :=
      VariationGrid.vanishes_on_grid_of_eq hn hf hmax heq j.isLt
    have hp := circlePolynomial_double_root_of_variation_zero n hf hmax hz' hv
    have hq : Q.IsRoot (grid j) ∧ Q.derivative.IsRoot (grid j) :=
      gridPolynomial_double_root n c (VariationGrid.gridSite_pow hn j)
    constructor
    · change (P - Q).eval (grid j) = 0
      rw [eval_sub, hp.1, hq.1, sub_self]
    · change (derivative (P - Q)).eval (grid j) = 0
      rw [derivative_sub, eval_sub, hp.2, hq.2, sub_self]
  have hz : R = 0 := by
    by_contra hR
    have hb := two_mul_card_le_natDegree hR hroots
    rw [hcard] at hb
    have hdeg : R.natDegree = 2 * n := le_antisymm hdegree hb
    rw [← hdeg, coeff_natDegree] at htop
    exact (leadingCoeff_ne_zero.mpr hR) htop
  exact sub_eq_zero.mp hz
theorem coeff_eq_zero_of_zero_bound_eq {n k : ℕ} (hk : 0 < k) (hkn : k < n) {f : ℂ → ℂ}
    (hf : Admissible f)
    (hmax : ∀ g, Admissible g → (Krzyz.coeff n g).re ≤ (Krzyz.coeff n f).re)
    (heq : 2 * (f 0).re = (Krzyz.coeff n f).re) : Krzyz.coeff k f = 0 := by
  rw [← coeff_lower_circlePolynomial hkn, circlePolynomial_eq_square_of_zero_bound_eq
    (hk.trans hkn) hf hmax heq]
  change (gridPolynomial n (conj (Krzyz.coeff 0 f))).coeff k = 0
  simp only [gridPolynomial_eq_monomials, coeff_add,
    coeff_monomial_of_ne _ (by omega : k ≠ 2 * n), coeff_monomial_of_ne _ hkn.ne,
    coeff_monomial_of_ne _ hk.ne', add_zero]
end Krzyz.EqualityRigidity
end Replay_EqualityRigidityPolynomial
noncomputable section Replay_EqualityRigidity
namespace Krzyz.EqualityRigidity
open Complex Set
open scoped ComplexConjugate Topology
theorem coeff_zero_function (f : ℂ → ℂ) : coeff 0 f = f 0 := by simp [coeff]
theorem coeff_neg_function (n : ℕ) (f : ℂ → ℂ) :
    coeff n (fun z => -f z) = -coeff n f := by
  simp only [coeff, iteratedDeriv_fun_neg, neg_div]
theorem coeff_deriv_succ (m : ℕ) (f : ℂ → ℂ) :
    coeff m (deriv f) = ((m + 1 : ℕ) : ℂ) * coeff (m + 1) f := by
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  unfold coeff
  rw [← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, ← mul_div_assoc]
  exact (mul_div_mul_left _ _ hm).symm
theorem coeff_of_exp_of_coeff_lower_zero {f J : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f disk) (hJ : DifferentiableOn ℂ J disk)
    (hrep : EqOn f (fun z => Complex.exp (J z)) disk) {m : ℕ} (hm : 0 < m)
    (hvanish : ∀ j, 0 < j → j < m → coeff j f = 0) :
    coeff m f = f 0 * coeff m J := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hder : EqOn (deriv f) (fun z => f z * deriv J z) disk := by
    intro z hz
    have hn : disk ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
    have he := (hrep.eventuallyEq_of_mem hn).deriv_eq
    have hd := ((hJ z hz).differentiableAt hn).hasDerivAt.cexp
    calc
      deriv f z = deriv (fun w => Complex.exp (J w)) z := he
      _ = Complex.exp (J z) * deriv J z := hd.deriv
      _ = _ := by
        have hvalue : f z = Complex.exp (J z) := hrep hz
        exact congrArg (fun a => a * deriv J z) hvalue.symm
  have hfA := hf.analyticOnNhd Metric.isOpen_ball 0 zero_mem_disk
  have hJA := hJ.analyticOnNhd Metric.isOpen_ball 0 zero_mem_disk
  have hsum : (∑ j ∈ Finset.range (k + 1), coeff j f * coeff (k - j) (deriv J)) =
      f 0 * coeff k (deriv J) := by
    rw [Finset.sum_eq_single 0, Nat.sub_zero, coeff_zero_function]
    · intro j hj hj0
      rw [hvanish j (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj), zero_mul]
    · exact fun h => (h (Finset.mem_range.mpr (Nat.succ_pos k))).elim
  have hc := (coeff_eq_of_eqOn hder k).trans
    ((FirstVariation.coeff_mul_at_zero hfA hJA.deriv k).trans hsum)
  have hkc : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  simp only [coeff_deriv_succ] at hc
  apply mul_left_cancel₀ hkc
  calc
    _ = f 0 * (((k + 1 : ℕ) : ℂ) * coeff (k + 1) J) := hc
    _ = _ := by ring
theorem kernel_mul_denom_of_gridSite {n : ℕ} (hn : 0 < n) {ξ z : ℂ}
    (hξ : ‖ξ‖ = 1) (hgrid : ξ ^ n = -1) (hz : z ∈ disk) :
    (1 + z ^ n) * FirstVariation.pointKernel ξ z =
      (1 - z ^ n) + 2 * ∑ k ∈ (Finset.range n).erase 0, ξ⁻¹ ^ k * z ^ k := by
  let x := ξ⁻¹ * z
  let S := ∑ k ∈ Finset.range n, x ^ k
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ.trans_ne one_ne_zero)
  have hxlt : ‖x‖ < 1 := by simpa [x, norm_mul, norm_inv, hξ] using mem_disk.mp hz
  have hxden : 1 - x ≠ 0 := by
    intro h
    have hx : x = 1 := (sub_eq_zero.mp h).symm
    simp [hx] at hxlt
  have hxpow : x ^ n = -z ^ n := by
    simp only [x, mul_pow, inv_pow, hgrid, inv_neg, inv_one, neg_mul, one_mul]
  have hx : ξ * x = z := by
    change ξ * (ξ⁻¹ * z) = z
    rw [← mul_assoc, mul_inv_cancel₀ hξ0, one_mul]
  have hplus : ξ + z = ξ * (1 + x) := by rw [mul_add, mul_one, hx]
  have hminus : ξ - z = ξ * (1 - x) := by rw [mul_sub, mul_one, hx]
  have hkernel : FirstVariation.pointKernel ξ z = (1 + x) / (1 - x) := by
    rw [FirstVariation.pointKernel, hplus, hminus, mul_div_mul_left _ _ hξ0]
  have hgeom : (x - 1) * S = x ^ n - 1 := mul_geom_sum x n
  have hcancel : (1 - x) * S = 1 - x ^ n := by
    calc
      _ = -((x - 1) * S) := by ring
      _ = _ := by rw [hgeom, neg_sub]
  have hsplit : S = 1 + ∑ k ∈ (Finset.range n).erase 0, x ^ k := by
    rw [add_comm]
    simpa only [pow_zero] using
      (Finset.sum_erase_add (Finset.range n) (fun k => x ^ k) (Finset.mem_range.mpr hn)).symm
  calc
    _ = ((1 - x) * S) * ((1 + x) / (1 - x)) := by rw [hkernel, hcancel, hxpow, sub_neg_eq_add]
    _ = ((1 + x) / (1 - x) * (1 - x)) * S := by ring
    _ = (1 + x) * S := by rw [div_mul_cancel₀ _ hxden]
    _ = (x - 1) * S + 2 * S := by ring
    _ = _ := by
      rw [hgeom, hsplit, hxpow]
      simp only [x, mul_pow]
      ring
theorem norm_power_disk {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ∈ disk) : ‖z ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_disk.mp hz) hn.ne'
theorem grid_denom_ne_zero {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ∈ disk) :
    1 + z ^ n ≠ 0 := by
  intro he
  have hp : z ^ n = -1 := eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using he)
  have h := norm_power_disk hn hz
  rw [hp, norm_neg, norm_one] at h
  exact (lt_irrefl _) h
theorem kernelSum_eq_cayley {ι : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n)
    (ξ : ι → ℂ) (w : ι → ℝ) (hξ : ∀ i, ‖ξ i‖ = 1) (hgrid : ∀ i, (ξ i) ^ n = -1)
    (hmass : (∑ i, (w i : ℂ)) = 1)
    (hmoments : ∀ k, 0 < k → k < n → (∑ i, (w i : ℂ) * (ξ i)⁻¹ ^ k) = 0)
    {z : ℂ} (hz : z ∈ disk) :
    HerglotzReconstruction.kernelSum ξ w z = (1 - z ^ n) / (1 + z ^ n) := by
  let J := (Finset.range n).erase 0
  have hzero : (∑ i, (w i : ℂ) * (∑ k ∈ J, (ξ i)⁻¹ ^ k * z ^ k)) = 0 := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k hk
    have hk0 : 0 < k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
    have hkn : k < n := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    rw [← Finset.sum_mul, hmoments k hk0 hkn, zero_mul]
  apply (eq_div_iff (grid_denom_ne_zero hn hz)).mpr
  rw [mul_comm]
  calc
    (1 + z ^ n) * HerglotzReconstruction.kernelSum ξ w z =
        ∑ i, (w i : ℂ) * ((1 + z ^ n) * FirstVariation.pointKernel (ξ i) z) := by
      rw [HerglotzReconstruction.kernelSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i, (w i : ℂ) * ((1 - z ^ n) + 2 * ∑ k ∈ J, (ξ i)⁻¹ ^ k * z ^ k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [kernel_mul_denom_of_gridSite hn (hξ i) (hgrid i) hz]
    _ = (∑ i, (w i : ℂ)) * (1 - z ^ n) +
        2 * (∑ i, (w i : ℂ) * (∑ k ∈ J, (ξ i)⁻¹ ^ k * z ^ k)) := by
      symm
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hmass, hzero, one_mul, mul_zero, add_zero]
theorem eqOn_model_one_of_zero_bound_eq {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (hf : NormalizedGlobalMaximizer n f) (heq : 2 * (f 0).re = (coeff n f).re) :
    EqOn f (model n 1 1) disk := by
  have hmax (g : ℂ → ℂ) (hg : Admissible g) : (coeff n g).re ≤ (coeff n f).re := hf.realPartMax hg
  have hPoly := circlePolynomial_eq_square_of_zero_bound_eq hn hf.1.1 hmax heq
  have hlow (j : ℕ) (h0 : 0 < j) (hj : j < n) : coeff j f = 0 :=
    coeff_eq_zero_of_zero_bound_eq h0 hj hf.1.1 hmax heq
  have hf0 : f 0 ≠ 0 := (hf.1.1.2 0 zero_mem_disk).1
  have hc : conj (coeff 0 f) ≠ 0 := by
    intro he
    have h := congrArg (starRingEnd ℂ) he
    exact hf0 (by simpa only [Complex.conj_conj, map_zero, coeff_zero_function] using h)
  have heqC : coeff n f = 2 * f 0 := by
    have hr : 2 * ‖f 0‖ = ‖coeff n f‖ := by
      have hzero : (f 0).re = ‖f 0‖ := (congrArg Complex.re hf.2.1).trans (Complex.ofReal_re _)
      have htop : (coeff n f).re = ‖coeff n f‖ :=
        (congrArg Complex.re hf.2.2).trans (Complex.ofReal_re _)
      rw [← hzero, ← htop]
      exact heq
    calc
      _ = (‖coeff n f‖ : ℂ) := hf.2.2
      _ = ((2 * ‖f 0‖ : ℝ) : ℂ) := congrArg Complex.ofReal hr.symm
      _ = _ := by rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← hf.2.1]
  obtain ⟨sites, support, p, _, _, _, _, hV, hrep⟩ := hf.exists_atom_shape hn
  let ξ (i : support) := AtomMotion.site (p.1 i)
  let H := HerglotzReconstruction.kernelSum ξ p.2
  have hξ (i : support) : ‖ξ i‖ = 1 := AtomMotion.norm_site _
  have hgrid (i : support) : (ξ i) ^ n = -1 := by
    have hv : FirstVariation.V n f (ξ i) = 0 := hV i
    have hroot : (circlePolynomial n f).eval (ξ i) = 0 := by
      rw [eval_circlePolynomial n f (hξ i), hv, Complex.ofReal_zero, mul_zero]
    rw [hPoly] at hroot
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one] at hroot
    exact eq_neg_iff_add_eq_zero.mpr (sq_eq_zero_iff.mp ((mul_eq_zero.mp hroot).resolve_left hc))
  have hH : DifferentiableOn ℂ H disk := HerglotzReconstruction.differentiableOn_kernelSum hξ p.2
  have hrep' : EqOn f (fun z => Complex.exp (-H z)) disk := hrep
  have hHcoeff (k : ℕ) (hk : 0 < k) :
      coeff k H = 2 * ∑ i : support, (p.2 i : ℂ) * (ξ i)⁻¹ ^ k := by
    change coeff k (HerglotzReconstruction.kernelSum ξ p.2) = _
    rw [HerglotzReconstruction.coeff_kernelSum hξ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [if_neg hk.ne']
    ring
  have hrelation (k : ℕ) (h0 : 0 < k) (hk : k ≤ n) : coeff k f = f 0 * (-coeff k H) := by
    have hr := coeff_of_exp_of_coeff_lower_zero (J := fun z => -H z) hf.1.1.1 hH.neg hrep' h0
      (fun j hj hjk => hlow j hj (hjk.trans_le hk))
    simpa only [coeff_neg_function] using hr
  have hmoments (k : ℕ) (h0 : 0 < k) (hk : k < n) :
      (∑ i : support, (p.2 i : ℂ) * (ξ i)⁻¹ ^ k) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (two_ne_zero : (2 : ℂ) ≠ 0)
    rw [← hHcoeff k h0]
    have hr := hrelation k h0 hk.le
    rw [hlow k h0 hk] at hr
    exact neg_eq_zero.mp ((mul_eq_zero.mp hr.symm).resolve_left hf0)
  have hHtop : coeff n H = -(2 * (∑ i : support, (p.2 i : ℂ))) := by
    rw [hHcoeff n hn]
    simp only [inv_pow, hgrid, inv_neg, inv_one, mul_neg, mul_one, Finset.sum_neg_distrib]
  have hmass : (∑ i : support, (p.2 i : ℂ)) = 1 := by
    have hr := hrelation n hn le_rfl
    rw [heqC, hHtop, neg_neg] at hr
    have hcanc := mul_left_cancel₀ hf0 ((mul_comm (2 : ℂ) (f 0)).symm.trans hr)
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (hcanc.symm.trans (mul_one _).symm)
  intro z hz
  have hK := kernelSum_eq_cayley hn ξ p.2 hξ hgrid hmass hmoments hz
  rw [hrep' hz]
  simp only [model, one_mul, H, hK]
theorem isCanonical_of_zero_bound_eq {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (hf : NormalizedGlobalMaximizer n f) (heq : 2 * (f 0).re = (coeff n f).re) :
    IsCanonical n f :=
  ⟨1, 1, norm_one, norm_one, eqOn_model_one_of_zero_bound_eq hn hf heq⟩
theorem isCanonical_of_coeff_re_le_bound_of_exp_neg_one_le_center {n : ℕ} (hn : 0 < n)
    {f : ℂ → ℂ} (hf : NormalizedGlobalMaximizer n f) (hcoeff : (coeff n f).re ≤ bound)
    (hcenter : Real.exp (-1) ≤ (f 0).re) : IsCanonical n f := by
  have hgrid := VariationGrid.coeff_zero_bound hn hf.1.1 (fun _ hg => hf.realPartMax hg)
  have hbound : bound = 2 * Real.exp (-1) := by
    rw [bound, Real.exp_neg, div_eq_mul_inv]
  exact isCanonical_of_zero_bound_eq hn hf (le_antisymm hgrid (calc
    (coeff n f).re ≤ bound := hcoeff
    _ = 2 * Real.exp (-1) := hbound
    _ ≤ 2 * (f 0).re := mul_le_mul_of_nonneg_left hcenter (by norm_num)))
end Krzyz.EqualityRigidity
end Replay_EqualityRigidity
noncomputable section Replay_WeldedConclusion
namespace Krzyz.Proofs.WeldedConclusion
open Set MeasureTheory AtomMotion BoundaryTrace
open scoped BigOperators
theorem equal_coefficient_and_zero_cap_losses {ι : Type*} [Fintype ι] {T A K C : ℝ}
    (hT : 0 < T) (hLower : K ≤ A) (hCorrection : C ≤ 0)
    {r : ι → ℝ} (hR : ∀ i, r i ≤ 0) (hEq : T*(A-K) = (∑ i, r i)+C) :
    A = K ∧ ∀ i, r i = 0 := by
  have hScaled : 0 ≤ T*(A-K) := mul_nonneg hT.le (sub_nonneg.mpr hLower)
  have hSumLe : (∑ i, r i) ≤ 0 := Finset.sum_nonpos (fun i _ => hR i)
  have hSum : (∑ i, r i) = 0 := le_antisymm hSumLe (by linarith only [hScaled,hEq,hCorrection])
  have hScaled₀ : T*(A-K) = 0 := le_antisymm (by linarith only [hEq,hSum,hCorrection]) hScaled
  have h₁ : A = K := sub_eq_zero.mp ((mul_eq_zero.mp hScaled₀).resolve_left hT.ne')
  have hNeg : (∑ i, -r i) = 0 := by rw [Finset.sum_neg_distrib,hSum,neg_zero]
  have hEach := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => neg_nonneg.mpr (hR i))).mp hNeg
  exact ⟨h₁,fun i => neg_eq_zero.mp (hEach i (Finset.mem_univ i))⟩
theorem isCanonical_of_radial_trace_le_reference {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hCoeff : (coeff n (diskFunction p)).re ≤ bound)
    {v : ℝ → ℝ} (hV : Continuous v)
    (hVMean : (∫ y : ℝ in 0..2*Real.pi*(n : ℝ), v y) = 2*Real.pi*(n : ℝ))
    (hLe : ∀ x, scaledTrace (Nat.cast_pos.mpr hn) p hp x ≤ v x) :
    IsCanonical n (diskFunction p) := by
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let T := 2*Real.pi*(n : ℝ)
  have hT : 0 < T := mul_pos Real.two_pi_pos hq
  have hU := continuous_scaledTrace hq p hp
  have hUI : IntervalIntegrable (scaledTrace hq p hp) volume 0 T := hU.intervalIntegrable _ _
  have hVI : IntervalIntegrable v volume 0 T := hV.intervalIntegrable _ _
  have hMean := intervalIntegral.integral_mono hT.le hUI hVI hLe
  rw [integral_scaledTrace_mean hq p hp,hVMean] at hMean
  have hMass : (∑ i, p.2 i) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hT
    change T*(∑ i, p.2 i) ≤ T*1
    rwa [mul_one]
  have hK (i : ι) : kernel (p.1 i) 0 = 1 := by
    have hi : site (p.1 i) ≠ 0 := Complex.exp_ne_zero _
    simp only [kernel,add_zero,sub_zero,div_self hi]
  have hCenter : diskFunction p 0 = (Real.exp (-∑ i, p.2 i) : ℂ) := by
    rw [Complex.ofReal_exp,diskFunction]
    congr 1
    push_cast
    simp only [exponent,hK,mul_one]
  apply EqualityRigidity.isCanonical_of_coeff_re_le_bound_of_exp_neg_one_le_center hn hMax hCoeff
  rw [hCenter,Complex.ofReal_re]
  exact Real.exp_le_exp.mpr (neg_le_neg hMass)
end Krzyz.Proofs.WeldedConclusion
end Replay_WeldedConclusion
noncomputable section Replay_ActualReferenceRadialComparison
namespace Krzyz.Proofs.ActualReferenceRadialComparison
open Filter Set MeasureTheory AtomMotion BoundaryClosed BoundaryTrace BoundaryCapMap
  ActualSourceCapChart ActualRadialInteraction BoundaryCapSupportPeriodization
  ReferenceRadialOrdering WeldedRadialOrdering
open scoped Real Topology
theorem contDiffAt_of_periodic_translate {f : ℝ → ℝ} {d y : ℝ}
    (hp : Function.Periodic f d) (h : ContDiffAt ℝ 2 f (y+d)) :
    ContDiffAt ℝ 2 f y := by
  have hShift : ContDiffAt ℝ 2 (fun x : ℝ => x+d) y := contDiffAt_id.add contDiffAt_const
  exact (h.comp y hShift).congr_of_eventuallyEq (Eventually.of_forall fun x => (hp x).symm)
theorem actual_radial_contDiffAt {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {i : ι} {L R c y : ℝ} (hSign : Signs n p i L R c)
    (hy : y ∈ Ioo ((n : ℝ)*boundaryAngle (n : ℝ) p L) ((n : ℝ)*boundaryAngle (n : ℝ) p R)) :
    ContDiffAt ℝ 2 (scaledTrace (Nat.cast_pos.mpr hn) p hp) y := by
  rw [← image_scaledBoundaryAngle_Ioo (Nat.cast_pos.mpr hn) p hp L R] at hy
  obtain ⟨θ,hθ,rfl⟩ := hy
  have hPos := (hSign.radii hn.ne' hp).1
  obtain ⟨hCrit,hReg⟩ := phase_nonzero_in_cap hn.ne' p hMax hp hSite hPos
  exact contDiffAt_scaledTrace_open_seam n hn p hp hSign.width hPos hθ hCrit
    (hSign.bijective hn hMax hp hSite) (hReg θ hθ)
theorem actual_radial_le_reference_of_contained_caps {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {cut : ℝ} {L R c : ι → ℝ}
    (hSigns : ∀ i, Signs n p i (L i) (R i) (c i))
    (hInside : ∀ i, let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      Ioo (A (L i)) (A (R i)) ⊆ Ico (A cut) (A cut+2*π*(n : ℝ)))
    (hDisj : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      Pairwise fun i j => Disjoint (Ioo (A (L i)) (A (R i))) (Ioo (A (L j)) (A (R j))))
    (hZero : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      ∀ t ∈ Ico (A cut) (A cut+2*π*(n : ℝ)), (∀ i, t ∉ Ioo (A (L i)) (A (R i))) →
        scaledTrace (Nat.cast_pos.mpr hn) p hp t = 0)
    (k : ι → ℤ)
    (hSub : ∀ i, let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      let shift := (k i : ℝ)*(2*π)
      Ioo (A (L i)) (A (R i)) ⊆ Ioo (shift+(π/2-1)) (shift+(3*π/2+1))) :
    ∀ y, scaledTrace (Nat.cast_pos.mpr hn) p hp y ≤ referenceRadialTrace y := by
  let q := (n : ℝ)
  let T := 2*π*q
  let X := fun t => q*boundaryAngle q p t
  let u := scaledTrace (Nat.cast_pos.mpr hn) p hp
  let v := referenceRadialTrace
  let a := fun j : ι×ℤ => X (L j.1)-j.2*T
  let b := fun j : ι×ℤ => X (R j.1)-j.2*T
  let jRef := fun j : ι×ℤ => k j.1 - j.2*(n : ℤ)
  let S := fun j : ι×ℤ => (jRef j : ℝ)*(2*π)
  let A := fun j : ι×ℤ => S j+(π/2-1)
  let B := fun j : ι×ℤ => S j+(3*π/2+1)
  have hq : 0 < q := Nat.cast_pos.mpr hn
  have hT : 0 < T := by dsimp only [T]; positivity
  have hu := continuous_scaledTrace hq p hp
  have huPer : Function.Periodic u T := periodic_scaledTrace hq p hp
  have hvPer : Function.Periodic v T := by
    simpa only [T,q,mul_comm (2*π)] using periodic_referenceRadialTrace.nat_mul n
  have hShift (j : ι×ℤ) : S j = (k j.1 : ℝ)*(2*π)-j.2*T := by
    dsimp only [S,jRef,T,q]
    push_cast
    ring
  have hMem (j : ι×ℤ) (t : ℝ) : t ∈ Ioo (a j) (b j) ↔
      t+j.2*T ∈ Ioo (X (L j.1)) (X (R j.1)) := by
    change (X (L j.1)-j.2*T < t ∧ t < X (R j.1)-j.2*T) ↔
      (X (L j.1) < t+j.2*T ∧ t+j.2*T < X (R j.1))
    constructor <;> intro h <;> exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hSub' (j : ι×ℤ) : Ioo (a j) (b j) ⊆ Ioo (A j) (B j) := by
    intro t ht
    have h := hSub j.1 ((hMem j t).mp ht)
    change S j+(π/2-1) < t ∧ t < S j+(3*π/2+1)
    rw [hShift]
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hCover (t : ℝ) (ht : 0 < u t) : ∃ j, t ∈ Ioo (a j) (b j) := by
    obtain ⟨j,hj,_⟩ := existsUnique_add_zsmul_mem_Ico hT t (X cut)
    have hwin : t+j*T ∈ Ico (X cut) (X cut+T) := by simpa only [zsmul_eq_mul] using hj
    have htj : 0 < u (t+j*T) := (huPer.int_mul j t) ▸ ht
    by_contra! h
    exact htj.ne' (hZero _ hwin (fun i hi => h (i,j) ((hMem (i,j) t).mpr hi)))
  have hActual := (actual_radial_interaction_of_partition n hn p hMax hp hSite hSigns hInside hDisj hZero).1
  refine radial_le_of_contained_welded_caps hq hu continuous_referenceRadialTrace huPer hvPer
    nonneg_referenceRadialTrace a b A B hCover hSub' ?_ ?_
  · intro j y hy
    have hU := actual_radial_contDiffAt n hn p hMax hp hSite (hSigns j.1) ((hMem j y).mp hy)
    have hpu : Function.Periodic u (j.2*T) := by
      simpa only [zsmul_eq_mul] using huPer.zsmul j.2
    have hv := hSub' j hy
    have hBase : y-S j ∈ Ioo (π/2-1) (3*π/2+1) := by
      change S j+(π/2-1) < y ∧ y < S j+(3*π/2+1) at hv
      exact ⟨by linarith only [hv.1],by linarith only [hv.2]⟩
    have hpv : Function.Periodic v (-S j) := by
      simpa only [S,zsmul_eq_mul,Int.cast_neg,neg_mul] using periodic_referenceRadialTrace.zsmul (-(jRef j))
    have hV : ContDiffAt ℝ 2 v (y + -S j) := by
      simpa only [sub_eq_add_neg] using (contDiffAt_referenceRadialTrace hBase)
    exact ⟨contDiffAt_of_periodic_translate hpu hU, contDiffAt_of_periodic_translate hpv hV⟩
  · intro j y hy
    have hEq : (Ioo (a j) (b j)).indicator u = shiftedCut T u (X ∘ L) (X ∘ R) j := by
      funext t
      unfold shiftedCut
      simp only [Function.comp_apply]
      by_cases ht : t ∈ Ioo (a j) (b j)
      · rw [indicator_of_mem ht,if_pos ((hMem j t).mp ht)]
        exact (huPer.int_mul j.2 t).symm
      · rw [indicator_of_notMem ht,if_neg (fun h => ht ((hMem j t).mpr h))]
    exact ⟨by rw [hEq]; exact (hActual j y ((hMem j y).mp hy)).1,
      reference_radial_weld_on_lift n hn (jRef j) (hSub' j hy)⟩
end Krzyz.Proofs.ActualReferenceRadialComparison
end Replay_ActualReferenceRadialComparison
noncomputable section Replay_WeldedCoefficientDifference
namespace Krzyz.Proofs.WeldedCoefficientDifference
open Set MeasureTheory
open scoped BigOperators
theorem coefficient_difference_of_symmetric_pairing {ι : Type*} [Fintype ι]
    {T M K : ℝ} (I : ι → Set ℝ)
    (u v Lu Lv : ι → ℝ → ℝ) (forcing : ℝ → ℝ)
    (hSupport : ∀ i t, t ∉ I i → u i t = 0)
    (hForcing : ∑ i, (∫ t : ℝ, u i t * forcing t) = -T*M)
    (hReference : ∑ i, (∫ t : ℝ, v i t) = -T*K)
    (hMixedUV : ∀ i, Integrable (fun t => u i t * Lv i t))
    (hMixedVU : ∀ i, Integrable (fun t => v i t * Lu i t))
    (hForceInt : ∀ i, Integrable (fun t => u i t * forcing t))
    (hReferenceInt : ∀ i, Integrable (v i))
    (hSymmetry : ∑ i, (∫ t : ℝ, u i t * Lv i t) = ∑ i, (∫ t : ℝ, v i t * Lu i t)) :
    T*(M-K) =
      (∑ i, (∫ t in I i, u i t * (Lv i t - forcing t))) +
      ∑ i, (∫ t : ℝ, v i t * (1-Lu i t)) := by
  have hFirst (i : ι) :
      (∫ t in I i, u i t * (Lv i t-forcing t)) =
        (∫ t : ℝ, u i t*Lv i t) - ∫ t : ℝ, u i t*forcing t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => by rw [hSupport i t ht,zero_mul])]
    simp_rw [mul_sub]
    exact integral_sub (hMixedUV i) (hForceInt i)
  have hSecond (i : ι) :
      (∫ t : ℝ, v i t*(1-Lu i t)) =
        (∫ t : ℝ, v i t) - ∫ t : ℝ, v i t*Lu i t := by
    simp_rw [mul_sub,mul_one]
    exact integral_sub (hReferenceInt i) (hMixedVU i)
  simp_rw [hFirst,hSecond,Finset.sum_sub_distrib]
  rw [hForcing,hReference,hSymmetry]
  ring
theorem reference_correction_nonpos {ι : Type*} [Fintype ι]
    (v Lu : ι → ℝ → ℝ)
    (hv : ∀ i, ∀ᵐ t : ℝ, v i t ≤ 0)
    (hResidual : ∀ i, ∀ᵐ t : ℝ, 0 ≤ 1-Lu i t) :
    (∑ i, (∫ t : ℝ, v i t*(1-Lu i t))) ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  apply integral_nonpos_of_ae
  filter_upwards [hv i,hResidual i] with t ht h
  exact mul_nonpos_of_nonpos_of_nonneg ht h
theorem integral_Ico_period_eq_origin {T a : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : Function.Periodic f T) :
    (∫ t in Ico a (a+T), f t) = ∫ t in Ico 0 T, f t := by
  rw [integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (le_add_of_nonneg_right hT.le),
    ← intervalIntegral.integral_of_le hT.le]
  simpa only [zero_add] using hf.intervalIntegral_add_eq a 0
theorem sum_integral_cut_pair_eq_period {ι : Type*} [Fintype ι]
    {T a : ℝ} (hT : 0 < T) (L R : ι → ℝ) (u forcing : ℝ → ℝ)
    (hPeriod : Function.Periodic (fun t => u t*forcing t) T)
    (hInside : ∀ i, Ioo (L i) (R i) ⊆ Ico a (a+T))
    (hDisj : Pairwise fun i j => Disjoint (Ioo (L i) (R i)) (Ioo (L j) (R j)))
    (hZero : ∀ t ∈ Ico a (a+T), (∀ i, t ∉ Ioo (L i) (R i)) → u t = 0)
    (hInt : ∀ i, Integrable (fun t => (if t ∈ Ioo (L i) (R i) then u t else 0)*forcing t)) :
    (∑ i, (∫ t : ℝ, (if t ∈ Ioo (L i) (R i) then u t else 0)*forcing t)) =
      ∫ t in Ico 0 T, u t*forcing t := by
  classical
  let F (i : ι) (t : ℝ) := (if t ∈ Ioo (L i) (R i) then u t else 0)*forcing t
  have hPair (t : ℝ) (ht : t ∈ Ico a (a+T)) : (∑ i, F i t) = u t*forcing t := by
    by_cases hex : ∃ i, t ∈ Ioo (L i) (R i)
    · obtain ⟨i,hi⟩ := hex
      rw [Finset.sum_eq_single i]
      · simp only [F,if_pos hi]
      · intro j _ hj
        have hn : t ∉ Ioo (L j) (R j) := fun hj' => Set.disjoint_left.mp (hDisj hj) hj' hi
        simp only [F,if_neg hn,zero_mul]
      · exact fun h => (h (Finset.mem_univ i)).elim
    · have hOut (i : ι) : t ∉ Ioo (L i) (R i) := fun h => hex ⟨i,h⟩
      simp [F,hZero t ht hOut]
  have hRestrict (i : ι) : (∫ t in Ico a (a+T), F i t) = ∫ t : ℝ, F i t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      have hOut : t ∉ Ioo (L i) (R i) := fun hp => ht (hInside i hp)
      simp only [F,if_neg hOut,zero_mul]
  calc
    _ = ∑ i, (∫ t in Ico a (a+T), F i t)  := by
      change (∑ i, ∫ t : ℝ, F i t) = _
      simp_rw [hRestrict]
    _ = ∫ t in Ico a (a+T), ∑ i, F i t := by
      symm
      exact integral_finsetSum _ fun i _ => (hInt i).restrict
    _ = ∫ t in Ico a (a+T), u t*forcing t :=
      setIntegral_congr_fun measurableSet_Ico hPair
    _ = _ := integral_Ico_period_eq_origin hT hPeriod
end Krzyz.Proofs.WeldedCoefficientDifference
end Replay_WeldedCoefficientDifference
noncomputable section Replay_ActualWeldedCoefficientDifference
namespace Krzyz.Proofs.ActualWeldedCoefficientDifference
open Set MeasureTheory AtomMotion BoundaryClosed BoundaryTrace BoundaryCapMap
  BoundaryCapSupportPeriodization ActualRadialInteraction WeldedCoefficientDifference
open scoped BigOperators
theorem actual_radial_forcing_pairing {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    {cut : ℝ} {L R : ι → ℝ}
    (hInside : ∀ i, let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      Ioo (A (L i)) (A (R i)) ⊆ Ico (A cut) (A cut+2*Real.pi*(n : ℝ)))
    (hDisj : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      Pairwise fun i j => Disjoint (Ioo (A (L i)) (A (R i))) (Ioo (A (L j)) (A (R j))))
    (hZero : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      ∀ t ∈ Ico (A cut) (A cut+2*Real.pi*(n : ℝ)),
        (∀ i, t ∉ Ioo (A (L i)) (A (R i))) →
        scaledTrace (Nat.cast_pos.mpr hn) p hp t = 0) :
    let q := (n : ℝ)
    let T := 2*Real.pi*q
    let A := fun t => q*boundaryAngle q p t
    let u := scaledTrace (Nat.cast_pos.mpr hn) p hp
    let ui := fun i => shiftedCut T u (A ∘ L) (A ∘ R) (i,0)
    (∀ i, Integrable (fun t => ui i t*(2*Real.cos t))) ∧
      (∑ i, ∫ t : ℝ, ui i t*(2*Real.cos t)) = -T*(Krzyz.coeff n (diskFunction p)).re := by
  dsimp only
  classical
  let q := (n : ℝ)
  let T := 2*Real.pi*q
  let A := fun t => q*boundaryAngle q p t
  have hq : 0 < q := Nat.cast_pos.mpr hn
  have hT : 0 < T := by dsimp [T]; positivity
  let u := scaledTrace hq p hp
  let Q := fun t : ℝ => 2*Real.cos t
  have hU := continuous_scaledTrace hq p hp
  have hQ : Continuous Q := continuous_const.mul Real.continuous_cos
  have huT : Function.Periodic u T := periodic_scaledTrace hq p hp
  have hQT : Function.Periodic Q T := by
    intro t
    have hc := Real.cos_add_nat_mul_two_pi t n
    change 2*Real.cos (t+T) = 2*Real.cos t
    rw [show T = (n:ℝ)*(2*Real.pi) by dsimp [T,q]; ring,hc]
  have hInt (i : ι) :
      Integrable (fun t => (if t ∈ Ioo (A (L i)) (A (R i)) then u t else 0)*Q t) := by
    have hC : Continuous (fun t => u t * Q t) := hU.mul hQ
    have hi : IntegrableOn (fun t => u t*Q t) (Ioo (A (L i)) (A (R i))) :=
      (hC.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hEq : (fun t => (if t ∈ Ioo (A (L i)) (A (R i)) then u t else 0)*Q t) =
        (Ioo (A (L i)) (A (R i))).indicator (fun t => u t*Q t) := by
      funext t
      by_cases ht : t ∈ Ioo (A (L i)) (A (R i))
      · simp only [if_pos ht,indicator_of_mem ht]
      · simp only [if_neg ht,indicator_of_notMem ht,zero_mul]
    rw [hEq]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr hi
  refine ⟨?_,?_⟩
  · intro i
    simpa [shiftedCut,A,Q,u] using hInt i
  have hSum := sum_integral_cut_pair_eq_period hT (A ∘ L) (A ∘ R) u Q
    (huT.mul hQT) hInside hDisj hZero hInt
  have hFourier : (∫ t in Ico 0 T, u t*Q t) = -T*(Krzyz.coeff n (diskFunction p)).re := by
    rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hT.le]
    have h : (fun t => u t*Q t) = fun t => 2*(u t*Real.cos t) := by
      funext t
      dsimp [Q]
      ring
    rw [h,intervalIntegral.integral_const_mul]
    exact integral_scaledTrace_cos hn p hp
  simpa [shiftedCut,A,Q,u] using hSum.trans hFourier
theorem actual_coefficient_difference_and_reference_nonpos {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {cut : ℝ} {L R c : ι → ℝ}
    (hSigns : ∀ i, ActualSourceCapChart.Signs n p i (L i) (R i) (c i))
    (hInside : ∀ i, let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      Ioo (A (L i)) (A (R i)) ⊆ Ico (A cut) (A cut+2*Real.pi*(n : ℝ)))
    (hDisj : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      Pairwise fun i j => Disjoint (Ioo (A (L i)) (A (R i))) (Ioo (A (L j)) (A (R j))))
    (hZero : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      ∀ t ∈ Ico (A cut) (A cut+2*Real.pi*(n : ℝ)),
        (∀ i, t ∉ Ioo (A (L i)) (A (R i))) →
        scaledTrace (Nat.cast_pos.mpr hn) p hp t = 0)
    (K : ℝ) (vTotal : ℝ → ℝ) (v : ι → ℝ → ℝ)
    (hv : ∀ i, ∀ᵐ t : ℝ, v i t ≤ 0)
    (hVInt : ∀ i, Integrable (v i))
    (hMean : (∑ i, ∫ t : ℝ, v i t) = -(2*Real.pi*(n : ℝ))*K) :
    let q := (n : ℝ)
    let T := 2*Real.pi*q
    let A := fun t => q*boundaryAngle q p t
    let u := scaledTrace (Nat.cast_pos.mpr hn) p hp
    let ui := fun i => shiftedCut T u (A ∘ L) (A ∘ R) (i,0)
    let Lu := fun i => weldedTraceOperator q u (ui i)
    let Lv := fun i => weldedTraceOperator q vTotal (v i)
    (∀ i, Integrable (fun t => ui i t*Lv i t)) →
    (∀ i, Integrable (fun t => v i t*Lu i t)) →
    ((∑ i, ∫ t : ℝ, ui i t*Lv i t) = ∑ i, ∫ t : ℝ, v i t*Lu i t) →
    (T*((Krzyz.coeff n (diskFunction p)).re-K) =
      (∑ i, ∫ t in Ioo (A (L i)) (A (R i)), ui i t*(Lv i t-2*Real.cos t)) +
      ∑ i, ∫ t : ℝ, v i t*(1-Lu i t)) ∧
    (0 ≥ ∑ i, ∫ t : ℝ, v i t*(1-Lu i t)) ∧
    ((∑ i, ∫ t in Ioo (A (L i)) (A (R i)), ui i t*(Lv i t-2*Real.cos t)) < 0 →
      (Krzyz.coeff n (diskFunction p)).re < K) := by
  dsimp only
  intro hUV hVU hSym
  let q := (n : ℝ)
  let T := 2*Real.pi*q
  let A := fun t => q*boundaryAngle q p t
  let u := scaledTrace (Nat.cast_pos.mpr hn) p hp
  let ui := fun i => shiftedCut T u (A ∘ L) (A ∘ R) (i,0)
  let Lu := fun i => weldedTraceOperator q u (ui i)
  let Lv := fun i => weldedTraceOperator q vTotal (v i)
  let I := fun i => Ioo (A (L i)) (A (R i))
  have hSupp (i : ι) (t : ℝ) (ht : t ∉ I i) : ui i t = 0 := by
    simp [ui,shiftedCut,I,ht]
  obtain ⟨hQInt,hQ⟩ := actual_radial_forcing_pairing n hn p hp hInside hDisj hZero
  have hRes := (actual_radial_interaction_of_partition n hn p hMax hp hSite
    hSigns hInside hDisj hZero).2
  have hDiff := coefficient_difference_of_symmetric_pairing I ui v Lu Lv
    (fun t => 2*Real.cos t) hSupp hQ hMean hUV hVU hQInt hVInt hSym
  have hNonpos := reference_correction_nonpos v Lu hv
    (fun i => Filter.Eventually.of_forall (hRes i))
  refine ⟨hDiff,hNonpos,?_⟩
  intro hRadial
  have hT : 0 < T := by dsimp [T,q]; positivity
  have hScaled : T*((Krzyz.coeff n (diskFunction p)).re-K) < 0 :=
    hDiff.trans_lt (add_neg_of_neg_of_nonpos hRadial hNonpos)
  exact sub_neg.mp (neg_of_mul_neg_right hScaled hT.le)
end Krzyz.Proofs.ActualWeldedCoefficientDifference
end Replay_ActualWeldedCoefficientDifference
noncomputable section Replay_CosineContactLobes
namespace Krzyz.CosineContactLobes
open Set
def center (k : ℤ) : ℝ := (k : ℝ) * (2 * Real.pi)
theorem center_strictMono : StrictMono center := by
  intro k l hkl
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hkl) (by positivity)
theorem center_add_one (k : ℤ) : center (k + 1) = center k + 2 * Real.pi := by
  unfold center
  push_cast
  ring
theorem cos_zero_at_right_endpoint (k : ℤ) :
    Real.cos (center k + Real.pi / 2) = 0 := by
  rw [add_comm]
  exact (Real.cos_add_int_mul_two_pi (Real.pi / 2) k).trans Real.cos_pi_div_two
theorem existsUnique_center_of_cos_pos {x : ℝ} (hx : 0 < Real.cos x) :
    ∃! k : ℤ, |x - center k| < Real.pi / 2 := by
  let P := 2 * Real.pi
  let k := ⌊x / P + 1 / 2⌋
  have hP : 0 < P := by dsimp only [P]; positivity
  have hlo : (k : ℝ) - 1 / 2 ≤ x / P := by
    dsimp only [k]
    have h := Int.floor_le (x / P + 1 / 2)
    linarith only [h]
  have hhi : x / P < (k : ℝ) + 1 / 2 := by
    dsimp only [k]
    have h := Int.lt_floor_add_one (x / P + 1 / 2)
    linarith only [h]
  have hl : -Real.pi ≤ x - center k := by
    have h := (le_div_iff₀ hP).mp hlo
    change ((k : ℝ) - 1 / 2) * (2 * Real.pi) ≤ x at h
    unfold center
    linarith only [h]
  have hr : x - center k < Real.pi := by
    have h := (div_lt_iff₀ hP).mp hhi
    change x < ((k : ℝ) + 1 / 2) * (2 * Real.pi) at h
    unfold center
    linarith only [h]
  have hC : 0 < Real.cos (x - center k) := by simpa only [center, Real.cos_sub_int_mul_two_pi] using hx
  have hk : |x - center k| < Real.pi / 2 := by
    apply abs_lt.mpr
    constructor
    · by_contra! h
      have hneg := Real.cos_nonpos_of_pi_div_two_le_of_le
        (show Real.pi / 2 ≤ -(x - center k) by linarith only [h])
        (show -(x - center k) ≤ Real.pi + Real.pi / 2 by linarith only [hl, Real.pi_pos])
      rw [Real.cos_neg] at hneg
      exact hC.not_ge hneg
    · by_contra! h
      exact hC.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith only [hr, Real.pi_pos]))
  refine ⟨k, hk, ?_⟩
  intro l hl
  have hAvoid (i j : ℤ) (hi : |x - center i| < Real.pi / 2)
      (hj : |x - center j| < Real.pi / 2) (hij : i < j) : False := by
    have hStep : center i + 2 * Real.pi ≤ center j := by
      rw [← center_add_one]
      exact center_strictMono.monotone (by omega)
    linarith only [(abs_lt.mp hi).2, (abs_lt.mp hj).1, hStep, Real.pi_pos]
  obtain h | h | h := lt_trichotomy l k
  · exact (hAvoid l k hl hk h).elim
  · exact h
  · exact (hAvoid k l hk hl h).elim
theorem all_same_center_on_Icc {a b : ℝ} {k : ℤ}
    (ha : |a - center k| < Real.pi / 2) (hCos : ∀ x ∈ Icc a b, 0 < Real.cos x) :
    ∀ x ∈ Icc a b, |x - center k| < Real.pi / 2 := by
  have hNear := abs_lt.mp ha
  have hMax : b < center k + Real.pi / 2 := by
    by_contra! hFar
    have he := hCos _ ⟨by linarith only [hNear.2], hFar⟩
    rw [cos_zero_at_right_endpoint] at he
    exact (lt_irrefl _ he)
  intro x hx
  exact abs_lt.mpr ⟨by linarith only [hNear.1, hx.1], by linarith only [hMax, hx.2]⟩
theorem center_index_lt_of_pi_lt_width {a b : ℝ} {k l : ℤ}
    (hWidth : Real.pi < b - a) (ha : |a - center k| < Real.pi / 2)
    (hb : |b - center l| < Real.pi / 2) : k < l := by
  by_contra! h
  have hc := center_strictMono.monotone h
  linarith only [(abs_lt.mp ha).1, (abs_lt.mp hb).2, hc, hWidth]
theorem exists_positive_span {a b : ℝ} {k l : ℤ}
    (hWidth : Real.pi < b - a) (ha : |a - center k| < Real.pi / 2)
    (hb : |b - center l| < Real.pi / 2) :
    ∃ m : ℕ, 0 < m ∧ l = k + (m : ℤ) ∧
      (b - center k) = (m : ℝ) * (2 * Real.pi) - (center l - b) := by
  have hkl := center_index_lt_of_pi_lt_width hWidth ha hb
  let m := (l - k).toNat
  have hm : (m : ℤ) = l - k := Int.toNat_of_nonneg (by omega)
  have hM : 0 < m := by omega
  have hL : l = k + (m : ℤ) := by omega
  refine ⟨m, hM, hL, ?_⟩
  unfold center
  rw [hL]
  push_cast
  ring
end Krzyz.CosineContactLobes
end Replay_CosineContactLobes
noncomputable section Replay_ActualCapConclusion
namespace Krzyz.Proofs.ActualCapConclusion
open Set Filter MeasureTheory AtomMotion BoundaryClosed BoundaryTrace BoundaryCapMap
  BoundaryCapSupportPeriodization ActualSourceCapChart ActualRadialSpanComparison
  ActualReferenceRadialComparison ActualWeldedCoefficientDifference CosineContactLobes
  ReferenceRadialOrdering ReferenceResidual ReferenceFiniteAngular WeldedConclusion
open scoped BigOperators Real
theorem canonical_of_compared_caps {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {cut : ℝ} {L R c : ι → ℝ} (hSigns : ∀ i, Signs n p i (L i) (R i) (c i))
    (hInside : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      ∀ i, A cut < A (L i) ∧ A (R i) < A cut+2*π*(n : ℝ))
    (hSep : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      ∀ i j, i ≠ j → A (R i) < A (L j) ∨ A (R j) < A (L i))
    (hZero : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      ∀ t ∈ Ico (A cut) (A cut+2*π*(n : ℝ)), (∀ i, t ∉ Ioo (A (L i)) (A (R i))) →
        scaledTrace (Nat.cast_pos.mpr hn) p hp t = 0)
    (k : ι → ℤ) (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hOffsets : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      ∀ i, |A (L i)-center (k i)| ≤ 881/1000 ∧
        |center (k i)+2*(m i : ℝ)*π-A (R i)| ≤ 881/1000)
    (hMoments : ∀ {j : ℕ} {α β s : ℝ}, 2 ≤ j → |α| ≤ 881/1000 → |β| ≤ 881/1000 →
      s ∈ Icc 0 1 → momentPlus j α β s < 0 ∧ momentMinus j α β s < 0)
    (vTotal : ℝ → ℝ) (v : ι → ℝ → ℝ) (hv : ∀ i, ∀ᵐ t : ℝ, v i t ≤ 0)
    (hVInt : ∀ i, Integrable (v i))
    (hMean : (∑ i, ∫ t : ℝ, v i t) = -(2*π*(n : ℝ))*bound) :
    let q := (n : ℝ)
    let T := 2*π*q
    let A := fun t => q*boundaryAngle q p t
    let u := scaledTrace (Nat.cast_pos.mpr hn) p hp
    let ui := fun i => shiftedCut T u (A ∘ L) (A ∘ R) (i,0)
    let Lu := fun i => weldedTraceOperator q u (ui i)
    let Lv := fun i => weldedTraceOperator q vTotal (v i)
    let I := fun i => Ioo (A (L i)) (A (R i))
    (∀ i, Integrable (fun t => ui i t*Lv i t)) →
    (∀ i, Integrable (fun t => v i t*Lu i t)) →
    ((∑ i, ∫ t : ℝ, ui i t*Lv i t) = ∑ i, ∫ t : ℝ, v i t*Lu i t) →
    (∀ i, ∀ᵐ t ∂(volume.restrict (I i)),
      Lv i t-2*Real.cos t ≤ bound*spanLoad (m i) (t-center (k i))) →
    (∀ i, m i = 1 → ∀ᵐ t ∂(volume.restrict (I i)),
      t ∉ Icc (center (k i)+(π/2-1)) (center (k i)+(3*π/2+1)) → Lv i t-2*Real.cos t < 0) →
    IsCanonical n (diskFunction p) := by
  dsimp only
  intro hUV hVU hSym hMajor hStrict
  classical
  let q := (n : ℝ)
  let T := 2*π*q
  let A := fun t => q*boundaryAngle q p t
  let u := scaledTrace (Nat.cast_pos.mpr hn) p hp
  let ui := fun i => shiftedCut T u (A ∘ L) (A ∘ R) (i,0)
  let I := fun i => Ioo (A (L i)) (A (R i))
  let residual := fun i t => weldedTraceOperator q vTotal (v i) t-2*Real.cos t
  let loss := fun i => ∫ t in I i, u t*residual i t
  let α := fun i => A (L i)-center (k i)
  let β := fun i => center (k i)+2*(m i : ℝ)*π-A (R i)
  have hq : 0 < q := Nat.cast_pos.mpr hn
  have hT : 0 < T := mul_pos Real.two_pi_pos hq
  have hK : 0 < bound := by unfold bound; positivity
  have hU : Continuous u := continuous_scaledTrace hq p hp
  have hIn : ∀ i, I i ⊆ Ico (A cut) (A cut+T) :=
    fun i _ ht => ⟨((hInside i).1.trans ht.1).le,ht.2.trans (hInside i).2⟩
  have hDisj : Pairwise fun i j => Disjoint (I i) (I j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro t hi hj
    rcases hSep i j hij with h | h
    · exact (hj.1.trans (hi.2.trans h)).false
    · exact (hi.1.trans (hj.2.trans h)).false
  have hPos (i : ι) (t : ℝ) (ht : t ∈ I i) : 0 < u t := by
    change t ∈ Ioo (A (L i)) (A (R i)) at ht
    rw [← image_scaledBoundaryAngle_Ioo hq p hp (L i) (R i)] at ht
    obtain ⟨θ,hθ,rfl⟩ := ht
    change 0 < scaledTrace hq p hp (q * boundaryAngle q p θ)
    rw [scaledTrace_at_boundaryAngle hq p hp]
    exact mul_pos hq (((hSigns i).radii hn.ne' hp).1 θ hθ)
  have hCut (i : ι) {t : ℝ} (ht : t ∈ I i) : ui i t = u t := by
    simp only [ui,shiftedCut,Int.cast_zero,zero_mul,add_zero,Function.comp_apply]
    exact if_pos ht
  have hQL := (actual_radial_forcing_pairing n hn p hp hIn hDisj hZero).1
  have hInt (i : ι) : IntegrableOn (fun t => u t*residual i t) (I i) := by
    have hRaw : Integrable (fun t => ui i t*residual i t) := by
      simp only [residual,mul_sub]
      exact (hUV i).sub (hQL i)
    exact hRaw.integrableOn.congr_fun
      (fun t ht => congrArg (fun x => x*residual i t) (hCut i ht)) measurableSet_Ioo
  have hLossEq (i : ι) : (∫ t in I i, ui i t*residual i t) = loss i :=
    setIntegral_congr_fun measurableSet_Ioo (fun t ht => congrArg (fun x => x*residual i t) (hCut i ht))
  have hLong (i : ι) (h₂ : 2 ≤ m i) :
      (∫ t in I i, u t*spanLoad (m i) (t-center (k i))) < 0 := by
    have hLeft : A (L i) = center (k i)+α i := by dsimp only [α]; ring
    have hRight : A (R i) = center (k i)+2*(m i : ℝ)*π-β i := by dsimp only [β]; ring
    have hBoth (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
        momentPlus (m i) (α i) (β i) s ≤ 0 ∧ momentMinus (m i) (α i) (β i) s ≤ 0 :=
      (hMoments h₂ (hOffsets i).1 (hOffsets i).2 ⟨hs.1.le,hs.2.le⟩).imp le_of_lt le_of_lt
    have hZeroMoment : momentPlus (m i) (α i) (β i) 0 < 0 :=
      (hMoments h₂ (hOffsets i).1 (hOffsets i).2 ⟨le_rfl,zero_le_one⟩).1
    exact (actual_cap_span_integral_le n hn p hMax hp hSite hSigns hInside hSep hZero i
      hLeft hRight hBoth).2 hZeroMoment
  have hLoss (i : ι) : loss i ≤ 0 ∧ (2 ≤ m i → loss i < 0) :=
    cap_loss_nonpos_and_strict (hm i) hU (fun t ht => (hPos i t ht).le) hK (hMajor i) (hInt i) (hLong i)
  obtain ⟨hEq,hCorrection,_⟩ := actual_coefficient_difference_and_reference_nonpos n hn p hMax hp hSite
    hSigns hIn hDisj hZero bound vTotal v hv hVInt hMean hUV hVU hSym
  change T*((coeff n (diskFunction p)).re-bound) = (∑ i, ∫ t in I i, ui i t*residual i t) + _ at hEq
  simp_rw [hLossEq] at hEq
  have hLower : bound ≤ (coeff n (diskFunction p)).re := by
    have hNorm : ‖coeff n (model n 1 1)‖ = bound := norm_coeff_model hn (by simp) (by simp)
    rw [hMax.2.2,Complex.ofReal_re,← hNorm]
    exact hMax.1.2 _ (model_admissible hn (by simp) (by simp))
  obtain ⟨hCoeff,hEach⟩ := equal_coefficient_and_zero_cap_losses (r := loss)
    hT hLower hCorrection (fun i => (hLoss i).1) hEq
  have hOne (i : ι) : m i = 1 := by
    have hNot (h : 2 ≤ m i) : False := ((hLoss i).2 h).ne (hEach i)
    have hUpper : m i < 2 := lt_of_not_ge hNot
    exact le_antisymm (Nat.le_of_lt_succ hUpper) (hm i)
  have hSub (i : ι) : I i ⊆ Ioo (center (k i)+(π/2-1)) (center (k i)+(3*π/2+1)) := by
    apply WeldedMaximumPrinciple.interval_subset_of_zero_residual_ae (hPos i) _
      (hStrict i (hOne i)) (hInt i) (hEach i)
    filter_upwards [hMajor i] with t ht
    rw [hOne i] at ht
    exact ht.trans (mul_nonpos_of_nonneg_of_nonpos hK.le (span_one_nonpos _))
  have hLe := actual_radial_le_reference_of_contained_caps n hn p hMax hp hSite
    hSigns hIn hDisj hZero k hSub
  exact isCanonical_of_radial_trace_le_reference hn p hp hMax hCoeff.le
    continuous_referenceRadialTrace (integral_referenceRadialTrace_multiple n) hLe
end Krzyz.Proofs.ActualCapConclusion
end Replay_ActualCapConclusion
noncomputable section Replay_BoundaryEndpointDomination
open Filter MeasureTheory Set Krzyz.AtomMotion
namespace Krzyz.BoundaryCapMap
theorem integral_Ioi_endpoint_tail {r H : ℝ} (hr : 0 < r) :
    (∫ s : ℝ in Ioi r, H * s ^ (-(3 : ℝ) / 2)) =
      2 * H * r ^ (-(1 : ℝ) / 2) := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) / 2 < -1) hr]
  rw [show -(3 : ℝ) / 2 + 1 = -(1 : ℝ) / 2 by norm_num]
  ring
theorem endpoint_sqrt_div_sq {s : ℝ} (hs : 0 < s) :
    Real.sqrt s / s ^ (2 : ℕ) = s ^ (-(3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hs]
  norm_num
theorem endpoint_half_radius_rpow_le {d : ℝ} (hd : 0 < d) :
    (d / 2) ^ (-(1 : ℝ) / 2) ≤ 2 * d ^ (-(1 : ℝ) / 2) := by
  rw [div_eq_mul_inv, Real.mul_rpow hd.le (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have h₂ : (2 : ℝ)⁻¹ ^ (-(1 : ℝ) / 2) ≤ 2 := by
    rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show -(-(1 : ℝ) / 2) = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  exact (mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hd.le _)).trans_eq (mul_comm _ _)
theorem endpoint_deficit_integral_bound {delta : ℝ → ℝ}
    (hm : Measurable delta) (heven : ∀ s, delta (-s) = delta s)
    {d B H M : ℝ} (hd : 0 < d) (hB : 0 ≤ B) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hlocal : ∀ s, |s| ≤ d / 2 → |delta s| ≤ B * d ^ (-(3 : ℝ) / 2) * s ^ 2)
    (hHolder : ∀ s, |delta s| ≤ H * Real.sqrt |s|)
    (hbounded : ∀ s, |delta s| ≤ M) :
    Integrable (fun s : ℝ => |delta s| / s ^ 2) ∧
      (∫ s : ℝ, |delta s| / s ^ 2) ≤ (B + 8 * H) * d ^ (-(1 : ℝ) / 2) := by
  let r := d / 2
  let K := B * d ^ (-(3 : ℝ) / 2)
  let f := fun s : ℝ => |delta s| / s ^ 2
  have hr : 0 < r := half_pos hd
  have hK : 0 ≤ K := mul_nonneg hB (Real.rpow_nonneg hd.le _)
  have hf : Integrable f :=
    integrable_line_dividedDifference (by simpa only [Real.norm_eq_abs] using hm.norm) hr hK hM
      (fun s hs => by simpa only [abs_abs] using hlocal s hs)
      (fun s => by simpa only [abs_abs] using hbounded s)
  refine ⟨hf, ?_⟩
  have hfe (s : ℝ) : f |s| = f s := by
    by_cases hs : 0 ≤ s
    · rw [abs_of_nonneg hs]
    · rw [abs_of_neg (lt_of_not_ge hs)]
      simp only [f, heven, neg_sq]
  have hHalf : (∫ s : ℝ, f s) = 2 * ∫ s : ℝ in Ioi 0, f s := by
    calc
      _ = ∫ s : ℝ, f |s| := integral_congr_ae (Eventually.of_forall fun s => (hfe s).symm)
      _ = _ := integral_comp_abs
  have hNear : (∫ s : ℝ in Ioc 0 r, f s) ≤ K * r := by
    have hi : IntegrableOn (fun _ : ℝ => K) (Ioc 0 r) := integrable_const _
    calc
      _ ≤ ∫ s : ℝ in Ioc 0 r, K := by
        apply setIntegral_mono_on hf.integrableOn hi measurableSet_Ioc
        intro s hs
        have hsr : |s| ≤ r := by simpa only [abs_of_pos hs.1] using hs.2
        exact (div_le_iff₀ (sq_pos_of_pos hs.1)).mpr (hlocal s hsr)
      _ = _ := by
        rw [← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_const]
        simp [smul_eq_mul, mul_comm]
  have hFar : (∫ s : ℝ in Ioi r, f s) ≤ 2 * H * r ^ (-(1 : ℝ) / 2) := by
    have hi := (integrableOn_Ioi_rpow_of_lt (show -(3 : ℝ) / 2 < -1 by norm_num) hr).const_mul H
    calc
      _ ≤ ∫ s : ℝ in Ioi r, H * s ^ (-(3 : ℝ) / 2) := by
        apply setIntegral_mono_on hf.integrableOn hi measurableSet_Ioi
        intro s hs
        have hs0 : 0 < s := hr.trans hs
        have ht := hHolder s
        rw [abs_of_pos hs0] at ht
        change |delta s| / s ^ 2 ≤ _
        calc
          _ ≤ (H * Real.sqrt s) / s ^ 2 :=
            div_le_div_of_nonneg_right ht (sq_nonneg s)
          _ = _ := by rw [mul_div_assoc, endpoint_sqrt_div_sq hs0]
      _ = _ := integral_Ioi_endpoint_tail hr
  have hSplit : (∫ s : ℝ in Ioi 0, f s) =
      (∫ s : ℝ in Ioc 0 r, f s) + ∫ s : ℝ in Ioi r, f s := by
    rw [← Ioc_union_Ioi_eq_Ioi hr.le]
    apply setIntegral_union
    · exact Set.disjoint_left.mpr fun _ h₁ h₂ => (lt_irrefl _ (h₂.trans_le h₁.2))
    · exact measurableSet_Ioi
    · exact hf.integrableOn
    · exact hf.integrableOn
  have hLocalScale : 2 * (K * r) = B * d ^ (-(1 : ℝ) / 2) := by
    unfold K r
    calc
      _ = B * (d ^ (-(3 : ℝ) / 2) * d) := by ring
      _ = _ := by
        have he := Real.rpow_add hd (-(3 : ℝ) / 2) 1
        rw [Real.rpow_one] at he
        rw [← he]
        norm_num
  have hTailScale : 2 * (2 * H * r ^ (-(1 : ℝ) / 2)) ≤
      (8 * H) * d ^ (-(1 : ℝ) / 2) := by
    calc
      _ = (4 * H) * r ^ (-(1 : ℝ) / 2) := by ring
      _ ≤ (4 * H) * (2 * d ^ (-(1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (endpoint_half_radius_rpow_le hd) (by positivity)
      _ = _ := by ring
  change (∫ s : ℝ, f s) ≤ _
  rw [hHalf, hSplit]
  calc
    _ ≤ 2 * (K * r + 2 * H * r ^ (-(1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hNear hFar) (by norm_num)
    _ = 2 * (K * r) + 2 * (2 * H * r ^ (-(1 : ℝ) / 2)) := by ring
    _ ≤ _ := by
      rw [hLocalScale, add_mul]
      exact add_le_add le_rfl hTailScale
theorem centered_deficit_quad_of_second_deriv_bound {f : ℝ → ℝ} {y r K : ℝ}
    (_hr : 0 < r) (hK : 0 ≤ K)
    (hf : ∀ t ∈ Icc (y - r) (y + r), DifferentiableAt ℝ f t)
    (hd : ∀ t ∈ Icc (y - r) (y + r), DifferentiableAt ℝ (deriv f) t)
    (hSecond : ∀ t ∈ Icc (y - r) (y + r), ‖deriv (deriv f) t‖ ≤ K)
    {s : ℝ} (hs : |s| ≤ r) :
    |2 * f y - f (y + s) - f (y - s)| ≤ 2 * K * s ^ 2 := by
  let δ := fun t : ℝ => 2 * f y - f (y + t) - f (y - t)
  let T := Icc (-|s|) |s|
  let Y := Icc (y - r) (y + r)
  have hpm (t : ℝ) (ht : t ∈ T) : y + t ∈ Y ∧ y - t ∈ Y := by
    obtain ⟨ha, hb⟩ := abs_le.mp ((abs_le.mpr ht).trans hs)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hδ (t : ℝ) (ht : t ∈ T) :
      HasDerivAt δ (deriv f (y - t) - deriv f (y + t)) t := by
    have hp := (hf _ (hpm t ht).1).hasDerivAt.comp t ((hasDerivAt_id' t).const_add y)
    have hm := (hf _ (hpm t ht).2).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub y)
    have h := ((hasDerivAt_const t (2 * f y)).fun_sub hp).fun_sub hm
    exact h.congr_deriv (by ring)
  have hδBound (t : ℝ) (ht : t ∈ T) : ‖deriv δ t‖ ≤ 2 * K * |s| := by
    rw [(hδ t ht).deriv]
    have he := Convex.norm_image_sub_le_of_norm_deriv_le hd hSecond (convex_Icc (y-r) (y+r))
      (hpm t ht).1 (hpm t ht).2
    rw [show (y - t) - (y + t) = -2 * t by ring, norm_mul,
      Real.norm_eq_abs (-2 : ℝ), abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), neg_neg,
      Real.norm_eq_abs t] at he
    calc
      _ ≤ K * (2 * |t|) := he
      _ = (2 * K) * |t| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (mul_nonneg (by norm_num) hK)
  have hz : 0 ∈ T := ⟨neg_nonpos.mpr (abs_nonneg s), abs_nonneg s⟩
  have hsT : s ∈ T := abs_le.mp le_rfl
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hδ t ht).differentiableAt) hδBound (convex_Icc (-|s|) |s|) hz hsT
  have hδ0 : δ 0 = 0 := by simp only [δ, add_zero, sub_zero]; ring
  rw [hδ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc,
    ← pow_two, sq_abs] at h
  exact h
theorem endpoint_trace_integral_bound {f : ℝ → ℝ} {y d B H M : ℝ}
    (hm : Measurable f) (hd : 0 < d) (hB : 0 ≤ B) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hbound : ∀ t, |f t| ≤ M)
    (hHolder : ∀ t u, |f t - f u| ≤ H * Real.sqrt |t - u|)
    (hf : ∀ t ∈ Icc (y - d/2) (y + d/2), DifferentiableAt ℝ f t)
    (hf' : ∀ t ∈ Icc (y - d/2) (y + d/2), DifferentiableAt ℝ (deriv f) t)
    (hSecond : ∀ t ∈ Icc (y - d/2) (y + d/2),
      ‖deriv (deriv f) t‖ ≤ B * d ^ (-(3 : ℝ) / 2)) :
    let delta := fun s : ℝ => 2 * f y - f (y + s) - f (y - s)
    Integrable (fun s : ℝ => |delta s| / s ^ 2) ∧
      (∫ s : ℝ, |delta s| / s ^ 2) ≤ (2 * B + 16 * H) * d ^ (-(1 : ℝ) / 2) := by
  dsimp only
  let delta := fun s : ℝ => 2 * f y - f (y + s) - f (y - s)
  have hdelta : Measurable delta :=
    (measurable_const.sub (hm.comp (measurable_const.add measurable_id))).sub
      (hm.comp (measurable_const.sub measurable_id))
  have heven (s : ℝ) : delta (-s) = delta s := by
    simp only [delta, sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  have hLocal (s : ℝ) (hs : |s| ≤ d / 2) :
      |delta s| ≤ (2 * B) * d ^ (-(3 : ℝ) / 2) * s ^ 2 := by
    have he := centered_deficit_quad_of_second_deriv_bound (half_pos hd)
      (mul_nonneg hB (Real.rpow_nonneg hd.le _)) hf hf' hSecond hs
    simpa only [delta, mul_assoc] using he
  have hOuter (s : ℝ) : |delta s| ≤ (2 * H) * Real.sqrt |s| := by
    have h₁ := hHolder y (y + s)
    have h₂ := hHolder y (y - s)
    rw [show y - (y + s) = -s by ring, abs_neg] at h₁
    rw [show y - (y - s) = s by ring] at h₂
    rw [show delta s = (f y - f (y+s)) + (f y - f (y-s)) by unfold delta; ring]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have abs_sub_bound (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  have hGlobal (s : ℝ) : |delta s| ≤ 4 * M := by
    unfold delta
    calc
      _ ≤ |2 * f y - f (y+s)| + |f (y-s)| := abs_sub_bound _ _
      _ ≤ |2 * f y| + |f (y+s)| + |f (y-s)| := add_le_add (abs_sub_bound _ _) le_rfl
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        linarith only [hbound y, hbound (y+s), hbound (y-s)]
  have h := endpoint_deficit_integral_bound hdelta heven hd (by positivity : 0 ≤ 2 * B)
    (by positivity : 0 ≤ 2 * H) (by positivity : 0 ≤ 4 * M) hLocal hOuter hGlobal
  simpa only [show 8 * (2 * H) = 16 * H by ring] using h
end Krzyz.BoundaryCapMap
end Replay_BoundaryEndpointDomination
noncomputable section Replay_WeldedKernelPairing
namespace Krzyz.Proofs.WeldedKernelPairing
open Filter Set MeasureTheory BoundaryCapMap
theorem integrable_prod_of_dominated_inner_norm {μ ν : Measure ℝ} [SFinite ν]
    {F : ℝ × ℝ → ℝ} (hF : AEStronglyMeasurable F (μ.prod ν))
    (hSlices : ∀ᵐ y ∂μ, Integrable (fun s => F (y,s)) ν)
    {d : ℝ → ℝ} (hd : Integrable d μ)
    (hBound : ∀ᵐ y ∂μ, (∫ s, ‖F (y,s)‖ ∂ν) ≤ d y) :
    Integrable F (μ.prod ν) := by
  apply (integrable_prod_iff hF).mpr
  refine ⟨hSlices, hd.mono' hF.norm.integral_prod_right' ?_⟩
  filter_upwards [hBound] with y hy
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hy
theorem integral_mul_symmetricDeficit {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : Integrable u μ) (hv : Measurable v) {M : ℝ} (hM : ∀ y, ‖v y‖ ≤ M) (s : ℝ) :
    (∫ y, u y * symmetricDeficit v y s ∂μ) =
      2 * (∫ y, u y * v y ∂μ) - (∫ y, u y * v (y+s) ∂μ) - (∫ y, u y * v (y-s) ∂μ) := by
  have h₀ : Integrable (fun y => u y * v y) μ :=
    hu.mul_bdd hv.aestronglyMeasurable (Eventually.of_forall hM)
  have hPlus : Integrable (fun y => u y * v (y+s)) μ :=
    hu.mul_bdd (hv.comp (measurable_id.add measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun y => hM (y+s))
  have hMinus : Integrable (fun y => u y * v (y-s)) μ :=
    hu.mul_bdd (hv.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun y => hM (y-s))
  have he : (fun y => u y * symmetricDeficit v y s) =
      fun y => (2 * (u y * v y) - u y * v (y+s)) - u y * v (y-s) := by
    funext y
    unfold symmetricDeficit
    ring
  have hTwice : Integrable (fun y => 2 * (u y * v y)) μ := h₀.const_mul 2
  have hFirst : Integrable (fun y => 2 * (u y * v y) - u y * v (y+s)) μ := hTwice.sub hPlus
  rw [he, integral_sub hFirst hMinus, integral_sub hTwice hPlus, integral_const_mul]
theorem fubini_weighted_symmetricDeficit {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    (u v K : ℝ → ℝ)
    (hI : Integrable (fun p : ℝ × ℝ => u p.1 * (K p.2 * symmetricDeficit v p.1 p.2)) (μ.prod ν)) :
    (∫ y, u y * (∫ s, K s * symmetricDeficit v y s ∂ν) ∂μ) =
      ∫ s, K s * (∫ y, u y * symmetricDeficit v y s ∂μ) ∂ν := by
  calc
    _ = ∫ y, ∫ s, u y * (K s * symmetricDeficit v y s) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      exact (integral_const_mul _ _).symm
    _ = ∫ s, ∫ y, u y * (K s * symmetricDeficit v y s) ∂μ ∂ν := integral_integral_swap hI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with s
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      ring
theorem integral_mul_integral_symmetricDeficit_comm {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {u v K : ℝ → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (hUm : Measurable u) (hVm : Measurable v) {M N : ℝ}
    (hU : ∀ y, ‖u y‖ ≤ M) (hV : ∀ y, ‖v y‖ ≤ N)
    (hShift : ∀ s : ℝ, (∫ y, u y * v (y+s) ∂μ) = ∫ y, v y * u (y-s) ∂μ)
    (hUV : Integrable (fun p : ℝ × ℝ => u p.1 * (K p.2 * symmetricDeficit v p.1 p.2)) (μ.prod ν))
    (hVU : Integrable (fun p : ℝ × ℝ => v p.1 * (K p.2 * symmetricDeficit u p.1 p.2)) (μ.prod ν)) :
    (∫ y, u y * (∫ s, K s * symmetricDeficit v y s ∂ν) ∂μ) =
      ∫ y, v y * (∫ s, K s * symmetricDeficit u y s ∂ν) ∂μ := by
  rw [fubini_weighted_symmetricDeficit u v K hUV, fubini_weighted_symmetricDeficit v u K hVU]
  apply integral_congr_ae
  filter_upwards with s
  have hReverse : (∫ y, u y * v (y-s) ∂μ) = ∫ y, v y * u (y+s) ∂μ := by
    simpa only [sub_eq_add_neg, neg_neg] using hShift (-s)
  have hProduct : (∫ y, u y * v y ∂μ) = ∫ y, v y * u y ∂μ := by
    apply integral_congr_ae
    filter_upwards with y
    exact mul_comm _ _
  rw [integral_mul_symmetricDeficit hu hVm hV s, integral_mul_symmetricDeficit hv hUm hU s,
    hShift s, hReverse, hProduct]
  ring
theorem integral_mul_lineKernel_comm {u v K : ℝ → ℝ} {ν : Measure ℝ} [SFinite ν]
    (hu : Integrable u) (hv : Integrable v) (hUm : Measurable u) (hVm : Measurable v)
    {M N : ℝ} (hU : ∀ y, ‖u y‖ ≤ M) (hV : ∀ y, ‖v y‖ ≤ N)
    (hUV : Integrable (fun p : ℝ × ℝ => u p.1 * (K p.2 * symmetricDeficit v p.1 p.2)) (volume.prod ν))
    (hVU : Integrable (fun p : ℝ × ℝ => v p.1 * (K p.2 * symmetricDeficit u p.1 p.2)) (volume.prod ν)) :
    (∫ y, u y * (∫ s, K s * symmetricDeficit v y s ∂ν)) =
      ∫ y, v y * (∫ s, K s * symmetricDeficit u y s ∂ν) := by
  refine integral_mul_integral_symmetricDeficit_comm hu hv hUm hVm hU hV ?_ hUV hVU
  intro s
  let f := fun t => v t * u (t-s)
  calc
    _ = ∫ y : ℝ, f (y+s) := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [f, add_sub_cancel_right]
      exact mul_comm _ _
    _ = ∫ y : ℝ, f y := integral_add_right_eq_self f s
theorem periodic_setIntegral_shift {T a : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hF : Function.Periodic f T) (s : ℝ) :
    (∫ y in Ioc a (a+T), f (y+s)) = ∫ y in Ioc a (a+T), f y := by
  have hle : a ≤ a+T := le_add_of_nonneg_right hT.le
  rw [← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_add_right]
  rw [show a+T+s = a+s+T by ring]
  exact hF.intervalIntegral_add_eq (a+s) a
theorem integral_mul_periodicKernel_comm {u v K : ℝ → ℝ} {ν : Measure ℝ} [SFinite ν]
    {T : ℝ} (hT : 0 < T) (a : ℝ) (hUp : Function.Periodic u T) (hVp : Function.Periodic v T)
    (hUm : Measurable u) (hVm : Measurable v) {M N : ℝ}
    (hU : ∀ y, ‖u y‖ ≤ M) (hV : ∀ y, ‖v y‖ ≤ N)
    (hUV : Integrable (fun p : ℝ × ℝ => u p.1 * (K p.2 * symmetricDeficit v p.1 p.2))
      ((volume.restrict (Ioc a (a+T))).prod ν))
    (hVU : Integrable (fun p : ℝ × ℝ => v p.1 * (K p.2 * symmetricDeficit u p.1 p.2))
      ((volume.restrict (Ioc a (a+T))).prod ν)) :
    (∫ y in Ioc a (a+T), u y * (∫ s, K s * symmetricDeficit v y s ∂ν)) =
      ∫ y in Ioc a (a+T), v y * (∫ s, K s * symmetricDeficit u y s ∂ν) := by
  have hVol : (volume : Measure ℝ) (Ioc a (a+T)) < ⊤ := measure_Ioc_lt_top
  have hu : IntegrableOn u (Ioc a (a+T)) :=
    IntegrableOn.of_bound hVol hUm.aestronglyMeasurable M (Eventually.of_forall hU)
  have hv : IntegrableOn v (Ioc a (a+T)) :=
    IntegrableOn.of_bound hVol hVm.aestronglyMeasurable N (Eventually.of_forall hV)
  refine integral_mul_integral_symmetricDeficit_comm hu hv hUm hVm hU hV ?_ hUV hVU
  intro s
  let f := fun t => v t * u (t-s)
  have hPeriod : Function.Periodic f T := by
    intro t
    dsimp only [f]
    rw [hVp t, show t+T-s = (t-s)+T by ring, hUp (t-s)]
  calc
    _ = ∫ y in Ioc a (a+T), f (y+s) := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [f, add_sub_cancel_right]
      exact mul_comm _ _
    _ = ∫ y in Ioc a (a+T), f y := periodic_setIntegral_shift hT hPeriod s
end Krzyz.Proofs.WeldedKernelPairing
end Replay_WeldedKernelPairing
noncomputable section Replay_BoundaryEndpointPairing
namespace Krzyz.BoundaryCapMap
open Filter MeasureTheory Set
open scoped Topology
theorem hasDerivAt_deriv_sqrtProfile {g : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hg : ∀ᶠ t in 𝓝 (Real.sqrt x), DifferentiableAt ℝ g t)
    (hg' : DifferentiableAt ℝ (deriv g) (Real.sqrt x)) :
    HasDerivAt (deriv (fun y : ℝ => g (Real.sqrt y)))
      (deriv (deriv g) (Real.sqrt x) / (4*x) -
        deriv g (Real.sqrt x) / (4*x*Real.sqrt x)) x := by
  have hs := Real.hasDerivAt_sqrt hx.ne'
  have hspos := Real.sqrt_pos.2 hx
  have hcomp := hg'.hasDerivAt.comp x hs
  have hden := hs.const_mul (2 : ℝ)
  have hprod := hcomp.div hden (mul_ne_zero two_ne_zero hspos.ne')
  have hform : deriv (fun y : ℝ => g (Real.sqrt y)) =ᶠ[𝓝 x]
      fun y => deriv g (Real.sqrt y) / (2 * Real.sqrt y) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx, hs.continuousAt.tendsto hg] with y hy hgy
    have hy' : 0 < y := hy
    have h := (hgy.hasDerivAt.comp y (Real.hasDerivAt_sqrt hy'.ne')).deriv
    change deriv (fun t : ℝ => g (Real.sqrt t)) y =
      deriv g (Real.sqrt y) * (1 / (2 * Real.sqrt y)) at h
    rw [h]
    ring
  refine (hprod.congr_of_eventuallyEq hform).congr_deriv ?_
  let q := Real.sqrt x
  have hq : q ≠ 0 := hspos.ne'
  have hsSq : q ^ 2 = x := Real.sq_sqrt hx.le
  change
    ((deriv (deriv g) q * (1 / (2*q))) * (2*q) -
        deriv g q * (2 * (1 / (2*q)))) / (2*q)^2 =
      deriv (deriv g) q / (4*x) - deriv g q / (4*x*q)
  rw [← hsSq]
  field_simp [hq]
  all_goals ring
theorem integrable_prod_lineDeficit_of_endpoint_bound
    {μ : Measure ℝ} {u v m : ℝ → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hm : Integrable m μ)
    (h : ∀ᵐ y ∂μ,
      Integrable (fun s : ℝ => |2*v y-v (y+s)-v (y-s)| / s^2) ∧
      |u y| * (∫ s : ℝ, |2*v y-v (y+s)-v (y-s)| / s^2) ≤ m y) :
    Integrable (fun p : ℝ × ℝ =>
      u p.1 * ((p.2^2)⁻¹ * symmetricDeficit v p.1 p.2)) (μ.prod volume) := by
  have hdelta : Measurable (fun p : ℝ × ℝ => symmetricDeficit v p.1 p.2) :=
    ((measurable_const.mul (hv.comp measurable_fst)).sub
      (hv.comp (measurable_fst.add measurable_snd))).sub
      (hv.comp (measurable_fst.sub measurable_snd))
  have hF := (hu.comp measurable_fst).mul ((measurable_snd.pow_const 2).inv.mul hdelta)
  let F (p : ℝ × ℝ) := u p.1 * ((p.2^2)⁻¹ * symmetricDeficit v p.1 p.2)
  have hF' : Measurable F := hF
  have he (y s : ℝ) : ‖F (y,s)‖ =
      |u y| * (|2*v y-v (y+s)-v (y-s)| / s^2) := by
    change ‖u y * ((s^2)⁻¹ * symmetricDeficit v y s)‖ = _
    rw [norm_mul, norm_mul, norm_inv]
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s), symmetricDeficit]
    ring
  refine Krzyz.Proofs.WeldedKernelPairing.integrable_prod_of_dominated_inner_norm
    hF'.aestronglyMeasurable ?_ hm ?_
  · filter_upwards [h] with y hy
    apply (integrable_norm_iff (hF'.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mp
    change Integrable (fun s : ℝ => ‖F (y,s)‖)
    simpa only [he] using hy.1.const_mul |u y|
  · filter_upwards [h] with y hy
    change (∫ s : ℝ, ‖F (y,s)‖) ≤ m y
    simp_rw [he,integral_const_mul]
    exact hy.2
end Krzyz.BoundaryCapMap
end Replay_BoundaryEndpointPairing
noncomputable section Replay_BoundaryInwardPuiseux
namespace Krzyz.BoundaryCapMap
open Complex Filter Set BoundaryClosed BoundaryTrace Krzyz.AtomMotion
open scoped Topology
theorem tendsto_right_horizontal_at_axis {z : ℂ} (hz : z.re = 0) :
    Tendsto (fun x : ℝ => z + (x : ℂ)) (𝓝[Ioi (0 : ℝ)] 0) (𝓝[rightHalfPlane] z) := by
  have hc : ContinuousAt (fun x : ℝ => z + (x : ℂ)) 0 :=
    continuousAt_const.add Complex.continuous_ofReal.continuousAt
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [ofReal_zero, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with x hx
    change 0 < (z + (x : ℂ)).re
    change 0 < x at hx
    simpa only [add_re, hz, ofReal_re, zero_add] using hx
theorem right_axis_value_of_eventuallyEq {A G : ℂ → ℂ} {z w : ℂ}
    (hz : z.re = 0) (hA : ContinuousAt A z)
    (hG : Tendsto G (𝓝[rightHalfPlane] z) (𝓝 w))
    (he : A =ᶠ[𝓝[rightHalfPlane] z] G) :
    A z = w := by
  have hpath := tendsto_right_horizontal_at_axis hz
  have hAt := hA.tendsto.comp (hpath.mono_right nhdsWithin_le_nhds)
  exact tendsto_nhds_unique hAt ((hG.comp hpath).congr'
    ((hpath.eventually he).mono fun _ h => h.symm))
theorem actual_inward_axis_branch {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    {a b θ : ℝ} (hwidth : b-a < 2*Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t) (hθ : θ ∈ Ioo a b)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hregular : ContourAtomMotion.phaseDeriv n p (boundaryPoint (n : ℝ) p θ) ≠ 0)
    {A : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hEq : EqOn A (rightCapInverse n p (rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij))
      (O ∩ rightHalfPlane))
    (hz : (((n : ℝ) * boundaryAngle (n : ℝ) p θ : ℝ) : ℂ) * I ∈ O)
    (hA : ContinuousAt A ((((n : ℝ) * boundaryAngle (n : ℝ) p θ : ℝ) : ℂ) * I)) :
    A ((((n : ℝ) * boundaryAngle (n : ℝ) p θ : ℝ) : ℂ) * I) =
      closedInverse (Nat.cast_pos.mpr hn) p hp
        (site (((n : ℝ) * boundaryAngle (n : ℝ) p θ) / (n : ℝ))) := by
  let y := (n : ℝ) * boundaryAngle (n : ℝ) p θ
  let z := (y : ℂ) * I
  let w := boundaryPoint (n : ℝ) p θ
  let G := rightCapInverse n p (rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij)
  have hzi : coordinate ((a+b)/2) n p w = z :=
    coordinate_inner_arc_eq_imaginary n hn p hp hwidth ⟨hθ.1.le, hθ.2.le⟩
  have hShared :=
    exists_shared_local_inverse_at_inner_arc n hn p hp hwidth hpos hθ hcrit hbij hregular
  dsimp only at hShared
  rw [show coordinate ((a+b)/2) n p (boundaryPoint (n : ℝ) p θ) = z from hzi] at hShared
  obtain ⟨W, hW, hWz, _, _, _, hWR⟩ := hShared
  have hG : Tendsto G (𝓝[rightHalfPlane] z) (𝓝 w) := by
    change W z = w at hWz
    rw [← hWz]
    exact (hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hWR
  have he : A =ᶠ[𝓝[rightHalfPlane] z] G := by
    have hnO : ∀ᶠ v in 𝓝[rightHalfPlane] z, v ∈ O :=
      nhdsWithin_le_nhds (hO.mem_nhds hz)
    filter_upwards [hnO, self_mem_nhdsWithin] with v hvO hvR
    exact hEq ⟨hvO, hvR⟩
  rw [right_axis_value_of_eventuallyEq (by simp) hA hG he]
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne'
  rw [show ((n : ℝ) * boundaryAngle (n : ℝ) p θ) / (n : ℝ) =
      boundaryAngle (n : ℝ) p θ by field_simp [hn0], closedInverse_on_boundary]
theorem endpointRoot_axis_ray {y x : ℝ} (hx : 0 < x) {e : ℝ} (he : e ≠ 0) :
    endpointRoot ((y : ℂ) * I) (((y+e*x : ℝ) : ℂ) * I) =
      (Real.sqrt x : ℂ) * endpointRoot 0 ((e : ℂ) * I) := by
  have hK : 2 * ((e : ℂ) * I) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr he) I_ne_zero)
  unfold endpointRoot
  rw [show 2 * ((((y+e*x : ℝ) : ℂ) * I) - (y : ℂ) * I) =
      (x : ℂ) * (2 * ((e : ℂ) * I)) by push_cast; ring,
    Complex.log_ofReal_mul hx hK, show (e : ℂ) * I - 0 = (e : ℂ) * I by simp,
    add_div, Complex.exp_add]
  congr 1
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div,
    ← Complex.ofReal_exp, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos hx, div_eq_mul_inv]
  simp only [one_div]
theorem contDiffAt_radial_root_profile (c : ℝ) (n : ℕ)
    {U : ℂ → ℂ} (hU : AnalyticAt ℂ U 0) (hsector : U 0 ∈ sector c) (k : ℂ) :
    ContDiffAt ℝ 2
      (fun q : ℝ => (-(n : ℂ) * rotatedLog c (U ((q : ℂ)*k))).re) 0 := by
  let A : ℂ → ℂ := fun z => -(n : ℂ) * rotatedLog c (U (z*k))
  have hlin : AnalyticAt ℂ (fun z : ℂ => z*k) 0 := analyticAt_id.mul analyticAt_const
  have hU' : AnalyticAt ℂ (fun z : ℂ => U (z*k)) 0 := by
    exact AnalyticAt.comp (f := fun z : ℂ => z*k) (g := U)
      (show AnalyticAt ℂ U ((0 : ℂ)*k) by simpa using hU) hlin
  have hS : U ((0 : ℂ)*k) ∈ sector c := by simpa using hsector
  have hA : AnalyticAt ℂ A 0 :=
    analyticAt_const.mul (AnalyticAt.comp (f := fun z : ℂ => U (z*k))
      (g := rotatedLog c) (analyticOnNhd_rotatedLog c _ hS) hU')
  have hA' : ContDiffAt ℝ 2 A 0 :=
    (hA.contDiffAt : ContDiffAt ℂ 2 A 0).restrict_scalars ℝ
  have hCast : ContDiffAt ℝ 2 (fun q : ℝ => (q : ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt
  exact Complex.reCLM.contDiff.contDiffAt.comp 0
    ((show ContDiffAt ℝ 2 A (Complex.ofReal (0 : ℝ)) by simpa using hA').comp 0 hCast)
theorem norm_second_deriv_sqrtProfile_le {g : ℝ → ℝ} {x M : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hM : 0 ≤ M)
    (hg : ∀ᶠ t in 𝓝 (Real.sqrt x), DifferentiableAt ℝ g t)
    (hg' : DifferentiableAt ℝ (deriv g) (Real.sqrt x))
    (hfirst : ‖deriv g (Real.sqrt x)‖ ≤ M)
    (hsecond : ‖deriv (deriv g) (Real.sqrt x)‖ ≤ M) :
    ‖deriv (deriv (fun y : ℝ => g (Real.sqrt y))) x‖ ≤
      (M/2) * x ^ (-(3 : ℝ)/2) := by
  let q := Real.sqrt x
  have hq : 0 < q := Real.sqrt_pos.2 hx
  have hq1 : q ≤ 1 := by simpa [q] using Real.sqrt_le_sqrt hx1
  have hDen : 0 < 4*x*q := by positivity
  have hPow : x ^ (-(3 : ℝ)/2) = (x*q)⁻¹ := by
    rw [show -(3 : ℝ)/2 = -(1 + 1/2) by norm_num, Real.rpow_neg hx.le,
      Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [(hasDerivAt_deriv_sqrtProfile hx hg hg').deriv, hPow]
  change ‖deriv (deriv g) q / (4*x) - deriv g q / (4*x*q)‖ ≤ _
  apply (norm_sub_le _ _).trans
  rw [norm_div, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 4*x),
    Real.norm_of_nonneg hDen.le]
  have hden : 0 < 4*x := by positivity
  have hdenle : 4*x*q ≤ 4*x := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hq1 hden.le
  calc
    _ ≤ M / (4*x) + M / (4*x*q) := add_le_add
      (div_le_div_of_nonneg_right hsecond hden.le)
      (div_le_div_of_nonneg_right hfirst hDen.le)
    _ ≤ M / (4*x*q) + M / (4*x*q) := add_le_add
      (div_le_div_of_nonneg_left hM hDen hdenle) le_rfl
    _ = _ := by field_simp [hx.ne', hq.ne']; ring
theorem actual_closedInverse_inward_root {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    {a b : ℝ} (hwidth : b-a < 2*Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    {y e : ℝ} (he : e ≠ 0) {U : ℂ → ℂ} (hU : AnalyticAt ℂ U 0)
    {sgn : ℂ}
    (hbranch : ∀ᶠ z in 𝓝[rightHalfPlane] ((y : ℂ)*I),
      U (sgn * endpointRoot ((y : ℂ)*I) z) =
        rightCapInverse n p (rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij) z)
    (hinner : ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0, ∃ θ ∈ Ioo a b,
      (n : ℝ) * boundaryAngle (n : ℝ) p θ = y+e*x ∧
        ContourAtomMotion.phaseDeriv n p (boundaryPoint (n : ℝ) p θ) ≠ 0) :
    ∃ k : ℂ, ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0,
      closedInverse (Nat.cast_pos.mpr hn) p hp (site ((y+e*x)/(n : ℝ))) =
        U ((Real.sqrt x : ℂ)*k) := by
  let z : ℂ := (y : ℂ)*I
  let axis : ℝ → ℂ := fun x => (((y+e*x : ℝ) : ℂ)*I)
  let A : ℂ → ℂ := fun v => U (sgn * endpointRoot z v)
  let k : ℂ := sgn * endpointRoot 0 ((e : ℂ)*I)
  refine ⟨k,?_⟩
  obtain ⟨O, hO, hOopen, hzO⟩ := eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hbranch)
  have ht : Tendsto axis (𝓝[Ioi (0 : ℝ)] 0) (𝓝 z) := by
    have hc : ContinuousAt axis 0 := by unfold axis; fun_prop
    simpa [axis, z] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hq : Tendsto Real.sqrt (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (0 : ℝ)) := by
    simpa using Real.continuous_sqrt.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  have hk : ContinuousAt (fun q : ℝ => (q : ℂ)*k) 0 := by fun_prop
  have hqk : Tendsto (fun x => (Real.sqrt x : ℂ)*k) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa only [Function.comp_def,ofReal_zero,zero_mul] using hk.tendsto.comp hq
  filter_upwards [ht.eventually (hOopen.mem_nhds hzO), hinner,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0),
    hqk.eventually hU.eventually_analyticAt] with x hxO hxIn hx hxU
  obtain ⟨θ, hθ, hθEq, hθReg⟩ := hxIn
  have hxpos : 0 < x := hx
  have hRoot : sgn * endpointRoot z (axis x) = (Real.sqrt x : ℂ)*k := by
    rw [endpointRoot_axis_ray hxpos he]
    unfold k
    ring
  have hslit : 2 * (axis x-z) ∈ slitPlane := by
    right
    have hIm : (2 * (axis x-z)).im = 2*(e*x) := by
      simp [axis, z, Complex.mul_im, Complex.sub_im]
    rw [hIm]
    exact mul_ne_zero two_ne_zero (mul_ne_zero he hxpos.ne')
  have hArg : ContinuousAt (fun v : ℂ => 2*(v-z)) (axis x) := by fun_prop
  have hLogC : ContinuousAt (fun v : ℂ => Complex.log (2*(v-z))) (axis x) :=
    ContinuousAt.comp_of_eq (f := fun v : ℂ => 2*(v-z)) (g := Complex.log)
      (Complex.differentiableAt_log hslit).continuousAt hArg rfl
  have hRootC : ContinuousAt (endpointRoot z) (axis x) :=
    ContinuousAt.comp_of_eq (f := fun v : ℂ => Complex.log (2*(v-z))/2)
      (g := Complex.exp) Complex.continuous_exp.continuousAt (hLogC.div_const 2) rfl
  have hAC : ContinuousAt A (axis x) := by
    have hAt : ContinuousAt U (sgn * endpointRoot z (axis x)) := by
      rw [hRoot]
      exact hxU.continuousAt
    exact ContinuousAt.comp_of_eq (f := fun v : ℂ => sgn*endpointRoot z v) (g := U)
      hAt (hRootC.const_mul sgn) rfl
  have hAxis : (((n : ℝ) * boundaryAngle (n : ℝ) p θ : ℝ) : ℂ) * I = axis x := by
    simp only [axis, hθEq]
  have hMatch := actual_inward_axis_branch n hn p hp hwidth hpos hθ hcrit hbij hθReg
    hOopen (A := A) (fun _ hv => hO _ hv.1 hv.2) (hAxis.symm ▸ hxO) (hAxis.symm ▸ hAC)
  rw [hAxis, hθEq] at hMatch
  rw [← hMatch]
  exact congrArg U hRoot
theorem actual_scaledTrace_inward_root_profile {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    {a b : ℝ} (hwidth : b-a < 2*Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    {y e : ℝ} (he : e ≠ 0) {U : ℂ → ℂ} (hU : AnalyticAt ℂ U 0)
    (hsector : U 0 ∈ sector ((a+b)/2)) {sgn : ℂ}
    (hbranch : ∀ᶠ z in 𝓝[rightHalfPlane] ((y : ℂ)*I),
      U (sgn * endpointRoot ((y : ℂ)*I) z) =
        rightCapInverse n p (rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij) z)
    (hinner : ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0, ∃ θ ∈ Ioo a b,
      (n : ℝ) * boundaryAngle (n : ℝ) p θ = y+e*x ∧
        ContourAtomMotion.phaseDeriv n p (boundaryPoint (n : ℝ) p θ) ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ 2 g 0 ∧
      ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0,
        scaledTrace (Nat.cast_pos.mpr hn) p hp (y+e*x) = g (Real.sqrt x) := by
  obtain ⟨k,hAxis⟩ := actual_closedInverse_inward_root n hn p hp hwidth hpos hcrit hbij
    he hU hbranch hinner
  let c := (a+b)/2
  let g : ℝ → ℝ := fun q => (-(n : ℂ) * rotatedLog c (U ((q : ℂ)*k))).re
  refine ⟨g,contDiffAt_radial_root_profile c n hU hsector k,?_⟩
  have hs : Tendsto Real.sqrt (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (0 : ℝ)) := by
    simpa using Real.continuous_sqrt.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  have hk : ContinuousAt (fun q : ℝ => (q : ℂ)*k) 0 := by fun_prop
  have hqk : Tendsto (fun x => (Real.sqrt x : ℂ)*k) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa only [Function.comp_def,ofReal_zero,zero_mul] using hk.tendsto.comp hs
  have husector : ∀ᶠ v in 𝓝 (0 : ℂ), U v ∈ sector c :=
    hU.continuousAt.tendsto.eventually ((isOpen_sector c).mem_nhds hsector)
  filter_upwards [hAxis,hqk.eventually husector] with x hx hsect
  rw [scaledTrace,logTrace_eq_radial_log,hx]
  simp only [g, neg_mul, neg_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero,
    rotatedLog_re_eq_log_norm hsect]
theorem contDiffAt_deriv_real {g : ℝ → ℝ} {x : ℝ} {m n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n g x) (hmn : m+1 ≤ n) :
    ContDiffAt ℝ m (deriv g) x := by
  simpa only [fderiv_apply_one_eq_deriv] using
    (hg.fderiv_right hmn).clm_apply (contDiffAt_const (c := (1 : ℝ)))
theorem eventually_second_deriv_le_of_root_profile {f g : ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g 0)
    (heq : ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0, f x = g (Real.sqrt x)) :
    ∃ C ≥ 0, ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0,
      ‖deriv (deriv f) x‖ ≤ C * x ^ (-(3 : ℝ)/2) := by
  obtain ⟨O,hO,hOopen,h0O⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp heq)
  obtain ⟨S,hS,hgS⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp hS
  have hgNear : ∀ᶠ q in 𝓝 (0 : ℝ), q ∈ Metric.ball (0 : ℝ) r ∧ ContDiffAt ℝ 2 g q := by
    filter_upwards [Metric.ball_mem_nhds _ hr] with q hq
    exact ⟨hq,(hgS.mono hrS).contDiffAt (Metric.isOpen_ball.mem_nhds hq)⟩
  have hg1 : ContDiffAt ℝ 1 (deriv g) 0 := contDiffAt_deriv_real hg (by norm_num)
  have hg2 : ContDiffAt ℝ 0 (deriv (deriv g)) 0 := contDiffAt_deriv_real hg1 (by norm_num)
  let M := ‖deriv g 0‖ + ‖deriv (deriv g) 0‖ + 1
  have hM : 0 ≤ M := by unfold M; positivity
  have hBounds : ∀ᶠ q in 𝓝 (0 : ℝ), ‖deriv g q‖ ≤ M ∧ ‖deriv (deriv g) q‖ ≤ M := by
    have h1 : ‖deriv g 0‖ < M := by unfold M; linarith [norm_nonneg (deriv (deriv g) 0)]
    have h2 : ‖deriv (deriv g) 0‖ < M := by unfold M; linarith [norm_nonneg (deriv g 0)]
    filter_upwards [hg1.continuousAt.norm.tendsto.eventually (Iio_mem_nhds h1),
      hg2.continuousAt.norm.tendsto.eventually (Iio_mem_nhds h2)] with q hq1 hq2
    exact ⟨le_of_lt hq1,le_of_lt hq2⟩
  have hroot : Tendsto Real.sqrt (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (0 : ℝ)) := by
    simpa using Real.continuous_sqrt.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  refine ⟨M/2,by positivity,?_⟩
  filter_upwards [hroot.eventually hgNear,hroot.eventually hBounds,
    nhdsWithin_le_nhds (hOopen.mem_nhds h0O),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with x hxSmooth hxB hxO hx1 hx0
  have hx : 0 < x := hx0
  have hDiff : ∀ᶠ t in 𝓝 (Real.sqrt x), DifferentiableAt ℝ g t := by
    have hmem : ∀ᶠ t in 𝓝 (Real.sqrt x), t ∈ Metric.ball (0 : ℝ) r :=
      Metric.isOpen_ball.mem_nhds hxSmooth.1
    exact hmem.mono fun t ht => ((hgS.mono hrS).contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt
      (by norm_num)
  have hDiff' : DifferentiableAt ℝ (deriv g) (Real.sqrt x) :=
    (contDiffAt_deriv_real hxSmooth.2 (m := 1) (by norm_num)).differentiableAt_one
  have hLoc : f =ᶠ[𝓝 x] fun t => g (Real.sqrt t) := by
    filter_upwards [hOopen.mem_nhds hxO,isOpen_Ioi.mem_nhds hx] with t ht ht0
    exact hO t ht ht0
  rw [hLoc.deriv.deriv_eq]
  exact norm_second_deriv_sqrtProfile_le hx (le_of_lt hx1) hM hDiff hDiff' hxB.1 hxB.2
end Krzyz.BoundaryCapMap
end Replay_BoundaryInwardPuiseux
noncomputable section Replay_ActualRadialInwardProfile
namespace Krzyz.Proofs.ActualSourceCapChart
open Complex Filter Set AtomMotion ContourAtomMotion BoundaryCapMap BoundaryClosed BoundaryTrace
open scoped Topology
theorem Signs.actual_closedInverse_inward_root {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {p : Shape ι} {i : ι} {L R c : ℝ} (H : Signs n p i L R c)
    (hn : 0 < n) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun j => site (p.1 j))
    {r e : ℝ} (hr : (r = L ∧ e = 1) ∨ (r = R ∧ e = -1)) :
    let y := (n : ℝ)*boundaryAngle (n : ℝ) p r
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U 0 ∧ U 0 = site r ∧ ∃ k : ℂ,
      ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0,
        closedInverse (Nat.cast_pos.mpr hn) p hp (site ((y+e*x)/(n : ℝ))) =
          U ((Real.sqrt x : ℂ)*k) := by
  dsimp only
  let q := (n : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr hn
  let A := fun t => q*boundaryAngle q p t
  let y := A r
  let z := (y : ℂ)*I
  let s := site r
  obtain ⟨hpos,hL,hR⟩ := H.radii hn.ne' hp
  obtain ⟨hcrit,hregular⟩ := phase_nonzero_in_cap hn.ne' p hMax hp hSite hpos
  have hbij := H.bijective hn hMax hp hSite
  let G := rightCapInverse n p (rightCapHomeomorph n hn p hp H.width hpos hcrit hbij)
  have horder : L < R := H.left_lt.trans H.right_lt
  have hA : A L < A R := mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp horder) hq
  have hr' : r = L ∨ r = R := hr.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left)
  have he : e ≠ 0 := by rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  have hrMem : r ∈ Icc L R := by rcases hr' with rfl | rfl <;> exact ⟨by linarith,by linarith⟩
  have hrZero : zeroRadius q p r = 0 := by
    rcases hr' with rfl | rfl
    · exact hL
    · exact hR
  have hwall : boundaryPoint q p r = s := by
    simp [s,boundaryPoint,BoundaryRadial.point,hrZero]
  have hsz : coordinate ((L+R)/2) n p s = z := by
    rw [← hwall]
    exact coordinate_inner_arc_eq_imaginary n hn p hp H.width hrMem
  have hsSec : s ∈ sector ((L+R)/2) := by
    simpa only [s, site, ofReal_zero, zero_add] using
      (sector_and_rotatedLog_of_angle (x := 0) H.width hrMem.1 hrMem.2).1
  have hsFree : ∀ j, site (p.1 j) ≠ s := by
    rcases hr' with h | h
    · simpa only [s,h] using H.left_free L ⟨le_rfl,H.left_lt⟩
    · simpa only [s,h] using H.right_free R ⟨H.right_lt,le_rfl⟩
  have hsZero : phaseDeriv n p s = 0 := by
    rcases hr' with rfl | rfl
    · exact H.left_zero
    · exact H.right_zero
  have hsSimple : deriv (phaseDeriv n p) s ≠ 0 := by
    obtain ⟨hsl,hsr⟩ := H.simple_endpoints hn.ne' hMax hp hSite
    rcases hr' with rfl | rfl
    · exact hsl
    · exact hsr
  have hsole (t : ℝ) (ht : t ∈ Icc L R) (j : ι) (hj : j ≠ i) :
      site t ≠ site (p.1 j) := by
    rcases lt_trichotomy t c with h | rfl | h
    · exact (H.left_free t ⟨ht.1,h⟩ j).symm
    · rw [H.center]
      exact fun eq => hj (hSite eq.symm)
    · exact (H.right_free t ⟨h,ht.2⟩ j).symm
  have hlim : Tendsto G (𝓝[rightHalfPlane] coordinate ((L+R)/2) n p s) (𝓝 s) :=
    tendsto_rightCapInverse_at_crossing_of_signChart n hn p hp i H.width hpos hL hR
      ⟨H.left_lt,H.right_lt⟩ H.center hsole H.left_neg H.right_neg hr' hcrit hbij
  have hcoord : ∀ᶠ v in 𝓝[rightHalfPlane] coordinate ((L+R)/2) n p s,
      coordinate ((L+R)/2) n p (G v) = v := (show ∀ᶠ v in 𝓝[rightHalfPlane] coordinate ((L+R)/2) n p s, v ∈ rightHalfPlane from self_mem_nhdsWithin).mono
    (fun _ hv => coordinate_rightCapInverse_apply n hn p hp H.width hpos hcrit hbij hv)
  have hGc : ContinuousOn G rightHalfPlane :=
    (differentiableOn_rightCapInverse n hn p hp H.width hpos hcrit hbij).continuousOn
  obtain ⟨U,hU,hU0,sgn,_,hbranch⟩ := eventual_inverse_fixed_squareRoot_branch
    n hn p hsSec hsFree hsZero hsSimple (by rw [hsz]; simp [z]) hlim hcoord hGc
  rw [hsz] at hbranch
  have hinner : ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0, ∃ θ ∈ Ioo L R,
      A θ = y+e*x ∧ phaseDeriv n p (boundaryPoint q p θ) ≠ 0 := by
    have hSmall : ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0, x ∈ Iio (A R-A L) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hA))
    filter_upwards [hSmall,self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with x hx hx0
    have htarget : y+e*x ∈ Ioo (A L) (A R) := by
      change x < A R-A L at hx
      change 0 < x at hx0
      rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> dsimp [y] <;>
        constructor <;> linarith
    rw [← image_scaledBoundaryAngle_Ioo hq p hp L R] at htarget
    obtain ⟨θ,hθ,heq⟩ := htarget
    exact ⟨θ,hθ,heq,hregular θ hθ⟩
  refine ⟨U,hU,hU0,?_⟩
  exact BoundaryCapMap.actual_closedInverse_inward_root n hn p hp H.width hpos hcrit hbij
    he hU (by simpa only using hbranch.mono fun _ h => h.symm) hinner
theorem Signs.actual_scaledTrace_inward_root_profile {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {p : Shape ι} {i : ι} {L R c : ℝ} (H : Signs n p i L R c)
    (hn : 0 < n) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun j => site (p.1 j))
    {r e : ℝ} (hr : (r = L ∧ e = 1) ∨ (r = R ∧ e = -1)) :
    let y := (n : ℝ)*boundaryAngle (n : ℝ) p r
    ∃ g : ℝ → ℝ, ContDiffAt ℝ 2 g 0 ∧
      ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0,
        scaledTrace (Nat.cast_pos.mpr hn) p hp (y+e*x) = g (Real.sqrt x) := by
  dsimp only
  obtain ⟨U,hU,hU0,k,hAxis⟩ := H.actual_closedInverse_inward_root hn hMax hp hSite hr
  let c₀ := (L+R)/2
  have hrMem : r ∈ Icc L R := by
    rcases hr with ⟨h,_⟩ | ⟨h,_⟩
    · rw [h]
      exact ⟨le_rfl,(H.left_lt.trans H.right_lt).le⟩
    · rw [h]
      exact ⟨(H.left_lt.trans H.right_lt).le,le_rfl⟩
  have hsector : U 0 ∈ sector c₀ := by
    rw [hU0]
    simpa only [site,ofReal_zero,zero_add] using
      (sector_and_rotatedLog_of_angle (x := 0) H.width hrMem.1 hrMem.2).1
  let g : ℝ → ℝ := fun q => (-(n:ℂ)*rotatedLog c₀ (U ((q:ℂ)*k))).re
  refine ⟨g,contDiffAt_radial_root_profile c₀ n hU hsector k,?_⟩
  have hsqrt : Tendsto Real.sqrt (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (0 : ℝ)) := by
    simpa using Real.continuous_sqrt.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  have hk : ContinuousAt (fun q : ℝ => (q:ℂ)*k) 0 := by fun_prop
  have hqk : Tendsto (fun x => (Real.sqrt x:ℂ)*k) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa only [Function.comp_def,ofReal_zero,zero_mul] using hk.tendsto.comp hsqrt
  have hNear := hU.continuousAt.tendsto.eventually ((isOpen_sector c₀).mem_nhds hsector)
  filter_upwards [hAxis,hqk.eventually hNear] with x hx hsect
  rw [scaledTrace,logTrace_eq_radial_log,hx]
  simp only [g,neg_mul,neg_re,mul_re,natCast_re,natCast_im,zero_mul,sub_zero,
    rotatedLog_re_eq_log_norm hsect]
theorem Signs.actual_scaledTrace_inward_second_deriv_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {p : Shape ι} {i : ι} {L R c : ℝ} (H : Signs n p i L R c)
    (hn : 0 < n) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun j => site (p.1 j))
    {r e : ℝ} (hr : (r = L ∧ e = 1) ∨ (r = R ∧ e = -1)) :
    let y := (n : ℝ)*boundaryAngle (n : ℝ) p r
    let f := fun x => scaledTrace (Nat.cast_pos.mpr hn) p hp (y+e*x)
    ∃ C ≥ 0, ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0,
      ‖deriv (deriv f) x‖ ≤ C * x ^ (-(3 : ℝ)/2) := by
  obtain ⟨g,hg,heq⟩ := H.actual_scaledTrace_inward_root_profile hn hMax hp hSite hr
  exact eventually_second_deriv_le_of_root_profile hg heq
end Krzyz.Proofs.ActualSourceCapChart
end Replay_ActualRadialInwardProfile
noncomputable section Replay_BoundaryUniformInterval
namespace Krzyz.BoundaryCapMap
open Filter Set
open scoped Topology
theorem actualInterval_contDiffAt_deriv {f : ℝ → ℝ} {x : ℝ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f x) (hmn : m+1 ≤ n) :
    ContDiffAt ℝ m (deriv f) x := by
  simpa only [fderiv_apply_one_eq_deriv] using
    (hf.fderiv_right hmn).clm_apply (contDiffAt_const (c := (1 : ℝ)))
theorem uniform_interval_second_deriv_of_inward_bounds {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hInterior : ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 f t)
    (hLeft : ∃ C ≥ 0, ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0,
      ‖deriv (deriv (fun x => f (a+x))) x‖ ≤ C*x ^ (-(3 : ℝ)/2))
    (hRight : ∃ C ≥ 0, ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0,
      ‖deriv (deriv (fun x => f (b-x))) x‖ ≤ C*x ^ (-(3 : ℝ)/2)) :
    ∃ C ≥ 0, ∀ t ∈ Ioo a b,
      ‖deriv (deriv f) t‖ ≤ C*(min 1 (min (t-a) (b-t))) ^ (-(3 : ℝ)/2) := by
  obtain ⟨CL,hCL,hL⟩ := hLeft
  obtain ⟨CR,hCR,hR⟩ := hRight
  obtain ⟨l,hl,hlB⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hL)
  obtain ⟨r,hr,hrB⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hR)
  let d := min (l/2) (min (r/2) ((b-a)/3))
  have hd : 0 < d := lt_min (half_pos hl) (lt_min (half_pos hr) (by linarith))
  have hdl : d < l := (min_le_left _ _).trans_lt (half_lt_self hl)
  have hdr : d < r := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  have hC : ContinuousOn (deriv (deriv f)) (Icc (a+d) (b-d)) := by
    intro t ht
    have h := hInterior t ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have h₁ := actualInterval_contDiffAt_deriv h (m := 1) (by norm_num)
    exact (actualInterval_contDiffAt_deriv h₁ (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨CM,hCM⟩ := (isCompact_Icc.image_of_continuousOn hC).isBounded.exists_norm_le
  let C := CL+CR+max 0 CM
  have hC0 : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC0,?_⟩
  intro t ht
  let d₀ := min 1 (min (t-a) (b-t))
  have hd₀ : 0 < d₀ := lt_min zero_lt_one (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
  have hd₁ : d₀ ≤ 1 := min_le_left _ _
  have hda : d₀ ≤ t-a := (min_le_right _ _).trans (min_le_left _ _)
  have hdb : d₀ ≤ b-t := (min_le_right _ _).trans (min_le_right _ _)
  have hscale {x : ℝ} (hx : d₀ ≤ x) : x ^ (-(3 : ℝ)/2) ≤ d₀ ^ (-(3 : ℝ)/2) :=
    Real.rpow_le_rpow_of_nonpos hd₀ hx (by norm_num)
  have hweight := Real.rpow_nonneg hd₀.le (-(3 : ℝ)/2)
  by_cases hlt : t < a+d
  · let x := t-a
    have hx : 0 < x := sub_pos.mpr ht.1
    have hxBall : x ∈ Metric.ball (0 : ℝ) l := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx]
      exact (show x < d by dsimp [x]; linarith).trans hdl
    have hbound := hlB x hxBall hx
    have he : deriv (fun z : ℝ => f (a+z)) = fun z => deriv f (a+z) := by
      funext z
      exact deriv_comp_const_add f a z
    rw [he,deriv_comp_const_add] at hbound
    rw [show a+x = t by unfold x; ring] at hbound
    exact hbound.trans ((mul_le_mul_of_nonneg_left (hscale hda) hCL).trans
      (mul_le_mul_of_nonneg_right (by unfold C; linarith [le_max_left 0 CM]) hweight))
  by_cases hrt : b-d < t
  · let x := b-t
    have hx : 0 < x := sub_pos.mpr ht.2
    have hxBall : x ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx]
      exact (show x < d by dsimp [x]; linarith).trans hdr
    have hbound := hrB x hxBall hx
    have he : deriv (fun z : ℝ => f (b-z)) = -(fun z => deriv f (b-z)) := by
      funext z
      exact deriv_comp_const_sub f b z
    rw [he,deriv.neg,deriv_comp_const_sub,neg_neg] at hbound
    rw [show b-x = t by unfold x; ring] at hbound
    exact hbound.trans ((mul_le_mul_of_nonneg_left (hscale hdb) hCR).trans
      (mul_le_mul_of_nonneg_right (by unfold C; linarith [le_max_left 0 CM]) hweight))
  have htMid : t ∈ Icc (a+d) (b-d) := ⟨le_of_not_gt hlt,le_of_not_gt hrt⟩
  have htM := hCM _ (mem_image_of_mem (deriv (deriv f)) htMid)
  have hOne : 1 ≤ d₀ ^ (-(3 : ℝ)/2) := by simpa using hscale hd₁
  exact htM.trans ((show CM ≤ C by unfold C; linarith [le_max_right 0 CM]).trans
    (by simpa using mul_le_mul_of_nonneg_left hOne hC0))
theorem actual_scaledTrace_uniform_interval_second_deriv
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {p : AtomMotion.Shape ι} {i : ι} {L R c : ℝ}
    (H : Krzyz.Proofs.ActualSourceCapChart.Signs n p i L R c)
    (hn : 0 < n) (hMax : NormalizedGlobalMaximizer n (AtomMotion.diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun j => AtomMotion.site (p.1 j)) :
    let A := fun t => (n : ℝ)*BoundaryClosed.boundaryAngle (n : ℝ) p t
    let f := BoundaryTrace.scaledTrace (Nat.cast_pos.mpr hn) p hp
    ∃ C ≥ 0, ∀ t ∈ Ioo (A L) (A R),
      ‖deriv (deriv f) t‖ ≤ C*(min 1 (min (t-A L) (A R-t))) ^ (-(3 : ℝ)/2) := by
  dsimp only
  let q := (n : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr hn
  let A := fun t => q*BoundaryClosed.boundaryAngle q p t
  let f := BoundaryTrace.scaledTrace hq p hp
  have hab : A L < A R := mul_lt_mul_of_pos_left
    (BoundaryClosed.strictMono_boundaryAngle hq p hp (H.left_lt.trans H.right_lt)) hq
  have hleft := H.actual_scaledTrace_inward_second_deriv_le hn hMax hp hSite
    (r := L) (e := 1) (Or.inl ⟨rfl,rfl⟩)
  have hright := H.actual_scaledTrace_inward_second_deriv_le hn hMax hp hSite
    (r := R) (e := -1) (Or.inr ⟨rfl,rfl⟩)
  apply uniform_interval_second_deriv_of_inward_bounds (f := f) hab
  · intro t ht
    rw [← BoundaryTrace.image_scaledBoundaryAngle_Ioo hq p hp L R] at ht
    obtain ⟨θ,hθ,rfl⟩ := ht
    obtain ⟨hpos,_,_⟩ := H.radii hn.ne' hp
    obtain ⟨hcrit,hreg⟩ := Krzyz.Proofs.ActualSourceCapChart.phase_nonzero_in_cap
      hn.ne' p hMax hp hSite hpos
    exact contDiffAt_scaledTrace_open_seam n hn p hp H.width hpos hθ hcrit
      (H.bijective hn hMax hp hSite) (hreg θ hθ)
  · simpa only [one_mul] using hleft
  · simpa only [neg_one_mul, ← sub_eq_add_neg] using hright
end Krzyz.BoundaryCapMap
end Replay_BoundaryUniformInterval
noncomputable section Replay_CanonicalAdjointInwardProfile
namespace Krzyz.Proofs.ActualSourceCapChart
open Complex Filter Set AtomMotion BoundaryClosed BoundaryCapMap BoundaryVariation
open scoped Topology
theorem Signs.actual_variationTrace_inward_root_profile {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {p : Shape ι} {i : ι} {L R c : ℝ} (H : Signs n p i L R c)
    (hn : 0 < n) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun j => site (p.1 j))
    {r e : ℝ} (hr : (r = L ∧ e = 1) ∨ (r = R ∧ e = -1)) :
    let y := (n : ℝ)*boundaryAngle (n : ℝ) p r
    ∃ g : ℝ → ℝ, ContDiffAt ℝ 2 g 0 ∧
      ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0, variationTrace n hn p hp (y+e*x) = g (Real.sqrt x) := by
  dsimp only
  obtain ⟨U,hU,hU0,k,hAxis⟩ := H.actual_closedInverse_inward_root hn hMax hp hSite hr
  let S := sourcePotential n (diskFunction p)
  let A : ℂ → ℂ := fun z => S (U (z*k))
  have hlin : AnalyticAt ℂ (fun z : ℂ => z*k) 0 := analyticAt_id.mul analyticAt_const
  have hU' : AnalyticAt ℂ (fun z : ℂ => U (z*k)) 0 :=
    AnalyticAt.comp (f := fun z : ℂ => z*k) (g := U)
      (show AnalyticAt ℂ U ((0 : ℂ)*k) by simpa using hU) hlin
  have hS : AnalyticAt ℂ S (U ((0 : ℂ)*k)) := by
    rw [zero_mul,hU0]
    exact analyticAt_sourcePotential n (diskFunction p) (Complex.exp_ne_zero _)
  have hA : AnalyticAt ℂ A 0 :=
    AnalyticAt.comp (f := fun z : ℂ => U (z*k)) (g := S) hS hU'
  have hA' : ContDiffAt ℝ 2 A 0 :=
    (hA.contDiffAt : ContDiffAt ℂ 2 A 0).restrict_scalars ℝ
  let g : ℝ → ℝ := fun q => (A (q : ℂ)).re
  have hCast : ContDiffAt ℝ 2 (fun q : ℝ => (q : ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt
  have hg : ContDiffAt ℝ 2 g 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp 0
      ((show ContDiffAt ℝ 2 A (Complex.ofReal (0 : ℝ)) by simpa using hA').comp 0 hCast)
  refine ⟨g,hg,?_⟩
  filter_upwards [hAxis] with x hx
  simp only [variationTrace,hx,g,A,S]
end Krzyz.Proofs.ActualSourceCapChart
namespace Krzyz.Proofs.ReferenceCapTraces
open Filter Set AtomMotion BoundaryVariation BoundaryCapMap BoundaryCoefficient
open scoped Topology Real
def canonicalAdjoint : ℝ → ℝ :=
  variationTrace 1 Nat.one_pos oneRootGrid (fun _ => zero_lt_one)
theorem canonicalAdjoint_inward_root_profile {y e : ℝ}
    (hy : (y = π/2-1 ∧ e = 1) ∨ (y = 3*π/2+1 ∧ e = -1)) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ 2 g 0 ∧
      ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0, canonicalAdjoint (y+e*x) = g (Real.sqrt x) := by
  have hp : ∀ i : Fin 1, 0 < oneRootGrid.2 i := fun _ => zero_lt_one
  have hs : Function.Injective (fun i : Fin 1 => site (oneRootGrid.1 i)) :=
    fun _ _ _ => Subsingleton.elim _ _
  rcases hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h := oneRootGrid_signs.actual_variationTrace_inward_root_profile Nat.one_pos
      oneRootGrid_normalizedGlobalMaximizer hp hs
      (r := π/2) (e := 1) (Or.inl ⟨rfl,rfl⟩)
    simpa only [Nat.cast_one,one_mul,oneRootGrid_physical_endpoints.1,canonicalAdjoint] using h
  · have h := oneRootGrid_signs.actual_variationTrace_inward_root_profile Nat.one_pos
      oneRootGrid_normalizedGlobalMaximizer hp hs
      (r := 3*π/2) (e := -1) (Or.inr ⟨rfl,rfl⟩)
    simpa only [Nat.cast_one,one_mul,oneRootGrid_physical_endpoints.2,canonicalAdjoint] using h
theorem canonicalAdjoint_inward_second_deriv_le {y e : ℝ}
    (hy : (y = π/2-1 ∧ e = 1) ∨ (y = 3*π/2+1 ∧ e = -1)) :
    ∃ C ≥ 0, ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0,
      ‖deriv (deriv (fun x => canonicalAdjoint (y+e*x))) x‖ ≤ C * x ^ (-(3 : ℝ)/2) := by
  obtain ⟨g,hg,h⟩ := canonicalAdjoint_inward_root_profile hy
  exact eventually_second_deriv_le_of_root_profile hg h
theorem canonicalAdjoint_contDiffAt_open_cap {t : ℝ}
    (ht : t ∈ Ioo (π/2-1) (3*π/2+1)) : ContDiffAt ℝ 2 canonicalAdjoint t := by
  have hp : ∀ i : Fin 1, 0 < oneRootGrid.2 i := fun _ => zero_lt_one
  have hs : Function.Injective (fun i : Fin 1 => site (oneRootGrid.1 i)) :=
    fun _ _ _ => Subsingleton.elim _ _
  have ht' : t ∈ Ioo ((1 : ℝ)*BoundaryClosed.boundaryAngle 1 oneRootGrid (π/2))
      ((1 : ℝ)*BoundaryClosed.boundaryAngle 1 oneRootGrid (3*π/2)) := by
    simpa only [one_mul,oneRootGrid_physical_endpoints.1,oneRootGrid_physical_endpoints.2]
      using ht
  rw [← BoundaryTrace.image_scaledBoundaryAngle_Ioo zero_lt_one oneRootGrid hp] at ht'
  obtain ⟨θ,hθ,rfl⟩ := ht'
  obtain ⟨hpos,_,_⟩ := oneRootGrid_signs.radii Nat.one_ne_zero hp
  obtain ⟨hcrit,hreg⟩ := ActualSourceCapChart.phase_nonzero_in_cap Nat.one_ne_zero
    oneRootGrid oneRootGrid_normalizedGlobalMaximizer hp hs hpos
  have h := contDiffAt_variationTrace_open_seam 1 Nat.one_pos oneRootGrid hp
    oneRootGrid_signs.width hpos hθ hcrit
    (oneRootGrid_signs.bijective Nat.one_pos oneRootGrid_normalizedGlobalMaximizer hp hs)
    (hreg θ hθ)
  simpa only [Nat.cast_one,canonicalAdjoint] using h
theorem canonicalAdjoint_uniform_interval_second_deriv :
    ∃ C ≥ 0, ∀ t ∈ Ioo (π/2-1) (3*π/2+1),
      ‖deriv (deriv canonicalAdjoint) t‖ ≤
        C*(min 1 (min (t-(π/2-1)) ((3*π/2+1)-t))) ^ (-(3 : ℝ)/2) := by
  apply uniform_interval_second_deriv_of_inward_bounds (by linarith [Real.pi_pos])
  · intro t ht
    exact canonicalAdjoint_contDiffAt_open_cap ht
  · simpa only [one_mul] using canonicalAdjoint_inward_second_deriv_le (y := π/2-1) (e := 1) (Or.inl ⟨rfl,rfl⟩)
  · simpa only [neg_one_mul, ← sub_eq_add_neg] using
      canonicalAdjoint_inward_second_deriv_le (y := 3*π/2+1) (e := -1) (Or.inr ⟨rfl,rfl⟩)
end Krzyz.Proofs.ReferenceCapTraces
end Replay_CanonicalAdjointInwardProfile
noncomputable section Replay_BoundaryEndpointHolder
namespace Krzyz.BoundaryCapMap
open Filter Set MeasureTheory
open scoped Topology
theorem measurable_abs_inverse_sqrt (c : ℝ) :
    Measurable (fun y : ℝ => |y-c| ^ (-(1 : ℝ)/2)) := by
  have he (y : ℝ) : |y-c| ^ (-(1 : ℝ)/2) = (Real.sqrt |y-c|)⁻¹ := by
    rw [show -(1 : ℝ)/2 = -(1/2) by ring,Real.rpow_neg (abs_nonneg _),← Real.sqrt_eq_rpow]
  simp_rw [he]
  exact (Real.continuous_sqrt.measurable.comp
    (continuous_abs.measurable.comp (measurable_id.sub measurable_const))).inv
theorem intervalIntegrable_abs_inverse_sqrt (l r : ℝ) :
    IntervalIntegrable (fun y : ℝ => |y| ^ (-(1 : ℝ)/2)) volume l r := by
  let R := max |l| |r| + 1
  have hR : 0 < R := by
    unfold R
    linarith [abs_nonneg l, le_max_left |l| |r|]
  have hp : IntervalIntegrable (fun y : ℝ => y ^ (-(1 : ℝ)/2)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hm : Measurable (fun y : ℝ => |y| ^ (-(1 : ℝ)/2)) := by
    simpa only [sub_zero] using measurable_abs_inverse_sqrt 0
  have hp' : IntervalIntegrable (fun y : ℝ => |y| ^ (-(1 : ℝ)/2)) volume 0 R := by
    apply hp.mono_fun hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have ht0 : 0 ≤ t := by
      rw [uIoc_of_le hR.le] at ht
      exact ht.1.le
    rw [abs_of_nonneg ht0]
  have hn : IntervalIntegrable (fun y : ℝ => |y| ^ (-(1 : ℝ)/2)) volume (-R) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg
      (f := fun y : ℝ => |y| ^ (-(1 : ℝ)/2)) (a := 0) (b := R) (by finiteness)).mp hp'
    simpa only [abs_neg,neg_zero] using h.symm
  apply (hn.trans hp').mono_set'
  intro t ht
  change min l r < t ∧ t ≤ max l r at ht
  change min (-R) R < t ∧ t ≤ max (-R) R
  have hRR : -R ≤ R := by linarith
  rw [min_eq_left hRR,max_eq_right hRR]
  have hl : -R < l := by
    unfold R
    linarith [neg_abs_le l,le_max_left |l| |r|]
  have hr : -R < r := by
    unfold R
    linarith [neg_abs_le r,le_max_right |l| |r|]
  have hl' : l ≤ R := by unfold R; linarith [le_abs_self l,le_max_left |l| |r|]
  have hr' : r ≤ R := by unfold R; linarith [le_abs_self r,le_max_right |l| |r|]
  exact ⟨(lt_min hl hr).trans ht.1,ht.2.trans (max_le hl' hr')⟩
theorem integrableOn_endpoint_distance_weight {l r : ℝ} (hlr : l ≤ r) (a b : ℝ) :
    IntegrableOn (fun y : ℝ => (min 1 (min |y-a| |y-b|)) ^ (-(1 : ℝ)/2)) (Icc l r) := by
  let w (c y : ℝ) := |y-c| ^ (-(1 : ℝ)/2)
  have hw (c : ℝ) : IntegrableOn (w c) (Icc l r) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mp
    simpa [w] using (intervalIntegrable_abs_inverse_sqrt (l-c) (r-c)).comp_sub_right c
  have hsum : IntegrableOn (fun y => 1+w a y+w b y) (Icc l r) :=
    ((integrableOn_const (μ := volume) (s := Icc l r) (C := (1 : ℝ))
      (by simp)).add (hw a)).add (hw b)
  have hmeas : Measurable (fun y : ℝ => (min 1 (min |y-a| |y-b|)) ^ (-(1 : ℝ)/2)) := by
    have h (y : ℝ) : 0 ≤ min 1 (min |y-a| |y-b|) := by positivity
    simp_rw [show -(1 : ℝ)/2 = -(1/2) by ring,Real.rpow_neg (h _),← Real.sqrt_eq_rpow]
    exact (Real.continuous_sqrt.measurable.comp (measurable_const.min
      ((continuous_abs.measurable.comp (measurable_id.sub measurable_const)).min
        (continuous_abs.measurable.comp (measurable_id.sub measurable_const))))).inv
  apply hsum.mono' hmeas.aestronglyMeasurable
  filter_upwards with y
  have hwa : 0 ≤ w a y := Real.rpow_nonneg (abs_nonneg _) _
  have hwb : 0 ≤ w b y := Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  by_cases h : (1 : ℝ) ≤ min |y-a| |y-b|
  · rw [min_eq_left h,Real.one_rpow]
    linarith
  rw [min_eq_right (le_of_not_ge h)]
  rcases le_total |y-a| |y-b| with hab|hba
  · rw [min_eq_left hab]
    change w a y ≤ _
    linarith
  · rw [min_eq_right hba]
    change w b y ≤ _
    linarith
theorem abs_root_profile_sub_le {g : ℝ → ℝ} {x w M : ℝ}
    (hx : 0 ≤ x) (hw : 0 ≤ w) (hM : 0 ≤ M)
    (hg : |g (Real.sqrt x)-g (Real.sqrt w)| ≤ M*|Real.sqrt x-Real.sqrt w|) :
    |g (Real.sqrt x)-g (Real.sqrt w)| ≤ M*Real.sqrt |x-w| := by
  apply hg.trans
  apply mul_le_mul_of_nonneg_left _ hM
  have hsq (a b : ℝ) (ha : 0 ≤ b) (hab : b ≤ a) :
      |Real.sqrt a-Real.sqrt b| ≤ Real.sqrt (a-b) := by
    have hba := Real.sqrt_le_sqrt hab
    rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    have hprod := mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr hba)
    nlinarith [Real.sq_sqrt (ha.trans hab),Real.sq_sqrt ha,
      Real.sq_sqrt (sub_nonneg.mpr hab),Real.sqrt_nonneg (a-b)]
  rcases le_total w x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hsq x w hw h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, abs_sub_comm]
    exact hsq w x hx h
theorem halfHolder_Icc_of_inward_root_profile {f g : ℝ → ℝ}
    (hf : ContinuousAt f 0) (hg : ContDiffAt ℝ 2 g 0)
    (he : ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0, f x = g (Real.sqrt x)) :
    ∃ ρ > 0, ∃ H ≥ 0, ∀ x ∈ Icc (0 : ℝ) ρ, ∀ y ∈ Icc (0 : ℝ) ρ,
      |f x-f y| ≤ H*Real.sqrt |x-y| := by
  let hSqrt : Tendsto Real.sqrt (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (0 : ℝ)) := by
    simpa using Real.continuous_sqrt.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  have hf0 : f 0 = g 0 := tendsto_nhds_unique
    (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.continuousAt.tendsto.comp hSqrt).congr' (he.mono fun _ h => h.symm))
  obtain ⟨r,hr,hrEq⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp he)
  have hg1 : ContDiffAt ℝ 1 (deriv g) 0 := by
    simpa only [fderiv_apply_one_eq_deriv] using
      (hg.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  let H := ‖deriv g 0‖+1
  have hH : 0 ≤ H := by unfold H; positivity
  have hB : ∀ᶠ z in 𝓝 (0 : ℝ), ‖deriv g z‖ < H := by
    exact hg1.continuousAt.norm.tendsto.eventually (Iio_mem_nhds (by unfold H; linarith))
  obtain ⟨S,hS,hgS⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨R,hR,hRS⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨T,hT,hTB⟩ := Metric.eventually_nhds_iff_ball.mp hB
  let Q := min R T / 2
  have hQ : 0 < Q := half_pos (lt_min hR hT)
  have hQR : Q < R := (half_lt_self (lt_min hR hT)).trans_le (min_le_left _ _)
  have hQT : Q < T := (half_lt_self (lt_min hR hT)).trans_le (min_le_right _ _)
  let ρ := min (r/2) (Q^2)
  have hρ : 0 < ρ := lt_min (half_pos hr) (sq_pos_of_pos hQ)
  have hp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) ρ) :
      f x = g (Real.sqrt x) ∧ Real.sqrt x ∈ Icc (0 : ℝ) Q := by
    refine ⟨?_,Real.sqrt_nonneg _,?_⟩
    · rcases eq_or_lt_of_le hx.1 with h | h
      · simpa [← h] using hf0
      · apply hrEq _ _ h
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos h]
        exact (hx.2.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
    · rw [← Real.sqrt_sq hQ.le]
      exact Real.sqrt_le_sqrt (hx.2.trans (min_le_right _ _))
  refine ⟨ρ,hρ,H,hH,?_⟩
  intro x hx y hy
  rw [(hp x hx).1,(hp y hy).1]
  apply abs_root_profile_sub_le hx.1 hy.1 hH
  have hball {z D : ℝ} (hz : z ∈ Icc (0 : ℝ) Q) (hD : Q < D) :
      z ∈ Metric.ball (0 : ℝ) D := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hz.1]
    exact hz.2.trans_lt hD
  have hdiff (z : ℝ) (hz : z ∈ Icc (0 : ℝ) Q) : DifferentiableAt ℝ g z :=
    ((hgS.mono hRS).contDiffAt (Metric.isOpen_ball.mem_nhds (hball hz hQR))).differentiableAt (by norm_num)
  have hnorm := Convex.norm_image_sub_le_of_norm_deriv_le hdiff
    (fun z hz => (hTB z (hball hz hQT)).le) (convex_Icc 0 Q) (hp y hy).2 (hp x hx).2
  simpa only [Real.norm_eq_abs] using hnorm
theorem halfHolder_adjacent_intervals {f : ℝ → ℝ} {a c b M N : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hleft : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, |f x-f y| ≤ M*Real.sqrt |x-y|)
    (hright : ∀ x ∈ Icc c b, ∀ y ∈ Icc c b, |f x-f y| ≤ N*Real.sqrt |x-y|) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x-f y| ≤ (M+N)*Real.sqrt |x-y| := by
  suffices H : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      |f x-f y| ≤ (M+N)*Real.sqrt |x-y| by
    intro x hx y hy
    rcases le_total x y with h | h
    · exact H x hx y hy h
    · simpa only [abs_sub_comm] using H y hy x hx h
  intro x hx y hy hxy
  rw [abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub]
  by_cases hyc : y ≤ c
  · have h := hleft x ⟨hx.1,hxy.trans hyc⟩ y ⟨hy.1,hyc⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  by_cases hcx : c ≤ x
  · have h := hright x ⟨hcx,hx.2⟩ y ⟨hcx.trans hxy,hy.2⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have hx' : x ≤ c := (lt_of_not_ge hcx).le
  have hy' : c ≤ y := (lt_of_not_ge hyc).le
  have h₁ := hleft x ⟨hx.1,hx'⟩ c ⟨hac,le_rfl⟩
  have h₂ := hright c ⟨le_rfl,hcb⟩ y ⟨hy',hy.2⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hx'),neg_sub] at h₁
  rw [abs_of_nonpos (sub_nonpos.mpr hy'),neg_sub] at h₂
  calc
    _ ≤ |f x-f c|+|f c-f y| := abs_sub_le _ _ _
    _ ≤ M*Real.sqrt (c-x)+N*Real.sqrt (y-c) := add_le_add h₁ h₂
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hM)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hN)
theorem halfHolder_interval_of_inward_profiles {f gL gR : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (ha : ContinuousAt f a) (hb : ContinuousAt f b)
    (hInterior : ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 f t)
    (hgL : ContDiffAt ℝ 2 gL 0) (hgR : ContDiffAt ℝ 2 gR 0)
    (hL : ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0, f (a+x) = gL (Real.sqrt x))
    (hR : ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0, f (b-x) = gR (Real.sqrt x)) :
    ∃ H ≥ 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x-f y| ≤ H*Real.sqrt |x-y| := by
  have hca : ContinuousAt (fun x : ℝ => f (a+x)) 0 := by
    have h : ContinuousAt (fun x : ℝ => a+x) 0 := by fun_prop
    exact (show ContinuousAt f (a+0) by simpa using ha).comp h
  have hcb : ContinuousAt (fun x : ℝ => f (b-x)) 0 := by
    have h : ContinuousAt (fun x : ℝ => b-x) 0 := by fun_prop
    exact (show ContinuousAt f (b-0) by simpa using hb).comp h
  obtain ⟨rL,hrL,HL,hHL,hleft⟩ := halfHolder_Icc_of_inward_root_profile hca hgL hL
  obtain ⟨rR,hrR,HR,hHR,hright⟩ := halfHolder_Icc_of_inward_root_profile hcb hgR hR
  let d := min rL (min rR ((b-a)/3))
  have hd : 0 < d := lt_min hrL (lt_min hrR (by linarith))
  have hdL : d ≤ rL := min_le_left _ _
  have hdR : d ≤ rR := (min_le_right _ _).trans (min_le_left _ _)
  have hdm : d ≤ (b-a)/3 := (min_le_right _ _).trans (min_le_right _ _)
  have hAM : a ≤ a+d := by linarith
  have hMM : a+d ≤ b-d := by linarith
  have hMB : b-d ≤ b := by linarith
  have hleft' : ∀ x ∈ Icc a (a+d), ∀ y ∈ Icc a (a+d),
      |f x-f y| ≤ HL*Real.sqrt |x-y| := by
    intro x hx y hy
    have h := hleft (x-a) ⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩
      (y-a) ⟨sub_nonneg.mpr hy.1,by linarith [hy.2]⟩
    rwa [show a+(x-a)=x by ring,show a+(y-a)=y by ring,
      show (x-a)-(y-a)=x-y by ring] at h
  have hright' : ∀ x ∈ Icc (b-d) b, ∀ y ∈ Icc (b-d) b,
      |f x-f y| ≤ HR*Real.sqrt |x-y| := by
    intro x hx y hy
    have h := hright (b-x) ⟨sub_nonneg.mpr hx.2,by linarith [hx.1]⟩
      (b-y) ⟨sub_nonneg.mpr hy.2,by linarith [hy.1]⟩
    rwa [show b-(b-x)=x by ring,show b-(b-y)=y by ring,
      show (b-x)-(b-y)=-(x-y) by ring,abs_neg] at h
  have hmid (x : ℝ) (hx : x ∈ Icc (a+d) (b-d)) : ContDiffAt ℝ 2 f x :=
    hInterior x ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hD : ContinuousOn (deriv f) (Icc (a+d) (b-d)) := by
    intro x hx
    have h : ContDiffAt ℝ 1 (deriv f) x := by
      simpa only [fderiv_apply_one_eq_deriv] using
        ((hmid x hx).fderiv_right (m := 1) (by norm_num)).clm_apply
          (contDiffAt_const (c := (1 : ℝ)))
    exact h.continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hD).isBounded.exists_norm_le
  let HM := max 0 M*Real.sqrt (b-a)
  have hHM : 0 ≤ HM := by unfold HM; positivity
  have hmid' : ∀ x ∈ Icc (a+d) (b-d), ∀ y ∈ Icc (a+d) (b-d),
      |f x-f y| ≤ HM*Real.sqrt |x-y| := by
    intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hmid t ht).differentiableAt (by norm_num))
      (fun t ht => show ‖deriv f t‖ ≤ max 0 M from
        (hM _ (mem_image_of_mem (deriv f) ht)).trans (le_max_right 0 M))
      (convex_Icc (a+d) (b-d)) hy hx
    have hxy : |x-y| ≤ b-a := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
    calc
      _ ≤ max 0 M*|x-y| := by simpa only [Real.norm_eq_abs] using h
      _ = max 0 M*(Real.sqrt |x-y| *Real.sqrt |x-y|) := by
        rw [Real.mul_self_sqrt (abs_nonneg _)]
      _ ≤ max 0 M*(Real.sqrt (b-a)*Real.sqrt |x-y|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg _))
          (le_max_left _ _)
      _ = _ := by unfold HM; ring
  have hjoin := halfHolder_adjacent_intervals hAM hMM hHL hHM hleft' hmid'
  exact ⟨(HL+HM)+HR,by positivity,
    halfHolder_adjacent_intervals (hAM.trans hMM) hMB (by positivity) hHR hjoin hright'⟩
theorem halfHolder_zeroCut {f : ℝ → ℝ} {a b H : ℝ}
    (hab : a ≤ b) (hH : 0 ≤ H) (ha : f a = 0) (hb : f b = 0)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x-f y| ≤ H*Real.sqrt |x-y|) :
    let w := fun t => if t ∈ Icc a b then f t else 0
    ∀ x y, |w x-w y| ≤ H*Real.sqrt |x-y| := by
  dsimp only
  let w := fun t => if t ∈ Icc a b then f t else 0
  have hcross (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∉ Icc a b) :
      |w x-w y| ≤ H*Real.sqrt |x-y| := by
    simp only [w, if_pos hx, if_neg hy]
    by_cases hyL : y < a
    · have hs := h x hx a ⟨le_rfl,hab⟩
      rw [ha] at hs
      exact hs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1),
          abs_of_nonneg (sub_nonneg.mpr (hyL.le.trans hx.1))]
        linarith)) hH)
    · have hyR : b < y := lt_of_not_ge fun hyR => hy ⟨le_of_not_gt hyL,hyR⟩
      have hs := h x hx b ⟨hab,le_rfl⟩
      rw [hb] at hs
      exact hs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2),
          abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hyR.le))]
        linarith)) hH)
  intro x y
  by_cases hx : x ∈ Icc a b
  · by_cases hy : y ∈ Icc a b
    · simpa only [w,if_pos hx,if_pos hy] using h x hx y hy
    · exact hcross x y hx hy
  by_cases hy : y ∈ Icc a b
  · simpa only [← abs_sub_comm (w x) (w y), ← abs_sub_comm x y]
      using hcross y x hy hx
  · simp only [if_neg hx,if_neg hy,sub_self,abs_zero]
    positivity
theorem zeroCut_regular_off_endpoints {f : ℝ → ℝ} {a b t : ℝ}
    (hf : ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 f x) (ha : t ≠ a) (hb : t ≠ b) :
    ContDiffAt ℝ 2 (fun x => if x ∈ Icc a b then f x else 0) t := by
  by_cases ht : t ∈ Ioo a b
  · apply (hf t ht).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    simp [show x ∈ Icc a b from ⟨hx.1.le,hx.2.le⟩]
  · have ht' : t ∈ (Icc a b)ᶜ := by
      intro hm
      exact ht ⟨lt_of_le_of_ne hm.1 ha.symm,lt_of_le_of_ne hm.2 hb⟩
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht'] with x hx
    simp [show x ∉ Icc a b from hx]
end Krzyz.BoundaryCapMap
end Replay_BoundaryEndpointHolder
noncomputable section Replay_BoundaryClosedCutPairing
namespace Krzyz.BoundaryCapMap
open Filter Set MeasureTheory
open scoped Topology
theorem closedCut_endpoint_inner_bound {w : ℝ → ℝ} {a b C H M : ℝ}
    (hw : Measurable w) (hC : 0 ≤ C) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hBound : ∀ x, |w x| ≤ M)
    (hHolder : ∀ x y, |w x-w y| ≤ H*Real.sqrt |x-y|)
    (hZero : ∀ x ∉ Icc a b, w x = 0)
    (hSmooth : ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 w x)
    (hSecond : ∀ x ∈ Ioo a b,
      ‖deriv (deriv w) x‖ ≤ C * (min 1 (min (x-a) (b-x))) ^ (-(3 : ℝ)/2))
    {y : ℝ} (ha : y ≠ a) (hb : y ≠ b) :
    let d := min 1 (min |y-a| |y-b|)
    Integrable (fun s : ℝ => |symmetricDeficit w y s| / s^2) ∧
      (∫ s : ℝ, |symmetricDeficit w y s| / s^2) ≤
        (8*C+16*H)*d ^ (-(1 : ℝ)/2) := by
  dsimp only
  let d := min 1 (min |y-a| |y-b|)
  have hd : 0 < d := lt_min zero_lt_one (lt_min (abs_pos.mpr (sub_ne_zero.mpr ha))
    (abs_pos.mpr (sub_ne_zero.mpr hb)))
  have hda : d ≤ |y-a| := (min_le_right _ _).trans (min_le_left _ _)
  have hdb : d ≤ |y-b| := (min_le_right _ _).trans (min_le_right _ _)
  have hd1 : d ≤ 1 := min_le_left _ _
  let J := Icc (y-d/2) (y+d/2)
  have hloc (x : ℝ) (hx : x ∈ J) :
      ContDiffAt ℝ 2 w x ∧ ‖deriv (deriv w) x‖ ≤ (4*C)*d ^ (-(3 : ℝ)/2) := by
    by_cases hy : y ∈ Ioo a b
    · have hya : d ≤ y-a := by simpa only [abs_of_pos (sub_pos.mpr hy.1)] using hda
      have hyb : d ≤ b-y := by
        simpa only [abs_of_neg (sub_neg.mpr hy.2),neg_sub] using hdb
      have hx' : x ∈ Ioo a b := ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have hdd : d/2 ≤ min 1 (min (x-a) (b-x)) := le_min
        (by linarith) (le_min (by linarith [hx.1]) (by linarith [hx.2]))
      have hwgt := Real.rpow_le_rpow_of_nonpos (half_pos hd) hdd
        (by norm_num : -(3 : ℝ)/2 ≤ 0)
      have hscale : (d/2) ^ (-(3 : ℝ)/2) ≤ 4*d ^ (-(3 : ℝ)/2) := by
        rw [div_eq_mul_inv,Real.mul_rpow hd.le (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
        have hfour : ((2:ℝ)⁻¹) ^ (-(3 : ℝ)/2) ≤ 4 := by
          calc
            _ ≤ ((2:ℝ)⁻¹) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
            _ = _ := by norm_num [Real.rpow_neg,Real.rpow_two]
        calc
          _ ≤ d ^ (-(3 : ℝ)/2)*4 :=
            mul_le_mul_of_nonneg_left hfour (Real.rpow_nonneg hd.le _)
          _ = _ := by ring
      refine ⟨hSmooth x hx',?_⟩
      calc
        _ ≤ C*(min 1 (min (x-a) (b-x))) ^ (-(3 : ℝ)/2) := hSecond x hx'
        _ ≤ C*(4*d ^ (-(3 : ℝ)/2)) := mul_le_mul_of_nonneg_left (hwgt.trans hscale) hC
        _ = _ := by ring
    · have hOut : x ∈ (Icc a b)ᶜ := by
        by_cases h : y < a
        · have hd' : d ≤ a-y := by simpa only [abs_of_neg (sub_neg.mpr h),neg_sub] using hda
          exact fun hm => by linarith [hx.2,(show x ∈ Icc a b from hm).1]
        · have h' : b < y := by
            by_contra! hh
            exact hy ⟨lt_of_le_of_ne (le_of_not_gt h) ha.symm,lt_of_le_of_ne hh hb⟩
          have hd' : d ≤ y-b := by simpa only [abs_of_pos (sub_pos.mpr h')] using hdb
          exact fun hm => by linarith [hx.1,(show x ∈ Icc a b from hm).2]
      have hEv : w =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hOut] with t ht
        exact hZero t ht
      refine ⟨contDiffAt_const.congr_of_eventuallyEq hEv,?_⟩
      have hDz : deriv (deriv (fun _ : ℝ => (0 : ℝ))) x = 0 := by simp
      rw [hEv.deriv.deriv_eq,hDz,norm_zero]
      positivity
  have hder (x : ℝ) (hx : x ∈ J) : DifferentiableAt ℝ (deriv w) x :=
    ((show ContDiffAt ℝ 1 (deriv w) x by simpa only [fderiv_apply_one_eq_deriv] using ((hloc x hx).1.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ))))).differentiableAt_one
  simpa only [symmetricDeficit, show 2*(4*C) = 8*C by ring] using
    endpoint_trace_integral_bound hw hd (B := 4*C) (by positivity) hH hM hBound hHolder
      (fun x hx => (hloc x hx).1.differentiableAt (by norm_num)) hder (fun x hx => (hloc x hx).2)
theorem integrable_prod_line_closedCut {u w : ℝ → ℝ} {a b l r C H M U : ℝ}
    (hlr : l ≤ r) (hu : Measurable u) (_hU : 0 ≤ U) (huB : ∀ x, |u x| ≤ U)
    (hw : Measurable w) (hC : 0 ≤ C) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hBound : ∀ x, |w x| ≤ M)
    (hHolder : ∀ x y, |w x-w y| ≤ H*Real.sqrt |x-y|)
    (hZero : ∀ x ∉ Icc a b, w x = 0)
    (hSmooth : ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 w x)
    (hSecond : ∀ x ∈ Ioo a b,
      ‖deriv (deriv w) x‖ ≤ C*(min 1 (min (x-a) (b-x))) ^ (-(3 : ℝ)/2)) :
    Integrable (fun p : ℝ × ℝ =>
      u p.1 * ((p.2^2)⁻¹ * symmetricDeficit w p.1 p.2))
      ((volume.restrict (Icc l r)).prod volume) := by
  have hMajor := (integrableOn_endpoint_distance_weight hlr a b).const_mul (U*(8*C+16*H))
  apply integrable_prod_lineDeficit_of_endpoint_bound hu hw hMajor
  have hna : ∀ᵐ y ∂(volume.restrict (Icc l r)), y ≠ a :=
    ae_restrict_of_ae (volume.ae_ne a)
  have hnb : ∀ᵐ y ∂(volume.restrict (Icc l r)), y ≠ b :=
    ae_restrict_of_ae (volume.ae_ne b)
  filter_upwards [hna,hnb] with y ha hb
  obtain ⟨hi,hbnd⟩ := closedCut_endpoint_inner_bound hw hC hH hM
    hBound hHolder hZero hSmooth hSecond ha hb
  refine ⟨hi,?_⟩
  calc
    _ ≤ |u y| *((8*C+16*H)*(min 1 (min |y-a| |y-b|))^(-(1:ℝ)/2)) :=
      mul_le_mul_of_nonneg_left hbnd (abs_nonneg _)
    _ ≤ U*((8*C+16*H)*(min 1 (min |y-a| |y-b|))^(-(1:ℝ)/2)) :=
      mul_le_mul_of_nonneg_right (huB y) (by positivity)
    _ = _ := by ring
theorem integrable_prod_line_zeroCut_of_inward_profiles
    {u f gL gR : ℝ → ℝ} {a b l r C U : ℝ}
    (hab : a < b) (hlr : l ≤ r) (hu : Measurable u) (huB : ∀ x, |u x| ≤ U)
    (hf : Continuous f) (ha : f a = 0) (hb : f b = 0)
    (hSmooth : ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 f x)
    (hC : 0 ≤ C)
    (hSecond : ∀ x ∈ Ioo a b,
      ‖deriv (deriv f) x‖ ≤ C*(min 1 (min (x-a) (b-x))) ^ (-(3 : ℝ)/2))
    (hgL : ContDiffAt ℝ 2 gL 0) (hgR : ContDiffAt ℝ 2 gR 0)
    (hL : ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0, f (a+x) = gL (Real.sqrt x))
    (hR : ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0, f (b-x) = gR (Real.sqrt x)) :
    let w := fun t => if t ∈ Icc a b then f t else 0
    Integrable (fun p : ℝ × ℝ =>
      u p.1 * ((p.2^2)⁻¹ * symmetricDeficit w p.1 p.2))
      ((volume.restrict (Icc l r)).prod volume) := by
  dsimp only
  let w := fun t => if t ∈ Icc a b then f t else 0
  obtain ⟨H,hH,hHolder⟩ := halfHolder_interval_of_inward_profiles hab hf.continuousAt
    hf.continuousAt hSmooth hgL hgR hL hR
  obtain ⟨M,hM⟩ := (isCompact_Icc.image hf).isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM _ (mem_image_of_mem f (show a ∈ Icc a b from ⟨le_rfl,hab.le⟩)))
  have hw : Measurable w := Measurable.ite measurableSet_Icc hf.measurable measurable_const
  have hB (t : ℝ) : |w t| ≤ M := by
    by_cases ht : t ∈ Icc a b
    · simpa only [w,if_pos ht,Real.norm_eq_abs] using hM _ (mem_image_of_mem f ht)
    · simpa only [w,if_neg ht,abs_zero] using hM0
  apply integrable_prod_line_closedCut hlr hu ((abs_nonneg (u 0)).trans (huB 0)) huB
    hw hC hH hM0 hB (halfHolder_zeroCut hab.le hH ha hb hHolder)
    (fun t ht => if_neg ht) _ _
  · intro t ht
    exact zeroCut_regular_off_endpoints hSmooth (ne_of_gt ht.1) ht.2.ne
  · intro t ht
    have he : w =ᶠ[𝓝 t] f := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact if_pos (show x ∈ Icc a b from ⟨hx.1.le,hx.2.le⟩)
    rw [he.deriv.deriv_eq]
    exact hSecond t ht
end Krzyz.BoundaryCapMap
end Replay_BoundaryClosedCutPairing
noncomputable section Replay_ActualClosedCutPairings
namespace Krzyz.Proofs.ReferenceCapTraces
open Filter Set MeasureTheory BoundaryCapMap BoundaryClosed BoundaryVariation AtomMotion BoundaryCoefficient
open scoped Topology Real
theorem integrable_prod_line_canonicalAdjointCut {u : ℝ → ℝ} {l r U : ℝ}
    (hlr : l ≤ r) (hu : Measurable u) (hU : ∀ x, |u x| ≤ U) :
    let v := fun t => if t ∈ Icc (π/2-1) (3*π/2+1) then canonicalAdjoint t else 0
    Integrable (fun p : ℝ × ℝ => u p.1 * ((p.2^2)⁻¹ * symmetricDeficit v p.1 p.2))
      ((volume.restrict (Icc l r)).prod volume) := by
  let a := π/2-1
  let b := 3*π/2+1
  have hp : ∀ i : Fin 1, 0 < oneRootGrid.2 i := fun _ => zero_lt_one
  have hcont : Continuous canonicalAdjoint :=
    continuous_variationTrace 1 Nat.one_pos oneRootGrid hp
  have hSupport := oneRootGrid_trace_support.2.2
  have haWin : a ∈ Ico 0 (2*π) := by
    constructor <;> unfold a <;> linarith [Real.pi_gt_d2]
  have hbWin : b ∈ Ico 0 (2*π) := by
    constructor <;> unfold b <;> linarith [Real.pi_gt_d2]
  have ha : canonicalAdjoint a = 0 :=
    ((hSupport a haWin).2 (fun h => (lt_irrefl a) h.1)).2
  have hb : canonicalAdjoint b = 0 :=
    ((hSupport b hbWin).2 (fun h => (lt_irrefl b) h.2)).2
  obtain ⟨gL,hgL,hL⟩ := canonicalAdjoint_inward_root_profile (y := a) (e := 1)
    (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨gR,hgR,hR⟩ := canonicalAdjoint_inward_root_profile (y := b) (e := -1)
    (Or.inr ⟨rfl,rfl⟩)
  obtain ⟨C,hC,hSecond⟩ := canonicalAdjoint_uniform_interval_second_deriv
  exact integrable_prod_line_zeroCut_of_inward_profiles
    (show a < b by unfold a b; linarith [Real.pi_pos]) hlr hu hU hcont ha hb (fun _ ht => canonicalAdjoint_contDiffAt_open_cap ht)
    hC hSecond hgL hgR (by simpa only [one_mul] using hL)
    (by simpa only [neg_one_mul,← sub_eq_add_neg] using hR)
end Krzyz.Proofs.ReferenceCapTraces
namespace Krzyz.Proofs.ActualSourceCapChart
open Filter Set MeasureTheory AtomMotion BoundaryCapMap BoundaryClosed BoundaryTrace
open scoped Topology
theorem Signs.integrable_prod_line_actualRadialCut
    {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} {p : Shape ι} {i : ι} {L R c : ℝ}
    (S : Signs n p i L R c) (hn : 0 < n)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ j, 0 < p.2 j) (hs : Function.Injective fun j => site (p.1 j))
    {u : ℝ → ℝ} {l r U : ℝ} (hlr : l ≤ r) (hu : Measurable u) (hU : ∀ x, |u x| ≤ U) :
    let A := fun t => (n:ℝ)*boundaryAngle (n:ℝ) p t
    let f := scaledTrace (Nat.cast_pos.mpr hn) p hp
    let w := fun t => if t ∈ Icc (A L) (A R) then f t else 0
    Integrable (fun p : ℝ × ℝ => u p.1 * ((p.2^2)⁻¹ * symmetricDeficit w p.1 p.2))
      ((volume.restrict (Icc l r)).prod volume) := by
  dsimp only
  let q := (n:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr hn
  let A := fun t => q*boundaryAngle q p t
  let f := scaledTrace hq p hp
  obtain ⟨hpos,hL,hR⟩ := S.radii hn.ne' hp
  have hFa : f (A L) = 0 := by
    dsimp [f,A]
    rw [scaledTrace_at_boundaryAngle,hL,mul_zero]
  have hFb : f (A R) = 0 := by
    dsimp [f,A]
    rw [scaledTrace_at_boundaryAngle,hR,mul_zero]
  have hab : A L < A R := mul_lt_mul_of_pos_left
    (strictMono_boundaryAngle hq p hp (S.left_lt.trans S.right_lt)) hq
  obtain ⟨gL,hgL,hleft⟩ := S.actual_scaledTrace_inward_root_profile hn hMax hp hs
    (r := L) (e := 1) (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨gR,hgR,hright⟩ := S.actual_scaledTrace_inward_root_profile hn hMax hp hs
    (r := R) (e := -1) (Or.inr ⟨rfl,rfl⟩)
  obtain ⟨C,hC,hSecond⟩ := actual_scaledTrace_uniform_interval_second_deriv S hn hMax hp hs
  have hSmooth (x : ℝ) (hx : x ∈ Ioo (A L) (A R)) : ContDiffAt ℝ 2 f x := by
    rw [← image_scaledBoundaryAngle_Ioo hq p hp L R] at hx
    obtain ⟨θ,hθ,rfl⟩ := hx
    obtain ⟨hcrit,hreg⟩ := phase_nonzero_in_cap hn.ne' p hMax hp hs hpos
    exact contDiffAt_scaledTrace_open_seam n hn p hp S.width hpos hθ hcrit
      (S.bijective hn hMax hp hs) (hreg θ hθ)
  exact integrable_prod_line_zeroCut_of_inward_profiles hab hlr hu hU
    (continuous_scaledTrace hq p hp) hFa hFb hSmooth hC hSecond hgL hgR
    (by simpa only [one_mul] using hleft)
    (by simpa only [neg_one_mul,← sub_eq_add_neg] using hright)
end Krzyz.Proofs.ActualSourceCapChart
end Replay_ActualClosedCutPairings
noncomputable section Replay_WeldedPeriodizedPairing
namespace Krzyz.Proofs.WeldedPeriodizedPairing
open Set Filter MeasureTheory BoundaryCapMap BoundaryPeriodIntegral WeldedKernelPairing
open scoped BigOperators
def groupedPeriodization {ι : Type*} [Fintype ι] (T : ℝ) (g : ι → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i, ∑' j : ℤ, g i (x+j*T)
theorem summable_period_shifts_of_bounded_support {T : ℝ} (hT : 0 < T)
    {g : ℝ → ℝ} {C : ℝ} (hC : ∀ t, C < |t| → g t = 0) (x : ℝ) :
    Summable fun j : ℤ => g (x+j*T) := by
  let N : ℤ := ⌈(C+|x|)/T⌉
  apply summable_of_ne_finset_zero (s := Finset.Icc (-N) N)
  intro j hj
  apply hC
  by_contra! hab
  have hProd : |(j : ℝ)| * T ≤ C+|x| := by
    have h' := abs_sub_le (x+j*T) 0 x
    rw [show x+j*T-x = j*T by ring,abs_mul,abs_of_pos hT,sub_zero,zero_sub,abs_neg] at h'
    exact h'.trans (add_le_add hab le_rfl)
  have hAbs : |(j : ℝ)| ≤ (N : ℝ) :=
    ((le_div_iff₀ hT).mpr hProd).trans (Int.le_ceil _)
  rcases abs_le.mp hAbs with ⟨hL,hR⟩
  have hL' : -N ≤ j := by exact_mod_cast hL
  have hR' : j ≤ N := by exact_mod_cast hR
  exact hj (Finset.mem_Icc.mpr ⟨hL',hR'⟩)
theorem groupedPeriodization_translated_groups {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (T x : ℝ) (owner : κ → ι) (shift : κ → ℤ) (e : κ → ℝ → ℝ)
    (hSum : ∀ k, Summable fun j : ℤ => e k (x+j*T)) :
    let g := fun i t =>
      ∑ k ∈ Finset.univ.filter (fun k => owner k = i), e k (t+shift k*T)
    (∀ i, Summable fun j : ℤ => g i (x+j*T)) ∧
      groupedPeriodization T g x = groupedPeriodization T e x := by
  dsimp only
  have hAdd (j : ℤ) (k : κ) : x+j*T+shift k*T = x+((j+shift k : ℤ) : ℝ)*T := by
    push_cast
    ring
  have hEach (k : κ) : Summable fun j : ℤ => e k (x+j*T+shift k*T) := by
    simp_rw [hAdd]
    exact (Equiv.addRight (shift k)).summable_iff.mpr (hSum k)
  have hEachEq (k : κ) : (∑' j : ℤ, e k (x+j*T+shift k*T)) =
      ∑' j : ℤ, e k (x+j*T) := by
    simp_rw [hAdd]
    exact (Equiv.addRight (shift k)).tsum_eq (fun j : ℤ => e k (x+j*T))
  refine ⟨fun i => (hasSum_sum fun k _ => (hEach k).hasSum).summable,?_⟩
  unfold groupedPeriodization
  simp_rw [Summable.tsum_finsetSum (fun k _ => hEach k),hEachEq]
  simpa using Finset.sum_fiberwise_eq_sum_filter
    (Finset.univ : Finset κ) (Finset.univ : Finset ι) owner
    (fun k => ∑' j : ℤ, e k (x+j*T))
theorem sum_integral_mul_eq_periodized {ι : Type*} [Fintype ι]
    {T : ℝ} (hT : 0 < T) (a : ℝ) (g : ι → ℝ → ℝ)
    {W : ℝ → ℝ} (hW : Function.Periodic W T)
    (hInt : ∀ i, Integrable (fun x => g i x*W x))
    (hShift : ∀ᵐ x ∂(volume.restrict (Ioc a (a+T))),
      ∀ i, Summable (fun j : ℤ => g i (x+j*T))) :
    (∑ i, ∫ x : ℝ, g i x*W x) =
      ∫ x in Ioc a (a+T), groupedPeriodization T g x*W x := by
  classical
  have hSum : Integrable (fun x => ∑ i, g i x*W x) :=
    integrable_finsetSum _ fun i _ => hInt i
  rw [← integral_finsetSum (Finset.univ : Finset ι) (fun i _ => hInt i),
    integral_eq_integral_tsum_period_shifts hT a hSum]
  apply integral_congr_ae
  filter_upwards [hShift] with x hx
  have hper (j : ℤ) : W (x+j*T) = W x := hW.int_mul j x
  simp_rw [hper,← Finset.sum_mul,tsum_mul_right]
  rw [groupedPeriodization,Summable.tsum_finsetSum (fun i _ => hx i)]
theorem kernel_action_periodic {T : ℝ} {f K : ℝ → ℝ} {ν : Measure ℝ}
    (hf : Function.Periodic f T) :
    Function.Periodic (fun y => ∫ s, K s*symmetricDeficit f y s ∂ν) T := by
  intro y
  apply integral_congr_ae
  filter_upwards with s
  have hAdd : y+T+s = y+s+T := by ring
  have hSub : y+T-s = (y-s)+T := by ring
  simp only [symmetricDeficit,hAdd,hSub,hf y,hf (y+s),hf (y-s)]
theorem sum_integral_mul_periodicKernel_comm {ι : Type*} [Fintype ι]
    {T : ℝ} (hT : 0 < T) (a : ℝ) (u v : ι → ℝ → ℝ)
    {U V K : ℝ → ℝ} {ν : Measure ℝ} [SFinite ν]
    (hUp : Function.Periodic U T) (hVp : Function.Periodic V T)
    (hUm : Measurable U) (hVm : Measurable V) {M N : ℝ}
    (hU : ∀ y, ‖U y‖ ≤ M) (hV : ∀ y, ‖V y‖ ≤ N)
    (hUSum : ∀ᵐ x ∂(volume.restrict (Ioc a (a+T))),
      ∀ i, Summable (fun j : ℤ => u i (x+j*T)))
    (hVSum : ∀ᵐ x ∂(volume.restrict (Ioc a (a+T))),
      ∀ i, Summable (fun j : ℤ => v i (x+j*T)))
    (hUFold : groupedPeriodization T u =ᵐ[volume.restrict (Ioc a (a+T))] U)
    (hVFold : groupedPeriodization T v =ᵐ[volume.restrict (Ioc a (a+T))] V)
    (huLine : ∀ i, Integrable (fun y => u i y*(∫ s, K s*symmetricDeficit V y s ∂ν)))
    (hvLine : ∀ i, Integrable (fun y => v i y*(∫ s, K s*symmetricDeficit U y s ∂ν)))
    (hUV : Integrable (fun p : ℝ × ℝ => U p.1 * (K p.2*symmetricDeficit V p.1 p.2))
      ((volume.restrict (Ioc a (a+T))).prod ν))
    (hVU : Integrable (fun p : ℝ × ℝ => V p.1 * (K p.2*symmetricDeficit U p.1 p.2))
      ((volume.restrict (Ioc a (a+T))).prod ν)) :
    (∑ i, ∫ y, u i y*(∫ s, K s*symmetricDeficit V y s ∂ν)) =
      ∑ i, ∫ y, v i y*(∫ s, K s*symmetricDeficit U y s ∂ν) := by
  let WU := fun y => ∫ s, K s*symmetricDeficit U y s ∂ν
  let WV := fun y => ∫ s, K s*symmetricDeficit V y s ∂ν
  have hu := sum_integral_mul_eq_periodized hT a u (kernel_action_periodic hVp) huLine hUSum
  have hv := sum_integral_mul_eq_periodized hT a v (kernel_action_periodic hUp) hvLine hVSum
  change (∑ i, ∫ y, u i y*WV y) = ∫ y in Ioc a (a+T), groupedPeriodization T u y*WV y at hu
  change (∑ i, ∫ y, v i y*WU y) = ∫ y in Ioc a (a+T), groupedPeriodization T v y*WU y at hv
  calc
    _ = ∫ y in Ioc a (a+T), groupedPeriodization T u y*WV y := hu
    _ = ∫ y in Ioc a (a+T), U y*WV y := integral_congr_ae (hUFold.mono fun y h => congrArg (fun z : ℝ => z * WV y) h)
    _ = ∫ y in Ioc a (a+T), V y*WU y :=
      integral_mul_periodicKernel_comm hT a hUp hVp hUm hVm hU hV hUV hVU
    _ = ∫ y in Ioc a (a+T), groupedPeriodization T v y*WU y :=
      integral_congr_ae (hVFold.mono fun y h => congrArg (fun z : ℝ => z * WU y) h.symm)
    _ = _ := hv.symm
theorem mixed_pairing_symmetry_of_components {ι : Type*} [Fintype ι]
    (u v : ι → ℝ → ℝ) (PU PV : ℝ → ℝ) (BU BV : ι → ℝ → ℝ)
    (hUP : ∀ i, Integrable (fun y => u i y*PV y))
    (hUB : ∀ i, Integrable (fun y => u i y*BV i y))
    (hVP : ∀ i, Integrable (fun y => v i y*PU y))
    (hVB : ∀ i, Integrable (fun y => v i y*BU i y))
    (hPeriod : (∑ i, ∫ y, u i y*PV y) = ∑ i, ∫ y, v i y*PU y)
    (hLine : ∀ i, (∫ y, u i y*BV i y) = ∫ y, v i y*BU i y) :
    (∑ i, ∫ y, u i y*(PV y+BV i y)) = ∑ i, ∫ y, v i y*(PU y+BU i y) := by
  have hU (i : ι) : (∫ y, u i y*(PV y+BV i y)) =
      (∫ y, u i y*PV y) + ∫ y, u i y*BV i y := by
    simp_rw [mul_add]
    exact integral_add (hUP i) (hUB i)
  have hV (i : ι) : (∫ y, v i y*(PU y+BU i y)) =
      (∫ y, v i y*PU y) + ∫ y, v i y*BU i y := by
    simp_rw [mul_add]
    exact integral_add (hVP i) (hVB i)
  simp_rw [hU,hV,Finset.sum_add_distrib,hPeriod,hLine]
end Krzyz.Proofs.WeldedPeriodizedPairing
end Replay_WeldedPeriodizedPairing
noncomputable section Replay_NominalCapSpanCount
namespace Krzyz.CosineContactLobes
theorem sum_spans_and_exists_long_of_cycle {N n : ℕ} (idx : ℕ → ℤ) (span : ℕ → ℕ)
    (hStep : ∀ i < N, idx (i + 1) = idx i + (span i : ℤ))
    (hPeriod : idx N = idx 0 + (n : ℤ)) (hPos : ∀ i < N, 0 < span i) :
    (∑ i ∈ Finset.range N, span i) = n ∧ N ≤ n ∧ ((∃ i < N, 1 < span i) ↔ N < n) := by
  have hSum (j : ℕ) (hj : j ≤ N) : idx j = idx 0 + ((∑ i ∈ Finset.range j, span i : ℕ) : ℤ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hStep j ((Nat.lt_succ_self j).trans_le hj), ih (Nat.le_of_succ_le hj),
        Finset.sum_range_succ, Nat.cast_add, add_assoc]
  have hEqual := add_left_cancel ((hSum N le_rfl).symm.trans hPeriod)
  have hn : (∑ i ∈ Finset.range N, span i) = n := by exact_mod_cast hEqual
  have hOne : (∑ _i ∈ Finset.range N, 1 : ℕ) = N := by simp
  have hLe (i : ℕ) (hi : i ∈ Finset.range N) : 1 ≤ span i := hPos i (Finset.mem_range.mp hi)
  have hSize : N ≤ n := by rw [← hOne, ← hn]; exact Finset.sum_le_sum hLe
  refine ⟨hn, hSize, ?_⟩
  constructor
  · rintro ⟨i,hi,hGt⟩
    rw [← hOne, ← hn]
    exact Finset.sum_lt_sum hLe ⟨i, Finset.mem_range.mpr hi, hGt⟩
  · intro hLt
    by_contra! h
    have hAll : (∑ i ∈ Finset.range N, span i) = ∑ _i ∈ Finset.range N, 1 :=
      Finset.sum_congr rfl (fun i hi => le_antisymm (h i (Finset.mem_range.mp hi)) (hLe i hi))
    rw [hn, hOne] at hAll
    exact hLt.ne hAll.symm
theorem contact_within_collar {a b c ε : ℝ} (hLeft : c - a < ε) (hRight : b - c < ε) :
    ∀ y ∈ Set.Icc a b, |y - c| < ε := by
  intro y hy
  exact abs_lt.mpr ⟨by linarith only [hLeft, hy.1], by linarith only [hRight, hy.2]⟩
end Krzyz.CosineContactLobes
end Replay_NominalCapSpanCount
noncomputable section Replay_NominalReferenceAssignment
namespace Krzyz.CosineContactLobes
open Set
theorem partition_of_strict_index_steps {N : ℕ} (idx : ℕ → ℤ)
    (hStep : ∀ i < N, idx i < idx (i+1)) (q : ℤ) :
    q ∈ Ico (idx 0) (idx N) ↔ ∃! i : Fin N, q ∈ Ico (idx i.val) (idx (i.val+1)) := by
  let g := fun i => idx (min i N)
  have hG : Monotone g := monotone_nat_of_le_succ fun i => by
    by_cases hi : i < N
    · dsimp only [g]
      rw [min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi)]
      exact (hStep i hi).le
    · simp only [g,min_eq_right (le_of_not_gt hi),
        min_eq_right ((le_of_not_gt hi).trans (Nat.le_succ i)),le_refl]
  have hMono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) : idx i ≤ idx j := by
    simpa only [g,min_eq_left (hij.trans hj),min_eq_left hj] using hG hij
  have hExists (j : ℕ) (hj : j ≤ N) (hq : q ∈ Ico (idx 0) (idx j)) :
      ∃ i < j, q ∈ Ico (idx i) (idx (i+1)) := by
    induction j with
    | zero => exact ((not_lt_of_ge hq.1) hq.2).elim
    | succ j ih =>
      by_cases hLt : q < idx j
      · obtain ⟨i,hi,hq'⟩ := ih (Nat.le_of_succ_le hj) ⟨hq.1,hLt⟩
        exact ⟨i,hi.trans (Nat.lt_succ_self j),hq'⟩
      · exact ⟨j,Nat.lt_succ_self j,⟨le_of_not_gt hLt,hq.2⟩⟩
  constructor
  · intro hq
    obtain ⟨i,hi,h⟩ := hExists N le_rfl hq
    refine ⟨⟨i,hi⟩,h,?_⟩
    intro j hj
    apply Fin.ext
    obtain ht | he | ht := lt_trichotomy j.val i
    · exact ((not_lt_of_ge ((hMono _ _ (Nat.succ_le_of_lt ht) hi.le).trans h.1)) hj.2).elim
    · exact he
    · exact ((not_lt_of_ge ((hMono _ _ (Nat.succ_le_of_lt ht) j.isLt.le).trans hj.1)) h.2).elim
  · rintro ⟨i,hi,_⟩
    exact ⟨(hMono _ _ (Nat.zero_le i.val) i.isLt.le).trans hi.1,
      hi.2.trans_le (hMono _ _ (Nat.succ_le_of_lt i.isLt) le_rfl)⟩
theorem reference_index_unique_assignment {N n : ℕ} (hN : 0 < N)
    (k l : Fin N → ℤ) (hPos : ∀ i, k i < l i)
    (hAdj : ∀ (i : Fin N) (hi : i.val+1 < N), l i = k ⟨i.val+1,hi⟩)
    (hWrap : l ⟨N-1,Nat.sub_lt hN Nat.zero_lt_one⟩ = k ⟨0,hN⟩ + (n : ℤ)) (q : ℤ) :
    q ∈ Ico (k ⟨0,hN⟩) (k ⟨0,hN⟩+(n : ℤ)) ↔ ∃! i : Fin N, q ∈ Ico (k i) (l i) := by
  let idx := fun j : ℕ => if hj : j < N then k ⟨j,hj⟩ else k ⟨0,hN⟩+(n : ℤ)
  have hIdx (i : Fin N) : idx i.val = k i := by simp [idx,i.isLt]
  have hNext (i : Fin N) : idx (i.val+1) = l i := by
    by_cases hi : i.val+1 < N
    · simpa [idx,hi] using (hAdj i hi).symm
    · have he : i = (⟨N-1,Nat.sub_lt hN Nat.zero_lt_one⟩ : Fin N) := by
        apply Fin.ext
        change i.val = N-1
        have h := i.isLt
        omega
      rw [show idx (i.val+1) = k ⟨0,hN⟩+(n : ℤ) by simp [idx,hi],he,hWrap]
  have hStep (j : ℕ) (hj : j < N) : idx j < idx (j+1) := by
    rw [show idx j = k ⟨j,hj⟩ from hIdx ⟨j,hj⟩,show idx (j+1) = l ⟨j,hj⟩ from hNext ⟨j,hj⟩]
    exact hPos ⟨j,hj⟩
  have h := partition_of_strict_index_steps idx hStep q
  simpa only [show idx 0 = k ⟨0,hN⟩ from hIdx ⟨0,hN⟩,
    show idx N = k ⟨0,hN⟩+(n : ℤ) by simp [idx],hIdx,hNext] using h
theorem reference_window_subset_turn {N n : ℕ} (hN : 0 < N)
    (k l : Fin N → ℤ) (hPos : ∀ i, k i < l i)
    (hAdj : ∀ (i : Fin N) (hi : i.val+1 < N), l i = k ⟨i.val+1,hi⟩)
    (hWrap : l ⟨N-1,Nat.sub_lt hN Nat.zero_lt_one⟩ = k ⟨0,hN⟩+(n : ℤ))
    (i : Fin N) : Ico (k i) (l i) ⊆ Ico (k ⟨0,hN⟩) (k ⟨0,hN⟩+(n : ℤ)) := by
  let last : Fin N := ⟨N-1,Nat.sub_lt hN Nat.zero_lt_one⟩
  let g (j : ℕ) := if hj : j < N then k ⟨j,hj⟩ else k ⟨0,hN⟩+(n : ℤ)
  have hG (i : Fin N) : g i.val = k i := by simp [g,i.isLt]
  have hNext (i : Fin N) : g (i.val+1) = l i := by
    by_cases hi : i.val+1 < N
    · simpa [g,hi] using (hAdj i hi).symm
    · have he : i = last := Fin.ext (by dsimp [last]; have h := i.isLt; omega)
      rw [show g (i.val+1) = k ⟨0,hN⟩+(n : ℤ) by simp only [g,dif_neg hi],he]
      exact hWrap.symm
  have hMono : Monotone g := monotone_nat_of_le_succ fun j => by
    by_cases hj : j < N
    · rw [show g j = k ⟨j,hj⟩ from hG ⟨j,hj⟩,show g (j+1) = l ⟨j,hj⟩ from hNext ⟨j,hj⟩]
      exact (hPos ⟨j,hj⟩).le
    · have hn : ¬j+1<N := by omega
      simp only [g,dif_neg hj,dif_neg hn,le_refl]
  have hL := hMono (Nat.zero_le i.val)
  have hR := hMono (Nat.succ_le_of_lt i.isLt)
  rw [hG i,show g 0 = k ⟨0,hN⟩ from hG ⟨0,hN⟩] at hL
  rw [hNext i,show g N = k ⟨0,hN⟩+(n : ℤ) by simp [g]] at hR
  exact Ico_subset_Ico hL hR
end Krzyz.CosineContactLobes
end Replay_NominalReferenceAssignment
noncomputable section Replay_ReferenceOverlap
namespace Krzyz.ReferenceResidual
open Set ReferenceProfile RayTail
open scoped Real
def neighboringExteriorLoad (z : ℝ) : ℝ :=
  (∑' j : ℕ, exterior (rayDistance z j)) + (∑' j : ℕ, exterior (rayDistance z (-(j : ℤ) - 2)))
def rayBound (a h : ℝ) : ℝ := 1 / a ^ 2 + 1 / (h * (a + h / 2))
theorem rayBound_le {a b h k : ℝ} (hb : 0 < b) (hk : 0 < k)
    (hba : b ≤ a) (hkh : k ≤ h) : rayBound a h ≤ rayBound b k := by
  have hden : k * (b + k / 2) ≤ h * (a + h / 2) :=
    mul_le_mul hkh (by linarith only [hba, hkh]) (by positivity) (hk.le.trans hkh)
  unfold rayBound
  exact add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hb.le hba 2))
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
theorem exterior_sum_le {a : ℝ} (ha : 0 < a) (d : ℕ → ℝ)
    (hd : ∀ j, capRadius ≤ d j) (hlo : ∀ j, location a (2 * π) j ≤ d j - π / 2)
    (hs : Summable (fun j => exterior (d j))) :
    (∑' j, exterior (d j)) ≤ 2 * rayBound a (2 * π) := by
  have hπ : 0 < 2 * π := by positivity
  obtain ⟨hs', _, hupper⟩ := reciprocalSquare_bounds ha hπ
  have hpoint (j : ℕ) : exterior (d j) ≤ 2 * (location a (2 * π) j)⁻¹ ^ 2 := by
    refine (exterior_rational_bounds (hd j)).2.trans ?_
    rw [inv_pow, ← div_eq_mul_inv]
    have hj := location_pos ha hπ.le j
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hj.le (hlo j) 2)
  have hsum := Summable.tsum_le_tsum hpoint hs (hs'.mul_left 2)
  rw [tsum_mul_left] at hsum
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he : 2 * π / 2 = π := by ring
  simpa only [rayBound, he] using hupper
theorem neighboringExteriorLoad_mul_bound_lt {z : ℝ}
    (hl : -(881 / 1000 : ℝ) ≤ z) (hr : z ≤ -contactRadius) :
    Krzyz.bound * neighboringExteriorLoad z < 21 / 50 := by
  let d₁ (j : ℕ) := rayDistance z (j : ℤ)
  let d₂ (j : ℕ) := rayDistance z (-(j : ℤ) - 2)
  let a : ℝ := π - 1
  let b : ℝ := 5 * π / 2 - 881 / 1000
  have hπ := Real.pi_gt_d2
  have ha : (107 / 50 : ℝ) ≤ a := by unfold a; linarith only [hπ]
  have hb : (6969 / 1000 : ℝ) ≤ b := by unfold b; linarith only [hπ]
  have hr' : z ≤ 1 - π / 2 := by unfold contactRadius at hr; linarith only [hr]
  have h₁ (j : ℕ) : location a (2 * π) j ≤ d₁ j - π / 2 := by
    have hdist : (2 * (j : ℝ) + 1) * π - z ≤ d₁ j := by
      unfold d₁ rayDistance
      rw [Int.cast_natCast, ← neg_sub]
      exact neg_le_abs _
    unfold location a
    linarith only [hdist, hr']
  have h₂ (j : ℕ) : location b (2 * π) j ≤ d₂ j - π / 2 := by
    have hdist : z + (2 * (j : ℝ) + 3) * π ≤ d₂ j := by
      unfold d₂ rayDistance
      push_cast
      rw [show z - (2 * (-(j : ℝ) - 2) + 1) * π = z + (2 * (j : ℝ) + 3) * π by ring]
      exact le_abs_self _
    unfold location b
    linarith only [hdist, hl]
  have hc {t d : ℝ} (ht : 1 ≤ t) (h : t ≤ d - π / 2) : capRadius ≤ d := by
    unfold capRadius
    linarith only [ht, h]
  have hA (j : ℕ) : 1 ≤ location a (2 * π) j := by
    have h₀ : 0 ≤ 2 * π * (j : ℝ) := by positivity
    unfold location
    linarith only [h₀, ha]
  have hB (j : ℕ) : 1 ≤ location b (2 * π) j := by
    have h₀ : 0 ≤ 2 * π * (j : ℝ) := by positivity
    unfold location
    linarith only [h₀, hb]
  have hs₁ : Summable (fun j : ℕ => exterior (d₁ j)) :=
    (summable_periodic_exterior z).comp_injective (fun _ _ h => Int.ofNat_inj.mp h)
  have hs₂ : Summable (fun j : ℕ => exterior (d₂ j)) :=
    (summable_periodic_exterior z).comp_injective (fun _ _ h => by omega)
  have hF := exterior_sum_le ((by norm_num : (0 : ℝ) < 107 / 50).trans_le ha) d₁ (fun j => hc (hA j) (h₁ j)) h₁ hs₁
  have hG := exterior_sum_le ((by norm_num : (0 : ℝ) < 6969 / 1000).trans_le hb) d₂ (fun j => hc (hB j) (h₂ j)) h₂ hs₂
  have hh : (157 / 25 : ℝ) ≤ 2 * π := by linarith only [hπ]
  have hload : neighboringExteriorLoad z ≤ 2 * (rayBound (107 / 50) (157 / 25) + rayBound (6969 / 1000) (157 / 25)) := by
    have hA' := rayBound_le (by norm_num : (0 : ℝ) < 107 / 50) (by norm_num) ha hh
    have hB' := rayBound_le (by norm_num : (0 : ℝ) < 6969 / 1000) (by norm_num) hb hh
    change (∑' j, exterior (d₁ j)) + (∑' j, exterior (d₂ j)) ≤ _
    linarith only [hF, hG, hA', hB']
  have hnonneg : 0 ≤ neighboringExteriorLoad z :=
    add_nonneg (tsum_nonneg fun _ => exterior_nonneg _) (tsum_nonneg fun _ => exterior_nonneg _)
  have hK : Krzyz.bound ≤ 736 / 1000 := by
    unfold Krzyz.bound
    exact (div_le_iff₀ (Real.exp_pos _)).2 (by linarith only [Real.exp_one_gt_d9])
  exact (mul_le_mul hK hload hnonneg (by norm_num)).trans_lt (by norm_num [rayBound])
theorem neighboring_overlap_residual_neg {z : ℝ}
    (hl : -(881 / 1000 : ℝ) ≤ z) (hr : z ≤ -contactRadius) :
    3 * (Krzyz.bound * neighboringExteriorLoad z) - 2 * Real.cos z < 0 := by
  let δ : ℝ := 881 / 1000
  have hC : 0 < contactRadius := contactRadius_pos
  have hz : |z| ≤ δ := abs_le.mpr ⟨hl, by unfold δ; linarith only [hr, hC]⟩
  have hcos : Real.cos δ ≤ Real.cos z := by
    have hδπ : δ ≤ π := by unfold δ; linarith only [Real.pi_gt_three]
    rw [← Real.cos_abs z]
    exact Real.antitoneOn_cos ⟨abs_nonneg _, hz.trans hδπ⟩ ⟨by unfold δ; norm_num, hδπ⟩ hz
  have hv := Real.one_sub_sq_div_two_le_cos (x := δ / 2)
  have hp : 0 ≤ 1 - (δ / 2) ^ 2 / 2 := by unfold δ; norm_num
  have hq := pow_le_pow_left₀ hp hv 2
  have hD : 2 * Real.cos δ = 4 * (Real.cos (δ / 2)) ^ 2 - 2 := by
    have he : 2 * (δ / 2) = δ := by ring
    calc
      _ = 2 * Real.cos (2 * (δ / 2)) := by rw [he]
      _ = _ := by rw [Real.cos_two_mul]; ring
  have hfloor : (126 / 100 : ℝ) < 2 * Real.cos δ := by
    rw [hD]
    unfold δ at hq
    norm_num at hq
    linarith only [hq]
  linarith only [hfloor, hcos, neighboringExteriorLoad_mul_bound_lt hl hr]
end Krzyz.ReferenceResidual
end Replay_ReferenceOverlap
noncomputable section Replay_ReferenceSpanGuard
namespace Krzyz.ReferenceResidual
open ReferenceProfile
open scoped Real BigOperators
theorem unassigned_overlap_residual_lt_zero {z W P A : ℝ}
    (hLeft : -(881 / 1000 : ℝ) ≤ z) (hRight : z ≤ -contactRadius)
    (hOther : W ≤ Krzyz.bound * neighboringExteriorLoad z)
    (hPeriodic : 2*P = 2*Real.cos z + W) (hAssigned : A ≤ W) :
    P + A - 2*Real.cos z < 0 := by
  linarith only [hOther,hPeriodic,hAssigned,neighboring_overlap_residual_neg hLeft hRight]
theorem span_one_strict_at_contact {z : ℝ}
    (hWindow : -contactRadius ≤ z ∧ -contactRadius ≤ opposite 1 z)
    (hContact : latticeDistance z ∈ Set.Ico 0 contactRadius) :
    spanLoad 1 z < 0 := by
  have hd : latticeDistance z ∈ Set.Icc 0 contactRadius := ⟨hContact.1,hContact.2.le⟩
  let s := contactParameter (latticeDistance z)
  have hs : s ∈ Set.Icc 0 1 := contactParameter_mem _
  have hslt : s < 1 := by
    apply lt_of_le_of_ne hs.2
    intro he
    have hEq := contactParameter_eq_distance hd
    change contactDistance s = latticeDistance z at hEq
    rw [he,contactDistance_one] at hEq
    exact hContact.2.ne hEq.symm
  have hC : 1 < contact (latticeDistance z) := by
    unfold contact
    change 1 < 2/(1+s^2)
    apply (lt_div_iff₀ (by positivity)).mpr
    have hsq : s^2 < 1 := pow_lt_one₀ hs.1 hslt (by decide : 2 ≠ 0)
    linarith only [hsq]
  rw [spanLoad,if_pos hWindow,Finset.sum_range_one,sub_lt_zero]
  exact (exterior_le_one _).trans_lt hC
theorem residual_eq_spanLoad_at_contact {m : ℕ} {z P Q : ℝ} (B : ℕ → ℝ)
    (hWindow : -contactRadius ≤ z ∧ -contactRadius ≤ opposite m z)
    (hLine : ∀ j ∈ Finset.range m, B j = Krzyz.bound * exterior (rayDistance z j))
    (hPeriodic : Q - P = Krzyz.bound * contact (latticeDistance z)) :
    P + (∑ j ∈ Finset.range m, B j) - Q = Krzyz.bound * spanLoad m z := by
  rw [spanLoad,if_pos hWindow,mul_sub,Finset.mul_sum]
  rw [Finset.sum_congr rfl hLine]
  linarith only [hPeriodic]
theorem residual_eq_spanLoad_on_assigned_cap {m i : ℕ} {z P Q : ℝ} (B : ℕ → ℝ)
    (hi : i ∈ Finset.range m)
    (hWindow : -contactRadius ≤ z ∧ -contactRadius ≤ opposite m z)
    (hLine : ∀ j ∈ (Finset.range m).erase i, B j = Krzyz.bound * exterior (rayDistance z j))
    (hWeld : P + B i = Q)
    (hE : exterior (rayDistance z i) = 1) (hC : contact (latticeDistance z) = 1) :
    P + (∑ j ∈ Finset.range m, B j) - Q = Krzyz.bound * spanLoad m z := by
  let E (j : ℕ) := exterior (rayDistance z j)
  have hErase : (∑ j ∈ (Finset.range m).erase i, E j) + E i = ∑ j ∈ Finset.range m, E j :=
    Finset.sum_erase_add _ E hi
  rw [spanLoad,if_pos hWindow,hC]
  change _ = Krzyz.bound * ((∑ j ∈ Finset.range m, E j) - 1)
  rw [← hErase,show E i = 1 from hE,add_sub_cancel_right]
  rw [← Finset.sum_erase_add _ B hi,Finset.mul_sum,Finset.sum_congr rfl hLine]
  linarith only [hWeld]
set_option maxHeartbeats 500000 in
theorem neighboringExteriorLoad_eq_tsum_excluding (z : ℝ) :
    neighboringExteriorLoad z =
      ∑' j : ℤ, if j = -1 then 0 else exterior (rayDistance z j) := by
  let f (j : ℤ) := exterior (rayDistance z j)
  let g (j : ℤ) := if j = -1 then 0 else f j
  have hFs : Summable f := summable_periodic_exterior z
  have hGs : Summable g := by
    apply Summable.of_nonneg_of_le (f := f) _ _ hFs
    · intro j
      unfold g f
      split <;> simp [exterior_nonneg]
    · intro j
      unfold g f
      split <;> simp [exterior_nonneg]
  have hNat (j : ℕ) : g j = f j := by
    unfold g
    exact if_neg (by omega)
  have hTail (j : ℕ) : g (-((j+1 : ℕ) : ℤ)-1) = f (-(j : ℤ)-2) := by
    have h : (-((j+1 : ℕ) : ℤ)-1 : ℤ) = -(j : ℤ)-2 := by omega
    rw [h]
    unfold g
    exact if_neg (by omega)
  have hNegS : Summable (fun j : ℕ => g (-(j : ℤ)-1)) :=
    hGs.comp_injective (fun i j h => by omega)
  have hShift := hNegS.sum_add_tsum_nat_add 1
  have hNeg : (∑' j : ℕ, g (-(j : ℤ)-1)) = ∑' j : ℕ, f (-(j : ℤ)-2) := by
    rw [← hShift,Finset.sum_range_one]
    have h0 : g (-(↑(0 : ℕ) : ℤ)-1) = 0 := by simp [g]
    rw [h0,zero_add]
    exact tsum_congr hTail
  rw [tsum_of_nat_of_neg_add_one (f := g)
    (hGs.comp_injective (fun _ _ h => Int.ofNat_inj.mp h))
    (by simpa only [neg_add_rev,add_comm,sub_eq_add_neg] using hNegS)]
  unfold neighboringExteriorLoad
  have hArg (j : ℕ) : -((j : ℤ)+1) = -(j : ℤ)-1 := by omega
  simp_rw [hArg,hNat,hNeg,f]
end Krzyz.ReferenceResidual
end Replay_ReferenceSpanGuard
noncomputable section Replay_ReferenceCapTranslation
namespace Krzyz.Proofs.ReferenceCapTraces
open AtomMotion BoundaryCoefficient BoundaryVariation BoundaryCapMap ReferenceResidual
open Set
open scoped Real
theorem translated_reference_exterior_line_eq_profile
    (v : ℝ → ℝ)
    (hv : ∀ x ∉ Icc (π/2-1) (3*π/2+1),
      lineTraceOperator v x = bound * ReferenceProfile.exterior |x-π|)
    (y : ℝ) (j : ℤ)
    (hy : y-(j : ℝ)*(2*π) ∉ Icc (π/2-1) (3*π/2+1)) :
    lineTraceOperator (fun x => v (x-(j : ℝ)*(2*π))) y =
      bound * ReferenceProfile.exterior (rayDistance y j) := by
  let d : ℝ := (j : ℝ)*(2*π)
  have h : symmetricDeficit (fun x => v (x-d)) y = symmetricDeficit v (y-d) := by
    funext s
    simp only [symmetricDeficit,show y+s-d = y-d+s by ring,show y-s-d = y-d-s by ring]
  change lineTraceOperator (fun x => v (x-d)) y = _
  unfold lineTraceOperator
  rw [h]
  change lineTraceOperator v (y-d) = _
  have hd : |y-d-π| = rayDistance y j := by
    unfold rayDistance d
    congr 1
    ring
  rw [hv _ hy,hd]
end Krzyz.Proofs.ReferenceCapTraces
end Replay_ReferenceCapTranslation
noncomputable section Replay_WeldedVariationMean
namespace Krzyz.Proofs.WeldedVariationMean
open Complex Set MeasureTheory AtomMotion BoundaryClosed BoundaryVariation
open scoped BigOperators
theorem integral_variationTrace_mean {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) :
    (∫ y : ℝ in 0..2*Real.pi*(n : ℝ), variationTrace n hn p hp y) =
      -(2*Real.pi*(n:ℝ))*(Krzyz.coeff n (diskFunction p)).re := by
  let q := (n : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr hn
  obtain ⟨B,hB,hB0,hEq⟩ := exists_left_regular_potential n hn p hp
  let A (z : ℂ) := B z + z^n
  have hA : DiffContOnCl ℂ A disk :=
    ⟨hB.1.add (differentiable_id.pow n).differentiableOn,
      hB.2.add (continuous_id.pow n).continuousOn⟩
  have hA0 : A 0 = -Krzyz.coeff n (diskFunction p) := by
    simp only [A,hB0,zero_pow hn.ne',add_zero]
  have hSite : Continuous site := Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const)
  have hc : Continuous (fun t => A (site t)) :=
    hA.2.comp_continuous hSite fun t => by
      rw [show closure disk = closedDisk from closure_ball (0 : ℂ) one_ne_zero]
      exact mem_closedDisk.mpr (norm_site t).le
  have hPoint (t : ℝ) : variationTrace n hn p hp (q*t) = (A (site t)).re := by
    have hpow : normSq (site t ^ n) = 1 := by
      rw [normSq_eq_norm_sq,norm_pow,norm_site,one_pow,one_pow]
    unfold variationTrace
    change (sourcePotential n (diskFunction p)
      (closedInverse hq p hp (site ((q*t)/q)))).re = _
    rw [mul_comm q t,mul_div_cancel_right₀ _ hq.ne',
      hEq (site t) (mem_closedDisk.mpr (norm_site t).le) (Complex.exp_ne_zero _)]
    simp [A,Complex.inv_re,hpow,add_comm]
  have hBall : DiffContOnCl ℂ A (Metric.ball 0 |(1 : ℝ)|) := by
    simpa only [abs_one, disk] using hA
  have hMean := hBall.circleAverage (c := (0 : ℂ)) (R := (1 : ℝ))
  have hCircle (t : ℝ) : circleMap 0 1 t = site t := by simp [circleMap,site]
  rw [Real.circleAverage_def] at hMean
  simp_rw [hCircle] at hMean
  have hMeanRe := congrArg Complex.re hMean
  rw [Complex.smul_re,smul_eq_mul,hA0,Complex.neg_re] at hMeanRe
  have hRe := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
    (hc.intervalIntegrable 0 (2*Real.pi))
  change (∫ t : ℝ in 0..2*Real.pi, (A (site t)).re) =
    (∫ t : ℝ in 0..2*Real.pi, A (site t)).re at hRe
  rw [← hRe] at hMeanRe
  have hIntegral :
      (∫ t : ℝ in 0..2*Real.pi, (A (site t)).re) =
        -(2*Real.pi)*(Krzyz.coeff n (diskFunction p)).re := by
    have hpi : 2*Real.pi ≠ 0 := by positivity
    field_simp [hpi] at hMeanRe
    linarith only [hMeanRe]
  have hScale := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := 2*Real.pi) (variationTrace n hn p hp) q
  change q * (∫ t : ℝ in 0..2*Real.pi, variationTrace n hn p hp (q*t)) =
    (∫ y : ℝ in q*0..q*(2*Real.pi), variationTrace n hn p hp y) at hScale
  simp_rw [hPoint] at hScale
  rw [mul_zero,mul_comm q (2*Real.pi),hIntegral] at hScale
  calc
    _ = q * (-(2*Real.pi)*(Krzyz.coeff n (diskFunction p)).re) := hScale.symm
    _ = _ := by dsimp [q]; ring
end Krzyz.Proofs.WeldedVariationMean
end Replay_WeldedVariationMean
noncomputable section Replay_NominalReferenceGrouping
namespace Krzyz.Proofs.NominalReferenceGrouping
open Set MeasureTheory WeldedPeriodizedPairing BoundaryCapMap ReferenceProfile ReferenceResidual
open scoped BigOperators Real
def referenceIndex {n : ℕ} (first : ℤ) (j : Fin n) : ℤ := first + (j.val : ℤ)
theorem referenceIndex_injective {n : ℕ} (first : ℤ) :
    Function.Injective (referenceIndex (n := n) first) := by
  intro i j h
  apply Fin.ext
  unfold referenceIndex at h
  omega
theorem mem_referenceIndex {n : ℕ} (first : ℤ) (j : Fin n) :
    referenceIndex first j ∈ Ico first (first+(n : ℤ)) := by
  have hj := j.isLt
  unfold referenceIndex
  constructor <;> omega
def owner {N n : ℕ} (hN : 0 < N) (k l : Fin N → ℤ)
    (hPos : ∀ i, k i < l i)
    (hAdj : ∀ (i : Fin N) (hi : i.val+1 < N), l i = k ⟨i.val+1,hi⟩)
    (hWrap : l ⟨N-1,Nat.sub_lt hN Nat.zero_lt_one⟩ = k ⟨0,hN⟩+(n : ℤ))
    (j : Fin n) : Fin N :=
  Classical.choose
    ((CosineContactLobes.reference_index_unique_assignment hN k l hPos hAdj hWrap
      (referenceIndex (k ⟨0,hN⟩) j)).mp (mem_referenceIndex (k ⟨0,hN⟩) j)).exists
theorem owner_eq_iff {N n : ℕ} (hN : 0 < N) (k l : Fin N → ℤ)
    (hPos : ∀ i, k i < l i)
    (hAdj : ∀ (i : Fin N) (hi : i.val+1 < N), l i = k ⟨i.val+1,hi⟩)
    (hWrap : l ⟨N-1,Nat.sub_lt hN Nat.zero_lt_one⟩ = k ⟨0,hN⟩+(n : ℤ))
    (j : Fin n) (i : Fin N) :
    owner hN k l hPos hAdj hWrap j = i ↔ referenceIndex (k ⟨0,hN⟩) j ∈ Ico (k i) (l i) := by
  let x := referenceIndex (k ⟨0,hN⟩) j
  let P := fun a : Fin N => x ∈ Ico (k a) (l a)
  have hU : ∃! a, P a :=
    (CosineContactLobes.reference_index_unique_assignment hN k l hPos hAdj hWrap x).mp
      (mem_referenceIndex (k ⟨0,hN⟩) j)
  have hO : P (owner hN k l hPos hAdj hWrap j) := Classical.choose_spec hU.exists
  constructor
  · intro he
    rw [← he]
    exact hO
  · intro hi
    obtain ⟨a,_,ha⟩ := hU
    exact (ha _ hO).trans (ha _ hi).symm
def elementaryAt (v : ℝ → ℝ) (first : ℤ) {n : ℕ} (j : Fin n) (x : ℝ) : ℝ :=
  v (x-(referenceIndex first j : ℝ)*(2*π))
def group {N n : ℕ} (own : Fin n → Fin N) (v : ℝ → ℝ) (first : ℤ)
    (i : Fin N) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => own j = i), elementaryAt v first j x
theorem group_periodization_and_mass {N n : ℕ} (hn : 0 < n)
    (own : Fin n → Fin N) (v : ℝ → ℝ) (first : ℤ) {C : ℝ}
    (hSupp : ∀ y, C < |y| → v y = 0) (hInt : Integrable v) (hNonpos : ∀ y, v y ≤ 0) :
    let T := 2*π*(n : ℝ)
    (∀ i, Integrable (group own v first i)) ∧ (∀ i x, group own v first i x ≤ 0) ∧
    (∑ i, ∫ x : ℝ, group own v first i x) = (n : ℝ)*(∫ x : ℝ, v x) ∧
    ∀ x, (∀ i, Summable fun j : ℤ => group own v first i (x+j*T)) ∧
      groupedPeriodization T (group own v first) x =
        groupedPeriodization T (elementaryAt (n := n) v first) x := by
  dsimp only
  let T := 2*π*(n : ℝ)
  let d (j : Fin n) : ℝ := (referenceIndex first j : ℝ)*(2*π)
  have hT : 0 < T := mul_pos Real.two_pi_pos (Nat.cast_pos.mpr hn)
  have hE (j : Fin n) : Integrable (elementaryAt v first j) := by
    have hMP := measurePreserving_add_right (volume : Measure ℝ) (-d j)
    have he := hMP.integrable_comp_of_integrable hInt
    have hEq : v ∘ (fun x => x + -d j) = elementaryAt v first j := by
      funext x
      exact (congrArg v (sub_eq_add_neg x (d j))).symm
    exact hEq ▸ he
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact integrable_finsetSum _ fun j _ => hE j
  · intro i x
    exact Finset.sum_nonpos fun j _ => hNonpos _
  · have hMass (j : Fin n) : (∫ x : ℝ, elementaryAt v first j x) = ∫ x : ℝ, v x := by
      simpa only [elementaryAt,d,sub_eq_add_neg] using integral_add_right_eq_self v (-d j)
    simp_rw [group,integral_finsetSum _ (fun j _ => hE j)]
    rw [Finset.sum_fiberwise_eq_sum_filter]
    simp [hMass]
  · intro x
    have hSum (j : Fin n) : Summable fun a : ℤ => elementaryAt v first j (x+a*T) := by
      apply summable_period_shifts_of_bounded_support hT (C := C+|d j|)
      intro y hy
      apply hSupp
      have he := abs_add_le (y-d j) (d j)
      rw [sub_add_cancel] at he
      linarith only [he,hy]
    let gv (i : Fin N) (t : ℝ) :=
      ∑ j ∈ Finset.univ.filter (fun j => own j = i), elementaryAt v first j (t+(0 : ℤ)*T)
    have hg : gv = group own v first := by
      funext i t
      simp only [gv,group,Int.cast_zero,zero_mul,add_zero]
    have h := groupedPeriodization_translated_groups T x own (fun _ => 0)
      (elementaryAt v first) hSum
    change (∀ i, Summable fun j : ℤ => gv i (x+j*T)) ∧
      groupedPeriodization T gv x = groupedPeriodization T (elementaryAt v first) x at h
    rw [hg] at h
    exact h
theorem elementary_periodization_eq {n : ℕ} (hn : 0 < n)
    (v V : ℝ → ℝ) (first : ℤ) (hPer : Function.Periodic V (2*π))
    (hInside : ∀ y ∈ Ico 0 (2*π), v y = V y)
    (hOutside : ∀ y ∉ Ico 0 (2*π), v y = 0) (x : ℝ) :
    groupedPeriodization (2*π*(n : ℝ)) (elementaryAt (n := n) v first) x = V x := by
  letI : NeZero n := ⟨hn.ne'⟩
  let e := Int.divModEquiv n
  let B (j : Fin n) (a : ℤ) := elementaryAt v first j (x+a*(2*π*(n:ℝ)))
  let F (j : Fin n) (a : ℤ) : ℤ := first + e.symm (-a,j)
  have hF (j : Fin n) (a : ℤ) : F j a = first + (-a*(n : ℤ)+(j.val : ℤ)) := rfl
  have hB (j : Fin n) (a : ℤ) : B j a = v (x+(-(F j a) : ℤ)*(2*π)) := by
    unfold B elementaryAt referenceIndex
    rw [hF]
    push_cast
    congr 1
    ring
  obtain ⟨w,hw,hUnique⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x 0
  have hW : x+(w : ℝ)*(2*π) ∈ Ico 0 (2*π) := by
    simpa only [zsmul_eq_mul,zero_add] using hw
  obtain ⟨q,j₀,hQ⟩ : ∃ (q : ℤ) (j : Fin n), e.symm (q,j) = -w-first := by
    obtain ⟨p,hEq⟩ := e.symm.surjective (-w-first)
    exact ⟨p.1,p.2,hEq⟩
  let a₀ := -q
  have hF0 : F j₀ a₀ = -w := by dsimp [F,a₀]; rw [neg_neg,hQ]; omega
  have hZero (j : Fin n) (a : ℤ) (hp : (a,j) ≠ (a₀,j₀)) : B j a = 0 := by
    rw [hB]
    apply hOutside
    intro hIn
    have he : -(F j a) = w :=
      hUnique _ (by simpa only [zsmul_eq_mul,zero_add] using hIn)
    have hF' : F j a = F j₀ a₀ := by rw [hF0]; omega
    have hPair : (-a,j) = (-a₀,j₀) := by
      apply e.symm.injective
      exact add_left_cancel (show first+e.symm (-a,j) = first+e.symm (-a₀,j₀) from hF')
    have hj : j = j₀ := congrArg (fun p : ℤ × Fin n => p.2) hPair
    exact hp (Prod.ext (neg_inj.mp (congrArg Prod.fst hPair)) hj)
  change (∑ j : Fin n, ∑' a : ℤ, B j a) = V x
  rw [Finset.sum_eq_single j₀]
  · rw [tsum_eq_single a₀ (fun a ha => hZero j₀ a (fun h => ha (congrArg Prod.fst h))),
      hB,hF0,neg_neg,hInside _ hW]
    exact hPer.int_mul w x
  · intro j _ hj
    have hh : (fun a => B j a) = fun _ => (0 : ℝ) :=
      funext fun a => hZero j a fun h => hj (congrArg Prod.snd h)
    rw [hh,tsum_zero]
  · exact fun h => (h (Finset.mem_univ j₀)).elim
theorem lineTraceOperator_finsetSum {ι : Type*} (s : Finset ι)
    (g : ι → ℝ → ℝ) (y : ℝ)
    (hInt : ∀ i ∈ s, Integrable (fun t => symmetricDeficit (g i) y t / t^2)) :
    lineTraceOperator (fun x => ∑ i ∈ s, g i x) y =
      ∑ i ∈ s, lineTraceOperator (g i) y := by
  have h (t : ℝ) : symmetricDeficit (fun x => ∑ i ∈ s, g i x) y t / t^2 =
      ∑ i ∈ s, symmetricDeficit (g i) y t / t^2 := by
    simp only [symmetricDeficit,Finset.mul_sum]
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  unfold lineTraceOperator
  simp_rw [h,integral_finsetSum _ hInt,Finset.mul_sum]
theorem assigned_exterior_sum_le_neighboring (m : ℕ) (z : ℝ) :
    (∑ j ∈ Finset.range m, exterior (rayDistance z j)) ≤ neighboringExteriorLoad z := by
  let f (j : ℕ) := exterior (rayDistance z j)
  have hF : Summable f :=
    (summable_periodic_exterior z).comp_injective (fun _ _ h => Int.ofNat_inj.mp h)
  have hSum : (∑ j ∈ Finset.range m, f j) ≤ ∑' j : ℕ, f j :=
    hF.sum_le_tsum _ fun j _ => exterior_nonneg _
  exact hSum.trans (le_add_of_nonneg_right (tsum_nonneg fun _ => exterior_nonneg _))
theorem grouped_residual_neg_on_unassigned_overlap {m : ℕ} {z P Q ownLine : ℝ}
    (hl : -(881 / 1000 : ℝ) ≤ z) (hr : z ≤ -contactRadius)
    (hForce : Q = 2*Real.cos z)
    (hSeries : P = ownLine + bound*neighboringExteriorLoad z)
    (hWeld : P+ownLine = Q) :
    P + bound*(∑ j ∈ Finset.range m, exterior (rayDistance z j)) - Q < 0 := by
  have hK : 0 ≤ bound := by unfold bound; positivity
  rw [hForce] at hWeld ⊢
  exact unassigned_overlap_residual_lt_zero hl hr le_rfl
    (by linarith only [hSeries,hWeld])
    (mul_le_mul_of_nonneg_left (assigned_exterior_sum_le_neighboring m z) hK)
open AtomMotion BoundaryCoefficient BoundaryVariation ReferenceCapTraces in
abbrev canonicalTrace : ℝ → ℝ :=
  variationTrace 1 Nat.one_pos oneRootGrid (fun _ => zero_lt_one)
def canonicalCut : ℝ → ℝ := (Ico 0 (2*π)).indicator canonicalTrace
open AtomMotion BoundaryCoefficient BoundaryVariation ReferenceCapTraces in
theorem canonicalCut_eq_seam :
    canonicalCut = seamVariationTrace 1 Nat.one_pos oneRootGrid (fun _ => zero_lt_one)
      (π/2) (3*π/2) := by
  classical
  funext x
  have ⟨hA,hB⟩ := oneRootGrid_physical_endpoints
  have ⟨_,_,hSupport⟩ := oneRootGrid_trace_support
  unfold canonicalCut seamVariationTrace
  simp only [Nat.cast_one,one_mul,hA,hB]
  by_cases hSeam : x ∈ Icc (π/2-1) (3*π/2+1)
  · have hPeriod : x ∈ Ico 0 (2*π) := by
      constructor <;> linarith only [hSeam.1,hSeam.2,Real.pi_gt_d2]
    simp only [indicator_of_mem hPeriod,if_pos hSeam,canonicalTrace]
  · rw [if_neg hSeam]
    by_cases hPeriod : x ∈ Ico 0 (2*π)
    · rw [indicator_of_mem hPeriod]
      exact ((hSupport x hPeriod).2 (fun h => hSeam (Ioo_subset_Icc_self h))).2
    · exact indicator_of_notMem hPeriod _
open AtomMotion BoundaryCoefficient BoundaryVariation ReferenceCapTraces in
theorem canonical_group_periodization_and_mass {N n : ℕ} (hn : 0 < n)
    (own : Fin n → Fin N) (first : ℤ)
    (hNonpos : ∀ x, canonicalTrace x ≤ 0) :
    let T := 2*π*(n : ℝ)
    (∀ i, Integrable (group own canonicalCut first i)) ∧
    (∀ i x, group own canonicalCut first i x ≤ 0) ∧
    (∑ i, ∫ x : ℝ, group own canonicalCut first i x) = -T*bound ∧
    ∀ x, (∀ i, Summable fun j : ℤ => group own canonicalCut first i (x+j*T)) ∧
      groupedPeriodization T (group own canonicalCut first) x = canonicalTrace x := by
  dsimp only
  have hc : Continuous canonicalTrace :=
    continuous_variationTrace 1 Nat.one_pos oneRootGrid (fun _ => zero_lt_one)
  have hInt : Integrable canonicalCut :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      ((hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self)
  have hSupp (x : ℝ) (hx : 2*π < |x|) : canonicalCut x = 0 := by
    apply indicator_of_notMem
    intro h
    rw [abs_of_nonneg h.1] at hx
    exact hx.not_ge h.2.le
  have hNeg (x : ℝ) : canonicalCut x ≤ 0 := by
    unfold canonicalCut
    by_cases hx : x ∈ Ico 0 (2*π)
    · rw [indicator_of_mem hx]
      exact hNonpos x
    · rw [indicator_of_notMem hx]
  obtain ⟨hGI,hGN,hGM,hGF⟩ :=
    group_periodization_and_mass hn own canonicalCut first hSupp hInt hNeg
  have hMean := WeldedVariationMean.integral_variationTrace_mean
    1 Nat.one_pos oneRootGrid (fun _ => zero_lt_one)
  have hCoeff : (coeff 1 (diskFunction oneRootGrid)).re = bound := by
    rw [oneRootGrid_normalizedGlobalMaximizer.2.2, Complex.ofReal_re,
      oneRootGrid_diskFunction_eq_model]
    exact norm_coeff_model Nat.one_pos (by simp) (by simp)
  have hMass : (∫ x : ℝ, canonicalCut x) = -(2*π)*bound := by
    rw [canonicalCut,integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simpa only [canonicalTrace,Nat.cast_one,mul_one,hCoeff] using hMean
  refine ⟨hGI,hGN,?_ ,fun x => ?_⟩
  · rw [hGM,hMass]
    ring
  · obtain ⟨hS,hF⟩ := hGF x
    refine ⟨hS,hF.trans (elementary_periodization_eq hn canonicalCut canonicalTrace first ?_ ?_ ?_ x)⟩
    · exact oneRootGrid_trace_support.2.1
    · exact fun x hx => indicator_of_mem hx _
    · exact fun x hx => indicator_of_notMem hx _
theorem periodic_flux_eq_own_add_neighboring {z P : ℝ} (L : ℤ → ℝ)
    (hP : HasSum L P)
    (hLine : ∀ j : ℤ, j ≠ -1 → L j = bound*exterior (rayDistance z j)) :
    P = L (-1) + bound*neighboringExteriorLoad z := by
  have hT : (∑' j : ℤ, if j = -1 then 0 else L j) =
      bound*neighboringExteriorLoad z := by
    rw [neighboringExteriorLoad_eq_tsum_excluding,← tsum_mul_left]
    apply tsum_congr
    intro j
    by_cases hj : j = -1
    · simp only [if_pos hj,mul_zero]
    · simp only [if_neg hj,hLine j hj]
  rw [← hP.tsum_eq,hP.summable.tsum_eq_add_tsum_ite (-1),hT]
theorem grouped_residual_neg_of_integer_flux {m : ℕ} {z P : ℝ}
    (L : ℤ → ℝ) (hl : -(881 / 1000 : ℝ) ≤ z) (hr : z ≤ -contactRadius)
    (hP : HasSum L P)
    (hLine : ∀ j : ℤ, j ≠ -1 → L j = bound*exterior (rayDistance z j))
    (hWeld : P+L (-1) = 2*Real.cos z) :
    P + (∑ j ∈ Finset.range m, L j) - 2*Real.cos z < 0 := by
  have hSum : (∑ j ∈ Finset.range m, L j) =
      bound*(∑ j ∈ Finset.range m, exterior (rayDistance z j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact hLine j (by omega)
  rw [hSum]
  exact grouped_residual_neg_on_unassigned_overlap hl hr rfl
    (periodic_flux_eq_own_add_neighboring L hP hLine) hWeld
theorem group_eq_nominal_window {N n : ℕ} (hN : 0 < N) (k l : Fin N → ℤ)
    (hPos : ∀ i, k i < l i)
    (hAdj : ∀ (i : Fin N) (hi : i.val+1 < N), l i = k ⟨i.val+1,hi⟩)
    (hWrap : l ⟨N-1,Nat.sub_lt hN Nat.zero_lt_one⟩ = k ⟨0,hN⟩+(n : ℤ))
    (i : Fin N)
    (hWithin : Ico (k i) (l i) ⊆ Ico (k ⟨0,hN⟩) (k ⟨0,hN⟩+(n : ℤ)))
    (v : ℝ → ℝ) (y : ℝ) :
    group (owner hN k l hPos hAdj hWrap) v (k ⟨0,hN⟩) i y =
      ∑ j ∈ Finset.Ico (k i) (l i), v (y-(j : ℝ)*(2*π)) := by
  let first := k ⟨0,hN⟩
  let f := referenceIndex (n := n) first
  unfold group
  refine Finset.sum_nbij f ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Ico.mpr ((owner_eq_iff hN k l hPos hAdj hWrap j i).mp
      (Finset.mem_filter.mp hj).2)
  · exact (referenceIndex_injective first).injOn
  · intro z hz
    have hi : z ∈ Ico (k i) (l i) := Finset.mem_Ico.mp hz
    have hh := hWithin hi
    have h₀ : 0 ≤ z-first := sub_nonneg.mpr hh.1
    have hCast : ((z-first).toNat : ℤ) = z-first := Int.toNat_of_nonneg h₀
    have hzN : z < first+(n : ℤ) := hh.2
    have h₁ : (z-first).toNat < n := by
      exact Int.ofNat_lt.mp (by rw [hCast]; omega)
    let j : Fin n := ⟨(z-first).toNat,h₁⟩
    have hEq : f j = z := by unfold f referenceIndex j; rw [hCast]; omega
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hEq⟩
    apply (owner_eq_iff hN k l hPos hAdj hWrap j i).mpr
    exact (show referenceIndex first j = z from hEq).symm ▸ hi
  · intro j _
    rfl
theorem nominal_window_eq_centered (k l : ℤ) (m : ℕ) (hm : l = k+(m : ℤ))
    (v : ℝ → ℝ) (y : ℝ) :
    (∑ j ∈ Finset.Ico k l, v (y-(j : ℝ)*(2*π))) =
      ∑ j ∈ Finset.range m, v ((y-(k : ℝ)*(2*π))-(j : ℝ)*(2*π)) := by
  rw [Int.Ico_eq_finset_map,Finset.sum_map,show (l-k).toNat = m by omega]
  apply Finset.sum_congr rfl
  intro j _
  change v (y-((k+(j : ℤ) : ℤ) : ℝ)*(2*π)) = _
  congr 1
  push_cast
  ring
end Krzyz.Proofs.NominalReferenceGrouping
end Replay_NominalReferenceGrouping
noncomputable section Replay_ActualMixedPairing
namespace Krzyz.Proofs.ActualMixedPairing
open Set Filter MeasureTheory Complex AtomMotion BoundaryCapMap
open scoped Topology
theorem integrable_prod_of_outer_supported {w : ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    {J : Set ℝ} (hJ : MeasurableSet J) (ν : Measure ℝ) [SFinite ν]
    (hSupp : ∀ x ∉ J, w x = 0)
    (h : Integrable (fun p => w p.1*F p) ((volume.restrict J).prod ν)) :
    Integrable (fun p => w p.1*F p) (volume.prod ν) := by
  rw [Measure.restrict_prod_eq_prod_univ] at h
  have h' := (integrable_indicator_iff (hJ.prod (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)))).mpr h
  have he : (J ×ˢ (univ : Set ℝ)).indicator (fun p => w p.1*F p) =
      fun p => w p.1*F p := by
    funext p
    by_cases hp : p.1 ∈ J
    · rw [indicator_of_mem (show p ∈ J ×ˢ (univ : Set ℝ) from ⟨hp,mem_univ _⟩)]
    · rw [indicator_of_notMem (show p ∉ J ×ˢ (univ : Set ℝ) from fun h => hp h.1),
        hSupp _ hp,zero_mul]
  rw [he] at h'
  exact h'
theorem integrable_prod_chord_of_local_finite_cuts {κ : Type*} {q l r : ℝ}
    (hq : 0 < q) {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (S : Finset κ) (g : κ → ℝ → ℝ)
    (hSum : ∀ t ∈ Icc (l-Real.pi*q) (r+Real.pi*q), v t = ∑ j ∈ S, g j t)
    (hLine : ∀ j ∈ S, Integrable (fun p : ℝ × ℝ =>
      u p.1*((p.2^2)⁻¹*symmetricDeficit (g j) p.1 p.2))
      ((volume.restrict (Icc l r)).prod volume)) :
    Integrable (fun p : ℝ × ℝ =>
      u p.1*((normSq (site (p.2/q)-1))⁻¹*symmetricDeficit v p.1 p.2))
      ((volume.restrict (Icc l r)).prod
        (volume.restrict (Ioc (-(Real.pi*q)) (Real.pi*q)))) := by
  let J := Icc l r
  let K := Ioc (-(Real.pi*q)) (Real.pi*q)
  let μ := (volume.restrict J).prod (volume.restrict K)
  let F (j : κ) (p : ℝ × ℝ) :=
    u p.1*((p.2^2)⁻¹*symmetricDeficit (g j) p.1 p.2)
  let G (p : ℝ × ℝ) :=
    u p.1*((normSq (site (p.2/q)-1))⁻¹*symmetricDeficit v p.1 p.2)
  let c := 4/(Real.pi^2*q^2)
  have hcp : 0 < c := by unfold c; positivity
  have hF (j : κ) (hj : j ∈ S) : Integrable (F j) μ := by
    apply (hLine j hj).mono_measure
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hBound : Integrable (fun p => c⁻¹ * ∑ j ∈ S, F j p) μ :=
    (integrable_finsetSum S hF).const_mul _
  have hGδ : Measurable (fun p : ℝ × ℝ => symmetricDeficit v p.1 p.2) :=
    ((measurable_const.mul (hv.comp measurable_fst)).sub
      (hv.comp (measurable_fst.add measurable_snd))).sub
      (hv.comp (measurable_fst.sub measurable_snd))
  have hGK : Measurable (fun s : ℝ => (normSq (site (s/q)-1))⁻¹) := by
    apply Measurable.inv
    unfold site
    fun_prop
  have hG : Measurable G := (hu.comp measurable_fst).mul ((hGK.comp measurable_snd).mul hGδ)
  change Integrable G μ
  apply hBound.mono hG.aestronglyMeasurable
  have hae : ∀ᵐ p ∂μ, p ∈ J ×ˢ K := by
    dsimp [μ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioc)
  filter_upwards [hae] with p hp
  obtain ⟨hy,hs⟩ := hp
  have hA : 0 ≤ Real.pi*q := (mul_pos Real.pi_pos hq).le
  have hb : |p.2| ≤ Real.pi*q := abs_le.mpr ⟨hs.1.le,hs.2⟩
  have hw := centered_chord_lower hq hb
  have hδ : symmetricDeficit v p.1 p.2 =
      ∑ j ∈ S, symmetricDeficit (g j) p.1 p.2 := by
    simp only [symmetricDeficit,hSum _ (show p.1 ∈ _ from ⟨by linarith [hy.1,hA],by linarith [hy.2,hA]⟩),
      hSum _ (show p.1+p.2 ∈ _ from ⟨by linarith [hy.1,hs.1],by linarith [hy.2,hs.2]⟩),
      hSum _ (show p.1-p.2 ∈ _ from ⟨by linarith [hy.1,hs.2],by linarith [hy.2,hs.1]⟩),
      Finset.sum_sub_distrib,Finset.mul_sum]
  have hFin : (∑ j ∈ S, F j p) = u p.1*((p.2^2)⁻¹*symmetricDeficit v p.1 p.2) := by
    rw [hδ]
    simp only [F,Finset.mul_sum]
  rw [hFin]
  by_cases hs0 : p.2 = 0
  · simp [G,hs0,symmetricDeficit,site]
  have hL : 0 < c*p.2^2 := mul_pos hcp (sq_pos_of_ne_zero hs0)
  have hR : 0 < normSq (site (p.2/q)-1) := hL.trans_le hw
  simp only [G,norm_mul,norm_inv,Real.norm_of_nonneg hcp.le,Real.norm_of_nonneg hR.le,
    Real.norm_of_nonneg (sq_nonneg p.2)]
  have hinv := inv_anti₀ hL hw
  rw [mul_inv_rev] at hinv
  calc
    _ ≤ ‖u p.1‖ * (((p.2^2)⁻¹*c⁻¹)*‖symmetricDeficit v p.1 p.2‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring
theorem integrable_mul_weldedTraceOperator {u v w : ℝ → ℝ} {q : ℝ}
    (hP : Integrable (fun p : ℝ × ℝ =>
      w p.1*((normSq (site (p.2/q)-1))⁻¹*symmetricDeficit u p.1 p.2))
      (volume.prod (volume.restrict (Ioc (-(Real.pi*q)) (Real.pi*q)))))
    (hL : Integrable (fun p : ℝ × ℝ =>
      w p.1*((p.2^2)⁻¹*symmetricDeficit v p.1 p.2)) (volume.prod volume)) :
    Integrable (fun y : ℝ => w y*weldedTraceOperator q u v y) := by
  have hP' := hP.integral_prod_left
  have hL' := hL.integral_prod_left
  refine ((hP'.const_mul (2*Real.pi*q^2)⁻¹).add
    (hL'.const_mul (2*Real.pi)⁻¹)).congr (Eventually.of_forall ?_)
  intro y
  have h₁ : (∫ s, w y*((normSq (site (s/q)-1))⁻¹*symmetricDeficit u y s)
      ∂(volume.restrict (Ioc (-(Real.pi*q)) (Real.pi*q)))) =
      w y*(∫ s in Ioc (-(Real.pi*q)) (Real.pi*q),
        symmetricDeficit u y s/normSq (site (s/q)-1)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    ring
  have h₂ : (∫ s : ℝ, w y*((s^2)⁻¹*symmetricDeficit v y s)) =
      w y*(∫ s : ℝ, symmetricDeficit v y s/s^2) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    ring
  simp only [Pi.add_apply,weldedTraceOperator]
  rw [h₁,h₂]
  ring
theorem exists_finite_groupedPeriodization_on_Icc {ι : Type*} [Fintype ι]
    {T C : ℝ} (hT : 0 < T) (g : ι → ℝ → ℝ)
    (hSupp : ∀ i t, C < |t| → g i t = 0) (l r : ℝ) :
    ∃ S : Finset (ι × ℤ), ∀ x ∈ Icc l r,
      WeldedPeriodizedPairing.groupedPeriodization T g x =
        ∑ j ∈ S, g j.1 (x+j.2*T) := by
  classical
  let B := max |l| |r|
  let N : ℤ := ⌈(C+B)/T⌉
  let J := Finset.Icc (-N) N
  refine ⟨Finset.univ ×ˢ J,?_⟩
  intro x hx
  have hBx : |x| ≤ B := abs_le.mpr
    ⟨((neg_le_neg (le_max_left |l| |r|)).trans (neg_abs_le l)).trans hx.1,
      hx.2.trans ((le_abs_self r).trans (le_max_right _ _))⟩
  have hzero (i : ι) (j : ℤ) (hj : j ∉ J) : g i (x+j*T) = 0 := by
    apply hSupp
    by_contra! h
    have htri := abs_sub_le (x+j*T) 0 x
    rw [show x+j*T-x = j*T by ring,abs_mul,abs_of_pos hT,sub_zero,zero_sub,abs_neg] at htri
    have hmul : |(j:ℝ)| *T ≤ C+B := htri.trans (add_le_add h hBx)
    have hAbs : |(j:ℝ)| ≤ (N:ℝ) :=
      ((le_div_iff₀ hT).mpr hmul).trans (Int.le_ceil _)
    obtain ⟨hL,hR⟩ := abs_le.mp hAbs
    exact hj (Finset.mem_Icc.mpr ⟨by exact_mod_cast hL,by exact_mod_cast hR⟩)
  unfold WeldedPeriodizedPairing.groupedPeriodization
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  exact tsum_eq_sum (s := J) (hzero i)
theorem welded_mixed_inputs_of_kernel_products {ι : Type*} [Fintype ι]
    {q a : ℝ} (hq : 0 < q)
    (u v : ι → ℝ → ℝ) (U V : ℝ → ℝ)
    (hUp : Function.Periodic U (2*Real.pi*q)) (hVp : Function.Periodic V (2*Real.pi*q))
    (hUm : Measurable U) (hVm : Measurable V) {M N : ℝ}
    (hU : ∀ y, ‖U y‖ ≤ M) (hV : ∀ y, ‖V y‖ ≤ N)
    (hu : ∀ i, Integrable (u i)) (hv : ∀ i, Integrable (v i))
    (hum : ∀ i, Measurable (u i)) (hvm : ∀ i, Measurable (v i))
    {m n : ℝ} (hub : ∀ i y, ‖u i y‖ ≤ m) (hvb : ∀ i y, ‖v i y‖ ≤ n)
    (hUSum : ∀ y i, Summable (fun j : ℤ => u i (y+j*(2*Real.pi*q))))
    (hVSum : ∀ y i, Summable (fun j : ℤ => v i (y+j*(2*Real.pi*q))))
    (hUFold : ∀ y, WeldedPeriodizedPairing.groupedPeriodization (2*Real.pi*q) u y = U y)
    (hVFold : ∀ y, WeldedPeriodizedPairing.groupedPeriodization (2*Real.pi*q) v y = V y) :
    let K := fun s : ℝ => (normSq (site (s/q)-1))⁻¹
    let ν := volume.restrict (Ioc (-(Real.pi*q)) (Real.pi*q))
    let μ := volume.restrict (Ioc a (a+2*Real.pi*q))
    (∀ i, Integrable (fun p : ℝ × ℝ => u i p.1*(K p.2*symmetricDeficit V p.1 p.2))
      (volume.prod ν)) →
    (∀ i, Integrable (fun p : ℝ × ℝ => v i p.1*(K p.2*symmetricDeficit U p.1 p.2))
      (volume.prod ν)) →
    Integrable (fun p : ℝ × ℝ => U p.1*(K p.2*symmetricDeficit V p.1 p.2)) (μ.prod ν) →
    Integrable (fun p : ℝ × ℝ => V p.1*(K p.2*symmetricDeficit U p.1 p.2)) (μ.prod ν) →
    (∀ i, Integrable (fun p : ℝ × ℝ => u i p.1*((p.2^2)⁻¹*symmetricDeficit (v i) p.1 p.2))
      (volume.prod volume)) →
    (∀ i, Integrable (fun p : ℝ × ℝ => v i p.1*((p.2^2)⁻¹*symmetricDeficit (u i) p.1 p.2))
      (volume.prod volume)) →
    (∀ i, Integrable (fun y => u i y*weldedTraceOperator q V (v i) y)) ∧
    (∀ i, Integrable (fun y => v i y*weldedTraceOperator q U (u i) y)) ∧
    (∑ i, ∫ y, u i y*weldedTraceOperator q V (v i) y) =
      ∑ i, ∫ y, v i y*weldedTraceOperator q U (u i) y := by
  dsimp only
  intro hUP hVP hPV hPU hUL hVL
  refine ⟨fun i => integrable_mul_weldedTraceOperator (hUP i) (hUL i),
    fun i => integrable_mul_weldedTraceOperator (hVP i) (hVL i),?_⟩
  let K := fun s : ℝ => (normSq (site (s/q)-1))⁻¹
  let ν := volume.restrict (Ioc (-(Real.pi*q)) (Real.pi*q))
  let P (f : ℝ → ℝ) (y : ℝ) := (2*Real.pi*q^2)⁻¹ * ∫ s, K s*symmetricDeficit f y s ∂ν
  let B (f : ℝ → ℝ) (y : ℝ) := (2*Real.pi)⁻¹ * ∫ s : ℝ, (s^2)⁻¹*symmetricDeficit f y s
  have hpi (f g : ℝ → ℝ) (y : ℝ) : weldedTraceOperator q f g y = P f y+B g y := by
    simp only [weldedTraceOperator,P,B,K,ν,div_eq_mul_inv,mul_comm
      (symmetricDeficit f y _) _,mul_comm (symmetricDeficit g y _) _]
  have hscale {w : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {η : Measure ℝ} [SFinite η]
      (h : Integrable (fun p => w p.1*F p) (volume.prod η)) (c : ℝ) :
      Integrable (fun y => w y*(c*∫ s, F (y,s) ∂η)) := by
    refine (h.integral_prod_left.const_mul c).congr (Eventually.of_forall ?_)
    intro y
    change c*(∫ s, w y*F (y,s) ∂η) = w y*(c*∫ s, F (y,s) ∂η)
    rw [integral_const_mul]
    ring
  have hPP := WeldedPeriodizedPairing.sum_integral_mul_periodicKernel_comm
    (show 0 < 2*Real.pi*q by positivity) a u v hUp hVp hUm hVm hU hV
    (Eventually.of_forall hUSum) (Eventually.of_forall hVSum)
    (Eventually.of_forall hUFold) (Eventually.of_forall hVFold)
    (fun i => by simpa only [integral_const_mul,one_mul] using hscale (hUP i) 1)
    (fun i => by simpa only [integral_const_mul,one_mul] using hscale (hVP i) 1) hPV hPU
  have hScaleEq (w G : ℝ → ℝ) (c : ℝ) :
      (∫ y, w y*(c*G y)) = c*(∫ y, w y*G y) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring
  have hPeriod : (∑ i, ∫ y, u i y*P V y) = ∑ i, ∫ y, v i y*P U y := by
    simp_rw [P,hScaleEq,← Finset.mul_sum]
    exact congrArg ((2*Real.pi*q^2)⁻¹ * ·) hPP
  have hLine (i : ι) : (∫ y, u i y*B (v i) y) = ∫ y, v i y*B (u i) y := by
    have h := WeldedKernelPairing.integral_mul_lineKernel_comm (hu i) (hv i) (hum i) (hvm i)
      (K := fun s : ℝ => (s^2)⁻¹) (ν := (volume : Measure ℝ))
      (hub i) (hvb i) (hUL i) (hVL i)
    simp_rw [B,hScaleEq]
    exact congrArg ((2*Real.pi)⁻¹ * ·) h
  simp_rw [hpi]
  exact WeldedPeriodizedPairing.mixed_pairing_symmetry_of_components u v
    (P U) (P V) (fun i => B (u i)) (fun i => B (v i))
    (fun i => hscale (hUP i) _) (fun i => hscale (hUL i) _)
    (fun i => hscale (hVP i) _) (fun i => hscale (hVL i) _) hPeriod hLine
theorem integrable_prod_line_translated_cut {w g : ℝ → ℝ} {l r c : ℝ}
    (h : Integrable (fun p : ℝ × ℝ =>
      w (p.1-c)*((p.2^2)⁻¹*symmetricDeficit g p.1 p.2))
      ((volume.restrict (Icc (l+c) (r+c))).prod volume)) :
    Integrable (fun p : ℝ × ℝ =>
      w p.1*((p.2^2)⁻¹*symmetricDeficit (fun x => g (x+c)) p.1 p.2))
      ((volume.restrict (Icc l r)).prod volume) := by
  have hpre : (fun x : ℝ => x+c) ⁻¹' Icc (l+c) (r+c) = Icc l r := by
    ext x
    simp only [mem_preimage,mem_Icc,add_le_add_iff_right]
  have hshift := (measurePreserving_add_right (volume : Measure ℝ) c).restrict_preimage
    (measurableSet_Icc (a := l+c) (b := r+c))
  rw [hpre] at hshift
  have hmap := hshift.prod (MeasurePreserving.id (volume : Measure ℝ))
  refine (hmap.integrable_comp_of_integrable h).congr (Eventually.of_forall ?_)
  intro p
  change w (p.1+c-c)*((p.2^2)⁻¹*symmetricDeficit g (p.1+c) p.2) =
    w p.1*((p.2^2)⁻¹*symmetricDeficit (fun x => g (x+c)) p.1 p.2)
  simp only [symmetricDeficit,add_sub_cancel_right]
  rw [show p.1+p.2+c = p.1+c+p.2 by ring,
    show p.1-p.2+c = p.1+c-p.2 by ring]
theorem integrable_prod_line_finsetSum {κ : Type*} (S : Finset κ)
    {u : ℝ → ℝ} (g : κ → ℝ → ℝ) {μ : Measure ℝ}
    (h : ∀ j ∈ S, Integrable (fun p : ℝ × ℝ =>
      u p.1*((p.2^2)⁻¹*symmetricDeficit (g j) p.1 p.2)) (μ.prod volume)) :
    Integrable (fun p : ℝ × ℝ =>
      u p.1*((p.2^2)⁻¹*symmetricDeficit (fun x => ∑ j ∈ S, g j x) p.1 p.2))
      (μ.prod volume) := by
  refine (integrable_finsetSum S h).congr (Eventually.of_forall ?_)
  intro p
  simp only [symmetricDeficit]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]
theorem integrable_prod_chord_groupedPeriodization {ι : Type*} [Fintype ι]
    {q l r C : ℝ} (hq : 0 < q) (g : ι → ℝ → ℝ) {u v : ℝ → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hSupp : ∀ i t, C < |t| → g i t = 0)
    (hFold : ∀ t, WeldedPeriodizedPairing.groupedPeriodization (2*Real.pi*q) g t = v t)
    (hLine : ∀ (i : ι) (j : ℤ), Integrable (fun p : ℝ × ℝ =>
      u p.1*((p.2^2)⁻¹*symmetricDeficit (fun t => g i (t+j*(2*Real.pi*q))) p.1 p.2))
      ((volume.restrict (Icc l r)).prod volume)) :
    Integrable (fun p : ℝ × ℝ =>
      u p.1*((normSq (site (p.2/q)-1))⁻¹*symmetricDeficit v p.1 p.2))
      ((volume.restrict (Icc l r)).prod
        (volume.restrict (Ioc (-(Real.pi*q)) (Real.pi*q)))) := by
  obtain ⟨S,hS⟩ := exists_finite_groupedPeriodization_on_Icc
    (show 0 < 2*Real.pi*q by positivity) g hSupp (l-Real.pi*q) (r+Real.pi*q)
  apply integrable_prod_chord_of_local_finite_cuts hq hu hv S
    (fun j t => g j.1 (t+j.2*(2*Real.pi*q)))
  · intro t ht
    rw [← hFold t,hS t ht]
  · intro j _
    exact hLine j.1 j.2
theorem integrable_prod_line_nominal_reference_group {N n : ℕ}
    (own : Fin n → Fin N) (first : ℤ) (i : Fin N) (c : ℝ)
    {w : ℝ → ℝ} {l r U : ℝ} (hlr : l ≤ r)
    (hw : Measurable w) (hU : ∀ y, |w y| ≤ U) :
    Integrable (fun p : ℝ × ℝ =>
      w p.1*((p.2^2)⁻¹*symmetricDeficit
        (fun t => NominalReferenceGrouping.group own NominalReferenceGrouping.canonicalCut first i (t+c))
        p.1 p.2)) ((volume.restrict (Icc l r)).prod volume) := by
  classical
  unfold NominalReferenceGrouping.group
  apply integrable_prod_line_finsetSum
  intro j _
  let d := c-(NominalReferenceGrouping.referenceIndex first j : ℝ)*(2*Real.pi)
  have hcut : NominalReferenceGrouping.canonicalCut =
      fun t => if t ∈ Icc (Real.pi/2-1) (3*Real.pi/2+1)
        then ReferenceCapTraces.canonicalAdjoint t else 0 := by
    rw [NominalReferenceGrouping.canonicalCut_eq_seam]
    funext t
    simp only [BoundaryVariation.seamVariationTrace,Nat.cast_one,one_mul,
      ReferenceCapTraces.oneRootGrid_physical_endpoints.1,
      ReferenceCapTraces.oneRootGrid_physical_endpoints.2,ReferenceCapTraces.canonicalAdjoint]
  have h := integrable_prod_line_translated_cut (c := d) (w := w)
    (g := NominalReferenceGrouping.canonicalCut) (l := l) (r := r) (by
      rw [hcut]
      exact ReferenceCapTraces.integrable_prod_line_canonicalAdjointCut
        (add_le_add hlr (le_refl d)) (hw.comp (measurable_id.sub measurable_const))
        (fun y => hU (y-d)))
  have he : (fun t => NominalReferenceGrouping.elementaryAt
      NominalReferenceGrouping.canonicalCut first j (t+c)) =
      fun t => NominalReferenceGrouping.canonicalCut (t+d) := by
    funext t
    unfold NominalReferenceGrouping.elementaryAt d
    congr 1
    ring
  rwa [he]
theorem integrable_prod_line_actualRadialCut_translate
    {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} {p : Shape ι} {i : ι} {L R c : ℝ}
    (S : ActualSourceCapChart.Signs n p i L R c) (hn : 0 < n)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ j, 0 < p.2 j) (hs : Function.Injective fun j => site (p.1 j))
    (d : ℝ) {w : ℝ → ℝ} {l r U : ℝ} (hlr : l ≤ r) (hw : Measurable w)
    (hU : ∀ y, |w y| ≤ U) :
    let A := fun t => (n:ℝ)*BoundaryClosed.boundaryAngle (n:ℝ) p t
    let f := BoundaryTrace.scaledTrace (Nat.cast_pos.mpr hn) p hp
    let g := fun t => if t ∈ Icc (A L) (A R) then f t else 0
    Integrable (fun z : ℝ × ℝ =>
      w z.1*((z.2^2)⁻¹*symmetricDeficit (fun t => g (t+d)) z.1 z.2))
      ((volume.restrict (Icc l r)).prod volume) := by
  dsimp only
  let A := fun t => (n:ℝ)*BoundaryClosed.boundaryAngle (n:ℝ) p t
  let f := BoundaryTrace.scaledTrace (Nat.cast_pos.mpr hn) p hp
  let g := fun t => if t ∈ Icc (A L) (A R) then f t else 0
  apply integrable_prod_line_translated_cut (g := g) (w := w) (l := l) (r := r) (c := d)
  exact S.integrable_prod_line_actualRadialCut hn hMax hp hs
    (u := fun y => w (y-d)) (l := l+d) (r := r+d) (U := U)
    (add_le_add hlr (le_refl d)) (hw.comp (measurable_id.sub measurable_const))
    (fun t => hU (t-d))
theorem welded_mixed_inputs_of_cut_families {ι : Type*} [Fintype ι]
    {q a : ℝ} (hq : 0 < q)
    (u v : ι → ℝ → ℝ) (U V : ℝ → ℝ)
    (hUp : Function.Periodic U (2*Real.pi*q)) (hVp : Function.Periodic V (2*Real.pi*q))
    (hUm : Measurable U) (hVm : Measurable V) {M N : ℝ}
    (hU : ∀ y, ‖U y‖ ≤ M) (hV : ∀ y, ‖V y‖ ≤ N)
    (hu : ∀ i, Integrable (u i)) (hv : ∀ i, Integrable (v i))
    (hum : ∀ i, Measurable (u i)) (hvm : ∀ i, Measurable (v i))
    {m n C : ℝ} (hub : ∀ i y, ‖u i y‖ ≤ m) (hvb : ∀ i y, ‖v i y‖ ≤ n)
    (hC : 0 ≤ C)
    (hsu : ∀ i y, C < |y| → u i y = 0)
    (hsv : ∀ i y, C < |y| → v i y = 0)
    (hUFold : ∀ y, WeldedPeriodizedPairing.groupedPeriodization (2*Real.pi*q) u y = U y)
    (hVFold : ∀ y, WeldedPeriodizedPairing.groupedPeriodization (2*Real.pi*q) v y = V y)
    (hLineU : ∀ i d (w : ℝ → ℝ) l r, l ≤ r → Measurable w →
      (∃ A, ∀ y, |w y| ≤ A) →
      Integrable (fun p : ℝ × ℝ =>
        w p.1*((p.2^2)⁻¹*symmetricDeficit (fun t => u i (t+d)) p.1 p.2))
        ((volume.restrict (Icc l r)).prod volume))
    (hLineV : ∀ i d (w : ℝ → ℝ) l r, l ≤ r → Measurable w →
      (∃ A, ∀ y, |w y| ≤ A) →
      Integrable (fun p : ℝ × ℝ =>
        w p.1*((p.2^2)⁻¹*symmetricDeficit (fun t => v i (t+d)) p.1 p.2))
        ((volume.restrict (Icc l r)).prod volume)) :
    (∀ i, Integrable (fun y => u i y*weldedTraceOperator q V (v i) y)) ∧
    (∀ i, Integrable (fun y => v i y*weldedTraceOperator q U (u i) y)) ∧
    (∑ i, ∫ y, u i y*weldedTraceOperator q V (v i) y) =
      ∑ i, ∫ y, v i y*weldedTraceOperator q U (u i) y := by
  have hT : 0 < 2*Real.pi*q := by positivity
  have hC' : -C ≤ C := by linarith
  have huSupp (i : ι) (y : ℝ) (hy : y ∉ Icc (-C) C) : u i y = 0 :=
    hsu i y (lt_of_not_ge fun h => hy (abs_le.mp h))
  have hvSupp (i : ι) (y : ℝ) (hy : y ∉ Icc (-C) C) : v i y = 0 :=
    hsv i y (lt_of_not_ge fun h => hy (abs_le.mp h))
  have huB (i : ι) : ∃ B, ∀ y, |u i y| ≤ B :=
    ⟨m,fun y => by simpa only [Real.norm_eq_abs] using hub i y⟩
  have hvB (i : ι) : ∃ B, ∀ y, |v i y| ≤ B :=
    ⟨n,fun y => by simpa only [Real.norm_eq_abs] using hvb i y⟩
  have hUB : ∃ B, ∀ y, |U y| ≤ B := ⟨M,fun y => by simpa only [Real.norm_eq_abs] using hU y⟩
  have hVB : ∃ B, ∀ y, |V y| ≤ B := ⟨N,fun y => by simpa only [Real.norm_eq_abs] using hV y⟩
  apply welded_mixed_inputs_of_kernel_products (a := a) hq u v U V hUp hVp hUm hVm
    hU hV hu hv hum hvm hub hvb
    (fun y i => WeldedPeriodizedPairing.summable_period_shifts_of_bounded_support
      hT (hsu i) y)
    (fun y i => WeldedPeriodizedPairing.summable_period_shifts_of_bounded_support
      hT (hsv i) y) hUFold hVFold
  · intro i
    apply integrable_prod_of_outer_supported measurableSet_Icc _ (huSupp i)
    exact integrable_prod_chord_groupedPeriodization hq v (hum i) hVm hsv hVFold
      (fun j k => hLineV j _ (u i) (-C) C hC' (hum i) (huB i))
  · intro i
    apply integrable_prod_of_outer_supported measurableSet_Icc _ (hvSupp i)
    exact integrable_prod_chord_groupedPeriodization hq u (hvm i) hUm hsu hUFold
      (fun j k => hLineU j _ (v i) (-C) C hC' (hvm i) (hvB i))
  · apply Integrable.mono_measure (ν := (volume.restrict (Icc a (a+2*Real.pi*q))).prod _)
    · exact integrable_prod_chord_groupedPeriodization hq v hUm hVm hsv hVFold
        (fun j k => hLineV j _ U a (a+2*Real.pi*q) (by linarith) hUm hUB)
    · exact Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl
  · apply Integrable.mono_measure (ν := (volume.restrict (Icc a (a+2*Real.pi*q))).prod _)
    · exact integrable_prod_chord_groupedPeriodization hq u hVm hUm hsu hUFold
        (fun j k => hLineU j _ V a (a+2*Real.pi*q) (by linarith) hVm hVB)
    · exact Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl
  · intro i
    apply integrable_prod_of_outer_supported measurableSet_Icc _ (huSupp i)
    simpa only [add_zero] using hLineV i 0 (u i) (-C) C hC' (hum i) (huB i)
  · intro i
    apply integrable_prod_of_outer_supported measurableSet_Icc _ (hvSupp i)
    simpa only [add_zero] using hLineU i 0 (v i) (-C) C hC' (hvm i) (hvB i)
theorem groupedPeriodization_actual_radial {ι : Type*} [Fintype ι] [Nonempty ι]
    {T a : ℝ} (hT : 0 < T) {L R : ι → ℝ} {U : ℝ → ℝ}
    (hPer : Function.Periodic U T)
    (hInside : ∀ i, Ioo (L i) (R i) ⊆ Ico a (a+T))
    (hDisj : Pairwise fun i j => Disjoint (Ioo (L i) (R i)) (Ioo (L j) (R j)))
    (hZero : ∀ t ∈ Ico a (a+T), (∀ i, t ∉ Ioo (L i) (R i)) → U t = 0) (y : ℝ) :
    WeldedPeriodizedPairing.groupedPeriodization T
      (fun i => BoundaryCapSupportPeriodization.shiftedCut T U L R (i,0)) y = U y := by
  classical
  let g := BoundaryCapSupportPeriodization.shiftedCut T U L R
  have hShift (i : ι) (k : ℤ) : g (i,0) (y+k*T) = g (i,k) y := by
    simp [g,BoundaryCapSupportPeriodization.shiftedCut]
  obtain ⟨k,hk,_⟩ := existsUnique_add_zsmul_mem_Ico hT y a
  have hy : y+k*T ∈ Ico a (a+T) := by simpa only [zsmul_eq_mul] using hk
  unfold WeldedPeriodizedPairing.groupedPeriodization
  change (∑ i, ∑' j : ℤ, g (i,0) (y+j*T)) = U y
  simp_rw [hShift]
  by_cases h0 : U y = 0
  · have hz (i : ι) (j : ℤ) : g (i,j) y = 0 := by
      dsimp [g,BoundaryCapSupportPeriodization.shiftedCut]
      rw [hPer.int_mul j y,h0]
      split <;> rfl
    simp [hz,h0]
  have hIn : ∃ i, y+k*T ∈ Ioo (L i) (R i) := by
    by_contra! h
    exact h0 ((hPer.int_mul k y).symm.trans (hZero _ hy h))
  obtain ⟨i,hi⟩ := hIn
  have hz (j : ι) (l : ℤ) (hne : (j,l) ≠ (i,k)) : g (j,l) y = 0 := by
    apply if_neg
    intro he
    exact hne (BoundaryCapSupportPeriodization.shifted_membership_unique hT hInside hDisj he hi)
  rw [Finset.sum_eq_single i]
  · rw [tsum_eq_single k (fun l hl => hz i l (fun he => hl (congrArg Prod.snd he)))]
    change (if y+k*T ∈ Ioo (L i) (R i) then U (y+k*T) else 0) = U y
    rw [if_pos hi,hPer.int_mul k y]
  · intro j _ hj
    simp [fun l => hz j l (fun he => hj (congrArg Prod.fst he))]
  · simp
theorem actual_nominal_welded_mixed_inputs {ι : Type*} [Fintype ι] [Nonempty ι]
    {n N : ℕ} (hn : 0 < n) (p : Shape ι) (ordered : Fin N ≃ ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun j => site (p.1 j))
    {cut : ℝ} {L R c : ι → ℝ}
    (hSigns : ∀ i, ActualSourceCapChart.Signs n p i (L i) (R i) (c i))
    (hInside : let A := fun t => (n:ℝ)*BoundaryClosed.boundaryAngle (n:ℝ) p t
      ∀ i, Ioo (A (L i)) (A (R i)) ⊆ Ico (A cut) (A cut+2*Real.pi*(n:ℝ)))
    (hDisj : let A := fun t => (n:ℝ)*BoundaryClosed.boundaryAngle (n:ℝ) p t
      Pairwise fun i j => Disjoint (Ioo (A (L i)) (A (R i))) (Ioo (A (L j)) (A (R j))))
    (hZero : let A := fun t => (n:ℝ)*BoundaryClosed.boundaryAngle (n:ℝ) p t
      ∀ y ∈ Ico (A cut) (A cut+2*Real.pi*(n:ℝ)), (∀ i, y ∉ Ioo (A (L i)) (A (R i))) →
        BoundaryTrace.scaledTrace (Nat.cast_pos.mpr hn) p hp y = 0)
    (own : Fin n → Fin N) (first : ℤ)
    (hNeg : ∀ y, NominalReferenceGrouping.canonicalTrace y ≤ 0) :
    let q := (n:ℝ)
    let T := 2*Real.pi*q
    let A := fun t => q*BoundaryClosed.boundaryAngle q p t
    let U := BoundaryTrace.scaledTrace (Nat.cast_pos.mpr hn) p hp
    let u := fun i => BoundaryCapSupportPeriodization.shiftedCut T U (A ∘ L) (A ∘ R) (i,0)
    let V := NominalReferenceGrouping.canonicalTrace
    let v := fun i => NominalReferenceGrouping.group own NominalReferenceGrouping.canonicalCut
      first (ordered.symm i)
    (∀ i, Integrable (fun y => u i y*weldedTraceOperator q V (v i) y)) ∧
    (∀ i, Integrable (fun y => v i y*weldedTraceOperator q U (u i) y)) ∧
    (∑ i, ∫ y, u i y*weldedTraceOperator q V (v i) y) =
      ∑ i, ∫ y, v i y*weldedTraceOperator q U (u i) y := by
  dsimp only
  let q := (n:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr hn
  let T := 2*Real.pi*q
  have hT : 0 < T := by unfold T; positivity
  let A := fun t => q*BoundaryClosed.boundaryAngle q p t
  let U := BoundaryTrace.scaledTrace hq p hp
  let u := fun i => BoundaryCapSupportPeriodization.shiftedCut T U (A ∘ L) (A ∘ R) (i,0)
  let V := NominalReferenceGrouping.canonicalTrace
  let v := fun i => NominalReferenceGrouping.group own NominalReferenceGrouping.canonicalCut
    first (ordered.symm i)
  have hUc := BoundaryTrace.continuous_scaledTrace hq p hp
  have hUp := BoundaryTrace.periodic_scaledTrace hq p hp
  have hVc : Continuous V := BoundaryVariation.continuous_variationTrace 1 Nat.one_pos
    BoundaryCoefficient.oneRootGrid (fun _ => zero_lt_one)
  have hVp : Function.Periodic V T := by
    have h := BoundaryVariation.periodic_variationTrace 1 Nat.one_pos
      BoundaryCoefficient.oneRootGrid (fun _ => zero_lt_one)
    simpa only [Nat.cast_one,mul_one,one_mul,T,q,mul_comm (2*Real.pi),V] using h.nat_mul n
  obtain ⟨MU,hMU⟩ := (hUp.isBounded_of_continuous hT.ne' hUc).exists_norm_le
  obtain ⟨MV,hMV⟩ := (hVp.isBounded_of_continuous hT.ne' hVc).exists_norm_le
  have hUb (y : ℝ) : ‖U y‖ ≤ MU := hMU _ (mem_range_self y)
  have hVb (y : ℝ) : ‖V y‖ ≤ MV := hMV _ (mem_range_self y)
  have hU0 : 0 ≤ MU := (norm_nonneg _).trans (hUb 0)
  have huEq (i : ι) : u i = (Ioo (A (L i)) (A (R i))).indicator U := by
    funext y
    simp [u,BoundaryCapSupportPeriodization.shiftedCut,indicator]
  have huM (i : ι) : Measurable (u i) := by
    rw [huEq]
    exact hUc.measurable.indicator measurableSet_Ioo
  have huI (i : ι) : Integrable (u i) := by
    rw [huEq]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr
      ((hUc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
  have hub (i : ι) (y : ℝ) : ‖u i y‖ ≤ MU := by
    rw [huEq]
    by_cases hy : y ∈ Ioo (A (L i)) (A (R i))
    · simpa only [indicator_of_mem hy] using hUb y
    · simpa only [indicator_of_notMem hy,norm_zero] using hU0
  obtain ⟨hVI,_,_,hVF⟩ :=
    NominalReferenceGrouping.canonical_group_periodization_and_mass hn own first hNeg
  have hvI (i : ι) : Integrable (v i) := hVI (ordered.symm i)
  have hcutM : Measurable NominalReferenceGrouping.canonicalCut :=
    hVc.measurable.indicator measurableSet_Ico
  have hvM (i : ι) : Measurable (v i) := by
    classical
    unfold v NominalReferenceGrouping.group
    exact Finset.measurable_sum _ (fun j _ =>
      hcutM.comp (measurable_id.sub measurable_const))
  have hUFold : ∀ y, WeldedPeriodizedPairing.groupedPeriodization T u y = U y :=
    groupedPeriodization_actual_radial hT hUp hInside hDisj hZero
  have hVFold (y : ℝ) : WeldedPeriodizedPairing.groupedPeriodization T v y = V y := by
    let L (j : Fin N) := ∑' k : ℤ,
      NominalReferenceGrouping.group own NominalReferenceGrouping.canonicalCut first j (y+k*T)
    change (∑ i, L (ordered.symm i)) = V y
    exact (ordered.symm.sum_comp L).trans (hVF y).2
  have hV0 : 0 ≤ MV := (norm_nonneg _).trans (hVb 0)
  have hcutB (y : ℝ) : ‖NominalReferenceGrouping.canonicalCut y‖ ≤ MV := by
    unfold NominalReferenceGrouping.canonicalCut
    by_cases hy : y ∈ Ico 0 (2*Real.pi)
    · simpa only [indicator_of_mem hy] using hVb y
    · simpa only [indicator_of_notMem hy,norm_zero] using hV0
  let shift (j : Fin n) := (NominalReferenceGrouping.referenceIndex first j : ℝ)*(2*Real.pi)
  let D := 2*Real.pi + ∑ j : Fin n, |shift j|
  have hRefSupp (i : Fin N) (y : ℝ) (hy : D < |y|) :
      NominalReferenceGrouping.group own NominalReferenceGrouping.canonicalCut first i y = 0 := by
    classical
    unfold NominalReferenceGrouping.group
    apply Finset.sum_eq_zero
    intro j _
    have hsingle : |shift j| ≤ ∑ k : Fin n, |shift k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (shift k)) (Finset.mem_univ j)
    have hFar : 2*Real.pi < |y-shift j| := by
      have htri := abs_sub_le y (shift j) 0
      simp only [sub_zero] at htri
      unfold D at hy
      linarith
    unfold NominalReferenceGrouping.elementaryAt
    change NominalReferenceGrouping.canonicalCut (y-shift j) = 0
    apply indicator_of_notMem
    intro him
    rw [abs_of_nonneg him.1] at hFar
    exact (not_lt_of_ge him.2.le) hFar
  have hRefBound (i : Fin N) (y : ℝ) :
      ‖NominalReferenceGrouping.group own NominalReferenceGrouping.canonicalCut first i y‖ ≤
        (n:ℝ)*MV := by
    classical
    unfold NominalReferenceGrouping.group
    calc
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => own j = i),
          ‖NominalReferenceGrouping.elementaryAt NominalReferenceGrouping.canonicalCut first j y‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => own j = i), MV :=
        Finset.sum_le_sum fun j _ => hcutB _
      _ ≤ ∑ _j : Fin n, MV := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => hV0)
      _ = _ := by simp [nsmul_eq_mul]
  let C := max (max |A cut| |A cut+T|) (max 0 D)
  have hC : 0 ≤ C := (le_max_left 0 D).trans (le_max_right _ _)
  have hsu (i : ι) (y : ℝ) (hy : C < |y|) : u i y = 0 := by
    rw [huEq]
    apply indicator_of_notMem
    intro hy'
    have hmem := hInside i hy'
    have hAbs : |y| ≤ max |A cut| |A cut+T| := abs_le.mpr
      ⟨((neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)).trans hmem.1,
        hmem.2.le.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    exact hy.not_ge (hAbs.trans (le_max_left _ _))
  have hsv (i : ι) (y : ℝ) (hy : C < |y|) : v i y = 0 :=
    hRefSupp (ordered.symm i) y (((le_max_right 0 D).trans (le_max_right _ _)).trans_lt hy)
  apply welded_mixed_inputs_of_cut_families (a := A cut) hq u v U V hUp hVp
    hUc.measurable hVc.measurable hUb hVb huI hvI huM hvM hub
    (fun i => hRefBound (ordered.symm i)) hC hsu hsv hUFold hVFold
  · intro i d w l r hlr hw hBound
    obtain ⟨Z,hZ⟩ := hBound
    have hEnd (j : ι) : U (A (L j)) = 0 ∧ U (A (R j)) = 0 := by
      obtain ⟨_,hL,hR⟩ := (hSigns j).radii hn.ne' hp
      constructor
      · change BoundaryTrace.scaledTrace hq p hp (q*BoundaryClosed.boundaryAngle q p (L j)) = 0
        rw [BoundaryTrace.scaledTrace_at_boundaryAngle,hL,mul_zero]
      · change BoundaryTrace.scaledTrace hq p hp (q*BoundaryClosed.boundaryAngle q p (R j)) = 0
        rw [BoundaryTrace.scaledTrace_at_boundaryAngle,hR,mul_zero]
    have he (t : ℝ) : u i (t+d) = if t+d ∈ Icc (A (L i)) (A (R i)) then U (t+d) else 0 := by
      have h := BoundaryCapSupportPeriodization.shiftedCut_eq_closed_of_endpoints_zero
        (T := T) (u := U) (L := A ∘ L) (R := A ∘ R)
        (fun j => (hEnd j).1) (fun j => (hEnd j).2) (i,0) (t+d)
      simpa [u] using h
    simpa only [he] using integrable_prod_line_actualRadialCut_translate
      (hSigns i) hn hMax hp hSite d hlr hw hZ
  · intro i d w l r hlr hw hBound
    obtain ⟨Z,hZ⟩ := hBound
    exact integrable_prod_line_nominal_reference_group own first (ordered.symm i) d hlr hw hZ
end Krzyz.Proofs.ActualMixedPairing
end Replay_ActualMixedPairing
