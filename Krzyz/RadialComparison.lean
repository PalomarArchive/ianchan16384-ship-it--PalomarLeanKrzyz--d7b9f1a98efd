module

public import Krzyz.BoundaryMaps

/-! # Boundary variation, periodization and comparison with the reference profile -/

@[expose] public section

set_option maxHeartbeats 1600000

noncomputable section Replay_BoundaryVariationSource
namespace Krzyz.BoundaryVariation
open Complex AtomMotion ContourAtomMotion ContourReflection FourierDefectMotion SpatialCoefficientSplit
open scoped ComplexConjugate
def sourcePotential (n : ℕ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  lowerPart n f w - sharp (lowerPart n f) w
theorem sourcePotential_eq_neg_I_mul_Y (n : ℕ) (f : ℂ → ℂ) :
    sourcePotential n f = fun w => -I * Yspatial (lowerPart n f) w := by
  funext w
  unfold sourcePotential Yspatial
  field_simp [I_ne_zero]
  ring
theorem analyticAt_sourcePotential (n : ℕ) (f : ℂ → ℂ) {w : ℂ} (hw : w ≠ 0) :
    AnalyticAt ℂ (sourcePotential n f) w := by
  rw [sourcePotential_eq_neg_I_mul_Y]
  exact analyticAt_const.mul (StationarySpatialDefect.analyticAt_Y n f hw)
theorem sourcePotential_re_site (n : ℕ) (f : ℂ → ℂ) (θ : ℝ) :
    (sourcePotential n f (site θ)).re = 0 := by
  simp only [sourcePotential, Complex.sub_re, sharp, reflect_site, Complex.conj_re, sub_self]
theorem sourcePotential_re_on_circle (n : ℕ) (f : ℂ → ℂ) {w : ℂ} (hw : ‖w‖ = 1) :
    (sourcePotential n f w).re = 0 := by
  have he : site (arg w) = w := by
    simpa only [site, hw, Complex.ofReal_one, one_mul] using norm_mul_exp_arg_mul_I w
  simpa only [he] using sourcePotential_re_site n f (arg w)
theorem hasDerivAt_sourcePotential {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : n ≠ 0) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p)) (hm : ∀ i, 0 < p.2 i)
    {w : ℂ} (hw : w ≠ 0) (ha : ∀ i, site (p.1 i) ≠ w) :
    HasDerivAt (sourcePotential n (diskFunction p))
      (-((n : ℂ) / w * phaseDeriv n p w * StationaryPhasePolynomial.variation n p w)) w := by
  let f := diskFunction p
  let Y := Yspatial (lowerPart n f)
  have hA := (StationarySpatialDefect.analyticAt_Y n f hw).differentiableAt.hasDerivAt
  have hReal : ((coeff n f).re : ℂ) = coeff n f := by
    calc
      _ = (‖coeff n f‖ : ℂ) := by
        have h := congrArg (fun z : ℂ => (z.re : ℂ)) hMax.2.2
        simpa only [Complex.ofReal_re] using h
      _ = _ := hMax.2.2.symm
  have hStat := StationaryPhase.phase_mul_variation_eq_lowerSpatial n hn p hMax.1.1 hm
    (fun _ hg => hMax.realPartMax hg) hReal hw ha
  have hD : (I * w / (n : ℂ)) * deriv Y w =
      phaseDeriv n p w * StationaryPhasePolynomial.variation n p w :=
    (StationarySpatialDefect.angular_deriv_Y hn p hw).trans hStat.symm
  rw [sourcePotential_eq_neg_I_mul_Y]
  apply (hA.const_mul (-I)).congr_deriv
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  change -I * deriv Y w = -((n : ℂ) / w * phaseDeriv n p w * StationaryPhasePolynomial.variation n p w)
  calc
    _ = -((n : ℂ) / w) * ((I * w / (n : ℂ)) * deriv Y w) := by
      field_simp [hw, hnc]
    _ = _ := by rw [hD]; ring
theorem hasDerivAt_potential_inverse {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : n ≠ 0) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p)) (hm : ∀ i, 0 < p.2 i)
    {w y : ℂ} {W : ℂ → ℂ} (hw : w ≠ 0) (ha : ∀ i, site (p.1 i) ≠ w)
    (hcrit : phaseDeriv n p w ≠ 0) (hW0 : W y = w)
    (hW : HasDerivAt W (((n : ℂ) / w * phaseDeriv n p w)⁻¹) y) :
    HasDerivAt (fun z => sourcePotential n (diskFunction p) (W z))
      (-StationaryPhasePolynomial.variation n p w) y := by
  let k := (n : ℂ) / w * phaseDeriv n p w
  let V := StationaryPhasePolynomial.variation n p w
  have hk : k ≠ 0 := mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hn) hw) hcrit
  have hA : HasDerivAt (sourcePotential n (diskFunction p)) (-(k * V)) (W y) := by
    rw [hW0]
    exact hasDerivAt_sourcePotential hn p hMax hm hw ha
  apply (hA.comp y hW).congr_deriv
  change -(k * V) * k⁻¹ = -V
  rw [neg_mul, mul_right_comm k V, mul_inv_cancel₀ hk, one_mul]
theorem hasDerivAt_re_horizontal {F : ℂ → ℂ} {d y : ℂ} (hF : HasDerivAt F d y) :
    HasDerivAt (fun X : ℝ => (F (y + (X : ℂ))).re) d.re 0 := by
  have hShift : HasDerivAt (fun z : ℂ => y + z) 1 0 :=
    (hasDerivAt_id' (0 : ℂ)).const_add y
  have hF' : HasDerivAt F d (y + 0) := by simpa only [add_zero] using hF
  have hComplex : HasDerivAt (fun z : ℂ => F (y + z)) d 0 := by
    simpa only [mul_one, Function.comp_def] using hF'.comp 0 hShift
  have hComplex' : HasDerivAt (fun z : ℂ => F (y + z)) d ((0 : ℝ) : ℂ) := by
    simpa only [ofReal_zero] using hComplex
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hComplex'.comp_ofReal
end Krzyz.BoundaryVariation
end Replay_BoundaryVariationSource
noncomputable section Replay_BoundaryVariationLeft
namespace Krzyz.BoundaryVariation
open Complex Filter Set AtomMotion ContourAtomMotion FourierDefectMotion SpatialCoefficientSplit
open BoundaryClosed
open scoped Topology
theorem state_eq_diskMap_inverse_pow {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : n ≠ 0) (p : Shape ι) (w : ℂ) :
    state n (diskFunction p) w = ((BoundaryRadial.diskMap (n : ℝ) p w) ^ n)⁻¹ := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hE : (n : ℂ) * (exponent p w / (n : ℂ)) = exponent p w := by
    field_simp [hnc]
  rw [BoundaryRadial.diskMap, Complex.ofReal_natCast, mul_pow, ← Complex.exp_nat_mul, hE,
    mul_inv_rev, ← Complex.exp_neg, state, diskFunction, div_eq_mul_inv]
theorem exists_regular_sourcePotential {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : n ≠ 0) (p : Shape ι) (hAd : Admissible (diskFunction p)) :
    ∃ Q : ℂ → ℂ, Q 0 = -coeff n (diskFunction p) ∧
      (∀ w, (∀ i, w ≠ site (p.1 i)) → AnalyticAt ℂ Q w) ∧
      ∀ w ≠ 0, sourcePotential n (diskFunction p) w - ((BoundaryRadial.diskMap (n : ℝ) p w) ^ n)⁻¹ = Q w := by
  let f := diskFunction p
  let J := BoundaryRadial.diskMap (n : ℝ) p
  obtain ⟨T, hT, hState⟩ := StationaryPhase.state_taylor_at_origin n p hAd
  obtain ⟨hSharp, hSharp0⟩ := StationaryPhase.analyticAt_sharp_lowerPart n f
  let Q (w : ℂ) := -(coeff n f + w * T w) - sharp (lowerPart n f) w
  have hEq (w : ℂ) (hw : w ≠ 0) : sourcePotential n f w - (J w ^ n)⁻¹ = Q w := by
    have hJ : (J w ^ n)⁻¹ = state n f w := (state_eq_diskMap_inverse_pow hn p w).symm
    rw [hJ, hState w hw, sourcePotential]
    dsimp only [Q, f]
    ring
  have hZero : Q 0 = -coeff n f := by simp only [Q, hSharp0, zero_mul, add_zero, sub_zero]
  have hQ0 : AnalyticAt ℂ Q 0 :=
    ((analyticAt_const.add (analyticAt_id.mul hT)).neg).sub hSharp
  refine ⟨Q, hZero, ?_, hEq⟩
  intro w hAway
  by_cases h0 : w = 0
  · simpa only [h0] using hQ0
  · have hJ : AnalyticAt ℂ J w :=
      analyticAt_id.mul (BoundaryTrace.analyticAt_exponent_of_away p hAway).div_const.cexp'
    have hJne : J w ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero h0 (Complex.exp_ne_zero _))
    apply ((analyticAt_sourcePotential n f h0).sub ((hJ.pow n).inv hJne)).congr
    filter_upwards [eventually_ne_nhds h0] with z hz
    exact hEq z hz
def variationTrace {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hm : ∀ i, 0 < p.2 i) (y : ℝ) : ℝ :=
  (sourcePotential n (diskFunction p)
    (closedInverse (Nat.cast_pos.mpr hn) p hm (site (y / (n : ℝ))))).re
theorem exists_left_regular_potential {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hm : ∀ i, 0 < p.2 i) :
    ∃ B : ℂ → ℂ, DiffContOnCl ℂ B disk ∧ B 0 = -coeff n (diskFunction p) ∧
      ∀ z ∈ closedDisk, z ≠ 0 →
        sourcePotential n (diskFunction p) (closedInverse (Nat.cast_pos.mpr hn) p hm z) =
          (z ^ n)⁻¹ + B z := by
  let hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let ψ := closedInverse hq p hm
  let f := diskFunction p
  obtain ⟨Q, hQ0, hQa, hEq⟩ := exists_regular_sourcePotential hn.ne' p (admissible_diskFunction hm)
  let B := Q ∘ ψ
  have hA : AnalyticOnNhd ℂ Q (closedDomain (n : ℝ) p) := by
    intro w hw
    exact hQa w (closedDomain_ne_site hq p hm hw)
  have hmap : MapsTo ψ closedDisk (closedDomain (n : ℝ) p) :=
    fun _ hz => (closedInverse_spec hq p hm hz).1
  have hBd : DifferentiableOn ℂ B disk :=
    hA.differentiableOn.comp (differentiableOn_closedInverse hq p hm)
      (fun z hz => hmap (mem_closedDisk.mpr (mem_disk.mp hz).le))
  have hBc : ContinuousOn B (closure disk) := by
    rw [show closure disk = closedDisk from closure_ball (0 : ℂ) one_ne_zero]
    exact hA.continuousOn.comp (continuousOn_closedInverse hq p hm) hmap
  refine ⟨B, ⟨hBd, hBc⟩, ?_, ?_⟩
  · change Q (closedInverse hq p hm 0) = -coeff n f
    rw [closedInverse_zero hq p hm, hQ0]
  · intro z hz hzn
    have hJ := (closedInverse_spec hq p hm hz).2
    have hψ : ψ z ≠ 0 := by
      intro he
      change BoundaryRadial.diskMap (n : ℝ) p (ψ z) = z at hJ
      rw [he, BoundaryRadial.diskMap, zero_mul] at hJ
      exact hzn hJ.symm
    have he := hEq (ψ z) hψ
    rw [hJ] at he
    change sourcePotential n f (ψ z) - (z ^ n)⁻¹ = B z at he
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
theorem image_exp_pow {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    (Complex.exp (z / (n : ℂ))) ^ n = Complex.exp z := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have he : (n : ℂ) * (z / (n : ℂ)) = z := by field_simp [hnc]
  rw [← Complex.exp_nat_mul, he]
end Krzyz.BoundaryVariation
end Replay_BoundaryVariationLeft
noncomputable section Replay_BoundaryVariationRight
namespace Krzyz.BoundaryVariation
open Complex Set AtomMotion BoundaryClosed BoundaryCapMap
def seamVariationTrace {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hm : ∀ i, 0 < p.2 i) (a b y : ℝ) : ℝ := by
  classical
  exact if y ∈ Icc ((n : ℝ) * boundaryAngle (n : ℝ) p a) ((n : ℝ) * boundaryAngle (n : ℝ) p b)
    then variationTrace n hn p hm y else 0
def lineVariationPoisson {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hm : ∀ i, 0 < p.2 i) (a b : ℝ) (z : ℂ) : ℝ :=
  Real.pi⁻¹ * ∫ y : ℝ, z.re / normSq ((y : ℂ) * I - z) * seamVariationTrace n hn p hm a b y
theorem right_variation_eq_linePoisson {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hm : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    (hawayL : ∀ θ ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site θ)
    (hawayR : ∀ θ ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site θ)
    (hnegL : ∀ θ ∈ Ioo a θi, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hnegR : ∀ θ ∈ Ioo θi b, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hm hwidth hpos))
    (hsector : closure (rightCap (n : ℝ) p a b) ⊆ sector ((a + b) / 2))
    (hpole : site (p.1 i) ∈ closure (rightCap (n : ℝ) p a b))
    (hsole : ∀ j, j ≠ i → site (p.1 j) ∉ closure (rightCap (n : ℝ) p a b))
    {z : ℂ} (hz : z ∈ rightHalfPlane) :
    (sourcePotential n (diskFunction p) (rightCapInverse n p
      (rightCapHomeomorph n hn p hm hwidth hpos hcrit hbij) z)).re =
      lineVariationPoisson n hn p hm a b z := by
  let S := sourcePotential n (diskFunction p)
  let e := rightCapHomeomorph n hn p hm hwidth hpos hcrit hbij
  let R (w : ℂ) := (S (rightCapInverse n p e w)).re
  have hS : AnalyticOnNhd ℂ S (closure (rightCap (n : ℝ) p a b)) := by
    intro w hw
    apply analyticAt_sourcePotential
    intro he
    exact Complex.exp_ne_zero _ ((exp_rotatedLog (hsector hw)).trans he)
  obtain ⟨A, hA, hIn, hAxis⟩ := exists_rightPotential_cayley_extension
    n hn p hm i hwidth hpos ha hb hθi hsitei hawayL hawayR hnegL hnegR hcrit hbij hsector hpole hsole S hS
  have hRe : EqOn (fun w => (A w).re) (R ∘ cayleyFromDisk) disk := by
    intro w hw
    exact congrArg Complex.re (hIn hw)
  have hdistinct (j : ι) (hj : j ≠ i) : site (p.1 j) ≠ site (p.1 i) :=
    fun he => hsole j hj (he.symm ▸ hpole)
  have hTrace (y : ℝ) : (A (cayleyToDisk ((y : ℂ) * I))).re = seamVariationTrace n hn p hm a b y := by
    have he := cayley_trace_eq_restrict_source n hn p hm i hwidth hpos ha hb hθi hsitei
      hdistinct hawayL hawayR hnegL hnegR (fun w => (S w).re) (fun w hw => sourcePotential_re_on_circle n _ hw)
      (fun t w hw hwp hwf => congrArg Complex.re (hAxis t w hw hwp hwf)) y
    exact he
  have hLine := rightPotential_eq_linePoisson_of_cayley_extension hA hRe hz
  simp_rw [hTrace] at hLine
  exact hLine
end Krzyz.BoundaryVariation
end Replay_BoundaryVariationRight
noncomputable section Replay_BoundaryVariationPoissonLeft
namespace Krzyz.BoundaryVariation
open Complex Set AtomMotion BoundaryClosed
def periodicVariationPoisson {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hm : ∀ i, 0 < p.2 i) (z : ℂ) : ℝ :=
  (2 * Real.pi * (n : ℝ))⁻¹ * (∫ y : ℝ in 0..2 * Real.pi * (n : ℝ),
    poissonKernel 0 (Complex.exp (z / (n : ℂ))) (site (y / (n : ℝ))) *
      variationTrace n hn p hm y)
theorem exists_left_variation_extension {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hm : ∀ i, 0 < p.2 i) :
    ∃ A : ℂ → ℂ, DiffContOnCl ℂ A disk ∧
      (∀ y : ℝ, (A (site (y / (n : ℝ)))).re = variationTrace n hn p hm y) ∧
      ∀ z : ℂ, z.re < 0 →
        sourcePotential n (diskFunction p)
          (closedInverse (Nat.cast_pos.mpr hn) p hm (Complex.exp (z / (n : ℂ)))) =
          A (Complex.exp (z / (n : ℂ))) + Complex.exp (-z) - Complex.exp z := by
  obtain ⟨B, hB, _, hEq⟩ := exists_left_regular_potential n hn p hm
  let A (w : ℂ) := B w + w ^ n
  have hA : DiffContOnCl ℂ A disk :=
    ⟨hB.1.add (differentiable_id.pow n).differentiableOn,
      hB.2.add (continuous_id.pow n).continuousOn⟩
  refine ⟨A, hA, ?_, ?_⟩
  · intro y
    let w := site (y / (n : ℝ))
    have he : w = Complex.exp (((y : ℂ) * I) / (n : ℂ)) := by
      unfold w site
      congr 1
      rw [Complex.ofReal_div, Complex.ofReal_natCast]
      simp only [div_eq_mul_inv]
      ring
    have hw : w ∈ closedDisk := mem_closedDisk.mpr (norm_site _).le
    have hw0 : w ≠ 0 := Complex.exp_ne_zero _
    have hPower : w ^ n = Complex.exp ((y : ℂ) * I) := by rw [he, image_exp_pow hn.ne']
    have hre : ((w ^ n)⁻¹).re = (w ^ n).re := by
      rw [hPower, ← Complex.exp_neg, Complex.exp_re, Complex.exp_re]
      simp only [Complex.neg_re, Complex.neg_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, neg_zero, Real.exp_zero, Real.cos_neg, one_mul]
    change (B w + w ^ n).re = (sourcePotential n (diskFunction p)
      (closedInverse (Nat.cast_pos.mpr hn) p hm w)).re
    rw [hEq w hw hw0, Complex.add_re, Complex.add_re, hre, add_comm]
  · intro z hz
    let w := Complex.exp (z / (n : ℂ))
    have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hw : w ∈ closedDisk := by
      apply mem_closedDisk.mpr
      unfold w
      rw [Complex.norm_exp, Real.exp_le_one_iff, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
      exact (div_neg_of_neg_of_pos hz hq).le
    have hw0 : w ≠ 0 := Complex.exp_ne_zero _
    rw [hEq w hw hw0]
    change (w ^ n)⁻¹ + B w = B w + w ^ n + Complex.exp (-z) - Complex.exp z
    rw [show w ^ n = Complex.exp z from image_exp_pow hn.ne' z, ← Complex.exp_neg]
    ring
theorem left_variation_eq_periodicPoisson {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hm : ∀ i, 0 < p.2 i) {z : ℂ} (hz : z.re < 0) :
    (sourcePotential n (diskFunction p)
      (closedInverse (Nat.cast_pos.mpr hn) p hm (Complex.exp (z / (n : ℂ))))).re =
      periodicVariationPoisson n hn p hm z +
        (Real.exp (-z.re) - Real.exp z.re) * Real.cos z.im := by
  obtain ⟨A, hA, hTrace, hLeft⟩ := exists_left_variation_extension n hn p hm
  have hP : periodicVariationPoisson n hn p hm z = (A (Complex.exp (z / (n : ℂ)))).re := by
    simpa only [periodicVariationPoisson, Complex.ofReal_natCast, hTrace] using
      BoundaryTrace.periodicPoisson_eq_real_part (Nat.cast_pos.mpr hn) hA hz
  rw [hLeft z hz, hP, Complex.sub_re, Complex.add_re, Complex.exp_re, Complex.exp_re,
    Complex.neg_re, Complex.neg_im, Real.cos_neg]
  ring
theorem continuous_variationTrace {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hm : ∀ i, 0 < p.2 i) :
    Continuous (variationTrace n hn p hm) := by
  obtain ⟨A, hA, hEq, _⟩ := exists_left_variation_extension n hn p hm
  have hSite0 : Continuous site := by
    unfold site
    exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hSite : Continuous (fun y : ℝ => site (y / (n : ℝ))) :=
    hSite0.comp (continuous_id.div_const (n : ℝ))
  have hMap : MapsTo (fun y : ℝ => site (y / (n : ℝ))) univ (closure disk) := by
    intro y _
    rw [show closure disk = closedDisk from closure_ball (0 : ℂ) one_ne_zero]
    exact mem_closedDisk.mpr (norm_site _).le
  have hCont : Continuous (fun y : ℝ => (A (site (y / (n : ℝ)))).re) :=
    Complex.continuous_re.comp (hA.2.comp_continuous hSite (fun y => hMap (mem_univ y)))
  exact hCont.congr hEq
theorem periodic_variationTrace {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hm : ∀ i, 0 < p.2 i) :
    Function.Periodic (variationTrace n hn p hm) (2 * Real.pi * (n : ℝ)) := by
  intro y
  have hq : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hscale : (y + 2 * Real.pi * (n : ℝ)) / (n : ℝ) = y / (n : ℝ) + 2 * Real.pi := by
    rw [add_div, mul_div_cancel_right₀ _ hq]
  have hsite (t : ℝ) : site (t + 2 * Real.pi) = site t := by
    unfold site
    rw [Complex.ofReal_add, add_mul]
    push_cast
    exact Complex.exp_periodic ((t : ℂ) * I)
  unfold variationTrace
  rw [hscale, hsite]
end Krzyz.BoundaryVariation
end Replay_BoundaryVariationPoissonLeft
noncomputable section Replay_BoundaryVariationPositivity
namespace Krzyz.BoundaryVariation
open Complex Filter Set AtomMotion ContourAtomMotion ContourReflection
open FourierDefectMotion SpatialCoefficientSplit
open scoped Topology ComplexConjugate
theorem poissonKernel_lower_bound {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ = 1) :
    (1 - ‖w‖) / 4 ≤ poissonKernel 0 w z := by
  have hSub : z - w ≠ 0 := by
    intro he
    exact hw.ne (by rw [← sub_eq_zero.mp he, hz])
  have hd : 0 < ‖z - w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hSub) _
  have hle : ‖z - w‖ ≤ 2 := by
    calc
      _ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
      _ ≤ 2 := by rw [hz]; linarith only [hw.le]
  have hs : ‖z - w‖ ^ 2 ≤ 4 := by
    calc
      _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = _ := by norm_num
  simp only [poissonKernel_def, sub_zero, hz, one_pow]
  rw [le_div_iff₀ hd]
  calc
    _ ≤ (1 - ‖w‖) / 4 * 4 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1 - ‖w‖ := by ring
    _ ≤ _ := by nlinarith only [mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hw.le)]
theorem lower_re_of_nonneg_unit_boundary {P : ℂ → ℂ} (hP : DiffContOnCl ℂ P disk)
    (hNonneg : ∀ z, ‖z‖ = 1 → 0 ≤ (P z).re) {w : ℂ} (hw : w ∈ disk) :
    (1 - ‖w‖) / 4 * (P 0).re ≤ (P w).re := by
  let σ := Metric.sphere (0 : ℂ) 1
  let K := poissonKernel 0 w
  let r := (1 - ‖w‖) / 4
  have hw' : ‖w‖ < 1 := mem_disk.mp hw
  have hC : ContinuousOn P σ := by
    refine hP.2.mono ?_
    change Metric.sphere (0 : ℂ) 1 ⊆ closure (Metric.ball 0 1)
    rw [closure_ball _ one_ne_zero]
    exact Metric.sphere_subset_closedBall
  have hK : ContinuousOn K σ := by
    unfold K
    rw [funext (poissonKernel_def 0 w)]
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro z hz
      apply pow_ne_zero
      apply norm_ne_zero_iff.mpr
      rw [sub_zero, sub_zero]
      intro he
      have hz' : ‖z‖ = 1 := by simpa only [σ, Metric.mem_sphere, dist_zero_right] using hz
      exact hw'.ne (by rwa [sub_eq_zero.mp he] at hz')
  have hKC := ContinuousOn.circleIntegrable zero_le_one (hK.smul hC)
  have hMeanP : Real.circleAverage P 0 1 = P 0 :=
    (show DiffContOnCl ℂ P (Metric.ball 0 |(1 : ℝ)|) by simpa only [abs_one, disk] using hP).circleAverage
  have hMean : Real.circleAverage (fun z => (P z).re) 0 1 = (P 0).re := by
    rw [← hMeanP]
    exact Complex.reCLM.circleAverage_comp_comm (ContinuousOn.circleIntegrable zero_le_one hC)
  have hPoisson : Real.circleAverage (fun z => K z * (P z).re) 0 1 = (P w).re := by
    have h := Complex.reCLM.circleAverage_comp_comm hKC
    rw [show Real.circleAverage (K • P) 0 1 = P w from hP.circleAverage_poissonKernel_smul hw] at h
    rw [show (Complex.reCLM : ℂ → ℝ) ∘ (K • P) = (fun z => K z * (P z).re) by
      funext z
      simp only [Function.comp_apply, Pi.smul_apply', Complex.reCLM_apply, Complex.real_smul,
        Complex.re_ofReal_mul]] at h
    exact h
  calc
    _ = Real.circleAverage (fun z => r * (P z).re) 0 1 := by
      change r • (P 0).re = Real.circleAverage (fun z => r • (P z).re) 0 1
      rw [Real.circleAverage_fun_smul, hMean]
    _ ≤ Real.circleAverage (fun z => K z * (P z).re) 0 1 := by
      have hPr : ContinuousOn (fun z => (P z).re) σ := Complex.continuous_re.comp_continuousOn hC
      apply Real.circleAverage_mono
        (ContinuousOn.circleIntegrable zero_le_one (hPr.const_mul r))
        (ContinuousOn.circleIntegrable zero_le_one (hK.mul hPr))
      intro z hz
      have hz' : ‖z‖ = 1 := by simpa only [abs_one, Metric.mem_sphere, dist_zero_right] using hz
      exact mul_le_mul_of_nonneg_right (poissonKernel_lower_bound hw' hz') (hNonneg z hz')
    _ = _ := hPoisson
theorem deriv_ne_zero_at_boundary_re_zero {P : ℂ → ℂ} (hP : DiffContOnCl ℂ P disk)
    (hNonneg : ∀ z, ‖z‖ = 1 → 0 ≤ (P z).re) (hCenter : 0 < (P 0).re)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) (hA : AnalyticAt ℂ P ξ) (hZero : (P ξ).re = 0) :
    deriv P ξ ≠ 0 := by
  intro hd
  let f : ℝ → ℝ := fun r => (P ((r : ℂ) * ξ)).re
  have hf₁ : f 1 = 0 := by simpa only [f, ofReal_one, one_mul] using hZero
  have hL : HasDerivAt (fun z : ℂ => z * ξ) ξ 1 := by
    simpa only [one_mul] using (hasDerivAt_id' (1 : ℂ)).mul_const ξ
  have hPξ : HasDerivAt P 0 ((fun z : ℂ => z * ξ) 1) := by
    simpa only [one_mul, hd] using hA.differentiableAt.hasDerivAt
  have hPD : HasDerivAt (fun z : ℂ => P (z * ξ)) 0 ((1 : ℝ) : ℂ) := by
    simpa only [ofReal_one, zero_mul, Function.comp_def] using hPξ.comp 1 hL
  have hf : HasDerivAt f 0 1 := by
    simpa only [f, Function.comp_def, Complex.reCLM_apply, zero_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hPD.comp_ofReal
  have hLim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    (hf.hasDerivWithinAt (s := Iio (1 : ℝ)))
  have hUpper : ∀ᶠ r in 𝓝[Iio (1 : ℝ)] (1 : ℝ), slope f 1 r ≤ -(P 0).re / 4 := by
    have hLeft : ∀ᶠ r : ℝ in 𝓝[Iio (1 : ℝ)] (1 : ℝ), r < 1 := self_mem_nhdsWithin
    have hRight : ∀ᶠ r : ℝ in 𝓝[Iio (1 : ℝ)] (1 : ℝ), 0 < r :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    filter_upwards [hLeft, hRight] with r hr hpos
    have hnorm : ‖(r : ℂ) * ξ‖ = r := by
      rw [norm_mul, hξ, mul_one, Complex.norm_of_nonneg hpos.le]
    have h := lower_re_of_nonneg_unit_boundary hP hNonneg (mem_disk.mpr (hnorm.symm ▸ hr))
    change (1 - ‖(r : ℂ) * ξ‖) / 4 * (P 0).re ≤ f r at h
    rw [hnorm] at h
    rw [slope_def_field, hf₁, sub_zero, div_le_iff_of_neg (sub_neg.mpr hr)]
    nlinarith only [h]
  have hh := le_of_tendsto_of_tendsto hLim tendsto_const_nhds hUpper
  linarith only [hh, hCenter]
theorem variation_eq_firstVariation_on_circle {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Shape ι) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    StationaryPhasePolynomial.variation n p ξ = (FirstVariation.V n (diskFunction p) ξ : ℂ) := by
  let f := diskFunction p
  let L := lowerPart n f ξ
  change ((coeff n f).re : ℂ) + L + sharp (lowerPart n f) ξ = ((coeff n f + 2 * L).re : ℂ)
  rw [show sharp (lowerPart n f) ξ = conj L by simp only [sharp, reflect_eq_self hξ, L],
    Complex.add_re, Complex.ofReal_add, Complex.re_eq_add_conj (2 * L), map_mul, map_ofNat]
  ring
theorem variation_deriv_eq_zero_of_firstVariation_zero {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Shape ι) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) (hFirst : FirstVariation.V n (diskFunction p) ξ = 0) :
    deriv (StationaryPhasePolynomial.variation n p) ξ = 0 := by
  let f := diskFunction p
  let V := StationaryPhasePolynomial.variation n p
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  have hV₀ : V ξ = 0 := by
    change StationaryPhasePolynomial.variation n p ξ = 0
    rw [variation_eq_firstVariation_on_circle n p hξ, hFirst, ofReal_zero]
  have hRoot := (circlePolynomial_double_root_of_variation_zero n hMax.1.1
    (fun _ hg => hMax.realPartMax hg) hξ hFirst).2
  have hV : HasDerivAt V (deriv V ξ) ξ :=
    (StationaryPhasePolynomial.analyticAt_variation n p hξ0).differentiableAt.hasDerivAt
  have hPower := hasDerivAt_pow n ξ
  have hProduct : HasDerivAt (fun z => z ^ n * V z) (ξ ^ n * deriv V ξ) ξ := by
    simpa only [hV₀, mul_zero, zero_add] using hPower.fun_mul hV
  have hPoly : HasDerivAt (fun z => (circlePolynomial n f).eval z) 0 ξ := by
    have hEval : (circlePolynomial n f).derivative.eval ξ = 0 := hRoot
    rw [← hEval]
    exact (circlePolynomial n f).hasDerivAt ξ
  have hEq : (fun z => z ^ n * V z) =ᶠ[𝓝 ξ] (fun z => (circlePolynomial n f).eval z) := by
    filter_upwards [eventually_ne_nhds hξ0] with z hz
    exact StationaryPhasePolynomial.scaled_variation_eq_polynomial n p hz
  have hPart := hProduct.deriv.symm.trans (hEq.deriv_eq.trans hPoly.deriv)
  exact (mul_eq_zero.mp hPart).resolve_left (pow_ne_zero _ hξ0)
theorem exists_quadratic_variation_at_atom {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Shape ι) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hm : ∀ i, 0 < p.2 i) (i : ι) :
    let ξ := site (p.1 i)
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q ξ ∧ ∀ᶠ w in 𝓝 ξ,
      StationaryPhasePolynomial.variation n p w = (w - ξ) ^ 2 * Q w := by
  dsimp only
  let ξ := site (p.1 i)
  let V := StationaryPhasePolynomial.variation n p
  have hξ : ‖ξ‖ = 1 := norm_site _
  have hξ₀ : ξ ≠ 0 := Complex.exp_ne_zero _
  have h₀ : FirstVariation.V n (diskFunction p) ξ = 0 :=
    FirstVariation.V_eq_zero_at_occupied_site n p hm (fun _ hg => hMax.realPartMax hg) i
  have hV₀ : V ξ = 0 := by
    change StationaryPhasePolynomial.variation n p ξ = 0
    rw [variation_eq_firstVariation_on_circle n p hξ, h₀, ofReal_zero]
  have hV₁ : deriv V ξ = 0 := variation_deriv_eq_zero_of_firstVariation_zero n p hMax hξ h₀
  have hVa : AnalyticAt ℂ V ξ := StationaryPhasePolynomial.analyticAt_variation n p hξ₀
  have hOrd : (2 : ℕ) ≤ analyticOrderAt V ξ := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hVa).mpr
    intro k hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · rw [iteratedDeriv_zero, hV₀]
    · rw [iteratedDeriv_one, hV₁]
  obtain ⟨Q, hQ, hR⟩ := (natCast_le_analyticOrderAt hVa (n := 2)).mp hOrd
  exact ⟨Q, hQ, hR.mono (fun _ h => by simpa only [smul_eq_mul] using h)⟩
theorem variation_re_pos_off_atoms {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : 0 < n) (p : Shape ι) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hm : ∀ i, 0 < p.2 i) {ξ : ℂ} (hξ : ‖ξ‖ = 1) (hAway : ∀ i, site (p.1 i) ≠ ξ) :
    0 < (StationaryPhasePolynomial.variation n p ξ).re := by
  let f := diskFunction p
  let V := StationaryPhasePolynomial.variation n p
  let S := sourcePotential n f
  let P := fun z => ((coeff n f).re : ℂ) + 2 * sharp (lowerPart n f) z
  have hPS : P = fun z => V z - S z := by
    funext z
    unfold P V S StationaryPhasePolynomial.variation sourcePotential
    ring
  have hPa (z : ℂ) : AnalyticAt ℂ P z := by
    change AnalyticAt ℂ (fun w => ((coeff n f).re : ℂ) + 2 * sharp (lowerPart n f) w) z
    simp only [funext (StationaryPhasePolynomial.sharp_lowerPart_eq_sum n f)]
    refine analyticAt_const.add (analyticAt_const.mul ?_)
    apply Finset.analyticAt_fun_sum
    intro j _
    exact analyticAt_const.mul (analyticAt_id.pow (n - j))
  have hDiff : Differentiable ℂ P := fun z => (hPa z).differentiableAt
  have hD : DiffContOnCl ℂ P disk := ⟨hDiff.differentiableOn, hDiff.continuous.continuousOn⟩
  have hNonneg (z : ℂ) (hz : ‖z‖ = 1) : 0 ≤ (P z).re := by
    rw [hPS, Complex.sub_re, sourcePotential_re_on_circle n f hz, sub_zero]
    change 0 ≤ (StationaryPhasePolynomial.variation n p z).re
    rw [variation_eq_firstVariation_on_circle n p hz, Complex.ofReal_re]
    exact FirstVariation.V_nonneg_of_max n hMax.1.1 (fun _ hg => hMax.realPartMax hg) hz
  have hCenter : 0 < (P 0).re := by
    have hSh : sharp (lowerPart n f) 0 = 0 := by
      rw [StationaryPhasePolynomial.sharp_lowerPart_eq_sum]
      apply Finset.sum_eq_zero
      intro j hj
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj)), mul_zero]
    have hNorm : (coeff n f).re = ‖coeff n f‖ := by
      simpa only [Complex.ofReal_re] using congrArg Complex.re hMax.2.2
    simp only [P, hSh, mul_zero, add_zero, Complex.ofReal_re, hNorm]
    exact globalMaximizer_coeff_pos hn hMax.1
  have hPV : (P ξ).re = (V ξ).re := by
    rw [hPS, Complex.sub_re, sourcePotential_re_on_circle n f hξ, sub_zero]
  refine lt_of_le_of_ne (hPV ▸ hNonneg ξ hξ) ?_
  intro hZero
  have hξ0 : ξ ≠ 0 := by exact norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  have hFirst : FirstVariation.V n f ξ = 0 := by
    simpa only [V, variation_eq_firstVariation_on_circle n p hξ, Complex.ofReal_re] using hZero.symm
  have hV₀ : V ξ = 0 := by
    change StationaryPhasePolynomial.variation n p ξ = 0
    rw [variation_eq_firstVariation_on_circle n p hξ, show FirstVariation.V n (diskFunction p) ξ = 0 from hFirst,
      ofReal_zero]
  have hS : HasDerivAt S 0 ξ := by
    simpa only [S, V, hV₀, mul_zero, neg_zero] using hasDerivAt_sourcePotential hn.ne' p hMax hm hξ0 hAway
  have hV : HasDerivAt V (deriv V ξ) ξ :=
    (StationaryPhasePolynomial.analyticAt_variation n p hξ0).differentiableAt.hasDerivAt
  have hV' : deriv V ξ = 0 := variation_deriv_eq_zero_of_firstVariation_zero n p hMax hξ hFirst
  have hP' : deriv P ξ = 0 := by
    rw [hPS, (hV.fun_sub hS).deriv]
    simpa only [sub_zero] using hV'
  exact deriv_ne_zero_at_boundary_re_zero hD hNonneg hCenter hξ (hPa ξ)
    (hPV.trans hZero.symm) hP'
end Krzyz.BoundaryVariation
end Replay_BoundaryVariationPositivity
noncomputable section Replay_BoundaryVariationExterior
open Complex Filter Set MeasureTheory
open scoped Topology
namespace Krzyz.BoundaryCapMap
def lineTraceOperator (v : ℝ → ℝ) (y : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ s : ℝ, symmetricDeficit v y s / s ^ 2
theorem hasDerivWithinAt_linePoisson_of_dividedDifference {v P : ℝ → ℝ} {y : ℝ}
    (hv : Measurable v) {M : ℝ} (hM : ∀ t, ‖v t‖ ≤ M)
    (hP0 : P 0 = v y)
    (hP : ∀ X > 0, P X = Real.pi⁻¹ * ∫ t : ℝ,
      X / normSq ((t : ℂ) * I - ((y : ℂ) * I + (X : ℂ))) * v t)
    (hi : Integrable (fun s : ℝ => symmetricDeficit v y s / s ^ 2)) :
    HasDerivWithinAt P (-lineTraceOperator v y) (Ioi 0) 0 := by
  have hQ : ∀ᶠ X : ℝ in 𝓝[Ioi 0] 0,
      (P X - P 0) / X =
        -(2 * Real.pi)⁻¹ * ∫ s : ℝ, symmetricDeficit v y s / (X ^ 2 + s ^ 2) := by
    have hpos : ∀ᶠ X : ℝ in 𝓝[Ioi 0] 0, 0 < X := self_mem_nhdsWithin
    exact hpos.mono fun X hX => by
      rw [hP X hX, hP0]
      have hk : Integrable (fun s : ℝ => X / (X ^ 2 + s ^ 2)) := by
        simpa only [mul_one] using integrable_linePoisson_offset hX
          (v := fun _ => 1) measurable_const (M := 1) (fun _ => by simp)
      exact linePoisson_centered_quotient v y hX hk
        (integrable_linePoisson_offset hX (hv.comp (measurable_const.add measurable_id))
          (fun s => hM (y + s)))
        (integrable_linePoisson_offset hX (hv.comp (measurable_const.sub measurable_id))
          (fun s => hM (y - s)))
  have hlim := tendsto_line_secondDifference_integral (measurable_symmetricDeficit hv y) hi
  have hscaled := (tendsto_const_nhds.mul hlim).congr'
    (Filter.Eventually.mono hQ fun _ h => h.symm)
  apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mpr
  change Tendsto (fun X : ℝ => slope P 0 X) _ _
  simpa only [slope_def_field, sub_zero, lineTraceOperator, neg_mul] using hscaled
theorem integrable_line_deficit_of_eventually_zero {v : ℝ → ℝ} {y : ℝ}
    (hv : Measurable v) {M : ℝ} (hM : ∀ t, ‖v t‖ ≤ M) (hz : ∀ᶠ t in 𝓝 y, v t = 0) :
    Integrable (fun s : ℝ => symmetricDeficit v y s / s ^ 2) := by
  obtain ⟨ε, hε, hz'⟩ := Metric.eventually_nhds_iff_ball.mp hz
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM y)
  apply integrable_line_dividedDifference (measurable_symmetricDeficit hv y)
    (half_pos hε) (B := 0) le_rfl (M := 4 * M) (by positivity)
    _ (abs_symmetricDeficit_le hM y)
  intro s hs
  have hs' := hs.trans_lt (half_lt_self hε)
  have hp : y + s ∈ Metric.ball y ε := by
    simpa only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left] using hs'
  have hm : y - s ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, Real.dist_eq, show (y - s) - y = -s by ring, abs_neg]
    exact hs'
  simp [symmetricDeficit, hz.self_of_nhds, hz' _ hp, hz' _ hm]
end Krzyz.BoundaryCapMap
namespace Krzyz.BoundaryVariation
open AtomMotion BoundaryClosed BoundaryCapMap ContourAtomMotion
theorem exists_local_inverse_right_of_tendsto {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) {c : ℝ} {w : ℂ} (hw : w ∈ sector c)
    (hsite : ∀ i, site (p.1 i) ≠ w) (hcrit : phaseDeriv n p w ≠ 0)
    {G : ℂ → ℂ} (hlim : Tendsto G (𝓝[rightHalfPlane] coordinate c n p w) (𝓝 w))
    (hG : ∀ᶠ z in 𝓝[rightHalfPlane] coordinate c n p w, coordinate c n p (G z) = z) :
    ∃ W : ℂ → ℂ, AnalyticAt ℂ W (coordinate c n p w) ∧
      W (coordinate c n p w) = w ∧
      HasDerivAt W (((n : ℂ) / w * phaseDeriv n p w)⁻¹) (coordinate c n p w) ∧
      ∀ᶠ z in 𝓝[rightHalfPlane] coordinate c n p w, W z = G z := by
  let F := coordinate c n p
  let y := F w
  have hw0 : w ≠ 0 := by
    rw [← exp_rotatedLog hw]
    exact exp_ne_zero _
  have hq0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hA : AnalyticAt ℂ F w := by
    have hH : AnalyticAt ℂ (exponent p) w := by
      unfold exponent
      apply Finset.analyticAt_fun_sum
      intro i _
      unfold AtomMotion.kernel
      exact analyticAt_const.mul ((analyticAt_const.add analyticAt_id).div
        (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr (hsite i)))
    exact (analyticAt_const.mul (analyticOnNhd_rotatedLog c w hw)).add hH
  have hF := hasDerivAt_coordinate n hn p hw hsite
  have hder : deriv F w ≠ 0 := hF.deriv.trans_ne (mul_ne_zero (div_ne_zero hq0 hw0) hcrit)
  let W := hA.hasStrictDerivAt.localInverse F _ w hder
  have hleft : ∀ᶠ v in 𝓝 w, W (F v) = v := hA.hasStrictDerivAt.eventually_left_inverse hder
  have hWd : HasDerivAt W ((deriv F w)⁻¹) y :=
    (hA.hasStrictDerivAt.to_localInverse hder).hasDerivAt
  refine ⟨W, hA.analyticAt_localInverse hder, hleft.self_of_nhds,
    hWd.congr_deriv (congrArg Inv.inv hF.deriv), ?_⟩
  filter_upwards [hlim.eventually hleft, hG] with z hz hzG
  rw [show F (G z) = z from hzG] at hz
  exact hz
theorem hasDerivWithinAt_exterior_lineVariationPoisson {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p)) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi y : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    (hawayL : ∀ t ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site t)
    (hawayR : ∀ t ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site t)
    (hnegL : ∀ t ∈ Ioo a θi, (phaseDeriv n p (site t)).re < 0)
    (hnegR : ∀ t ∈ Ioo θi b, (phaseDeriv n p (site t)).re < 0)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hsector : closure (rightCap (n : ℝ) p a b) ⊆ sector ((a + b) / 2))
    (hpole : site (p.1 i) ∈ closure (rightCap (n : ℝ) p a b))
    (hsole : ∀ j, j ≠ i → site (p.1 j) ∉ closure (rightCap (n : ℝ) p a b))
    (hy : y ∉ Icc ((n : ℝ) * boundaryAngle (n : ℝ) p a)
      ((n : ℝ) * boundaryAngle (n : ℝ) p b)) :
    ∃ t ∈ Ioo a θi ∪ Ioo θi b,
      coordinate ((a + b) / 2) n p (site t) = (y : ℂ) * I ∧
      HasDerivWithinAt
        (fun X : ℝ => if X = 0 then 0 else lineVariationPoisson n hn p hp a b ((y : ℂ) * I + (X : ℂ)))
        (-(StationaryPhasePolynomial.variation n p (site t)).re) (Ioi 0) 0 := by
  let z := (y : ℂ) * I
  let F := coordinate ((a + b) / 2) n p
  let G := rightCapInverse n p (rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij)
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨w, hw, hwp, hwz, hlim⟩ :=
    tendsto_rightCapInverse_at_axis n hn p hp i hwidth hpos ha hb hθi hsitei
      hawayL hawayR hnegL hnegR hcrit hbij hsector hpole hsole y
  have hzre : z.re = 0 := by simp [z]
  have hreal : (F w).re = 0 := (congrArg Complex.re hwz).trans hzre
  have hArcs := rightCap_axis_preimage_mem_arcs n hn p hp i hwidth hpos ha hb hθi hsitei hw hwp hreal
  have hOuter : ∃ t ∈ Ioo a θi ∪ Ioo θi b, site t = w := by
    rcases hArcs with ⟨t, ht, he⟩ | ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · have h := coordinate_inner_arc_eq_imaginary n hn p hp hwidth ht
      rw [he, hwz] at h
      have hy' : y = (n : ℝ) * boundaryAngle (n : ℝ) p t := by
        simpa only [mul_I_im, ofReal_re] using congrArg Complex.im h
      exact (hy (hy'.symm ▸
        ⟨mul_le_mul_of_nonneg_left ((strictMono_boundaryAngle hq p hp).monotone ht.1) hq.le,
          mul_le_mul_of_nonneg_left ((strictMono_boundaryAngle hq p hp).monotone ht.2) hq.le⟩)).elim
    · exact ⟨t, Or.inl ht, he⟩
    · exact ⟨t, Or.inr ht, he⟩
  obtain ⟨t, ht, htw⟩ := hOuter
  have htCrit : phaseDeriv n p (site t) ≠ 0 := by
    have hm : (phaseDeriv n p (site t)).re < 0 := by
      rcases ht with hl | hr
      · exact hnegL t hl
      · exact hnegR t hr
    intro h
    rw [h, zero_re] at hm
    exact (lt_irrefl 0) hm
  have htSite : ∀ j, site (p.1 j) ≠ site t := by
    rcases ht with hl | hr
    · exact hawayL t ⟨hl.1.le, hl.2⟩
    · exact hawayR t ⟨hr.1, hr.2.le⟩
  have htF : F (site t) = z := by
    rw [htw]
    exact hwz
  have htS : site t ∈ sector ((a + b) / 2) := by
    rw [htw]
    exact hsector hw
  have hGt : Tendsto G (𝓝[rightHalfPlane] F (site t)) (𝓝 (site t)) := by
    rw [htF, htw]
    exact hlim
  have hGeq : ∀ᶠ v in 𝓝[rightHalfPlane] F (site t), F (G v) = v := by
    have hm : ∀ᶠ v in 𝓝[rightHalfPlane] F (site t), v ∈ rightHalfPlane := self_mem_nhdsWithin
    exact hm.mono fun _ hv =>
      coordinate_rightCapInverse_apply n hn p hp hwidth hpos hcrit hbij hv
  obtain ⟨W, _, hW0, hWd, hWG⟩ :=
    exists_local_inverse_right_of_tendsto n hn p htS htSite htCrit hGt hGeq
  have htF' : coordinate ((a + b) / 2) n p (site t) = z := htF
  rw [htF'] at hW0 hWd hWG
  have ht0 : site t ≠ 0 := Complex.exp_ne_zero _
  have hder : HasDerivAt (fun X : ℝ => (sourcePotential n (diskFunction p) (W (z + (X : ℂ)))).re)
      (-(StationaryPhasePolynomial.variation n p (site t)).re) 0 := by
    simpa only [neg_re] using hasDerivAt_re_horizontal
      (hasDerivAt_potential_inverse hn.ne' p hMax hp ht0 htSite htCrit hW0 hWd)
  have hPath : Tendsto (fun X : ℝ => z + (X : ℂ)) (𝓝[Ioi (0 : ℝ)] 0)
      (𝓝[rightHalfPlane] z) := by
    have hc : ContinuousAt (fun X : ℝ => z + (X : ℂ)) 0 :=
      continuousAt_const.add Complex.continuous_ofReal.continuousAt
    have hm : ∀ᶠ X : ℝ in 𝓝[Ioi (0 : ℝ)] 0, 0 < X := self_mem_nhdsWithin
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hm.mono fun _ hX => ?_⟩
    · simpa only [ofReal_zero, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · simpa only [rightHalfPlane, mem_setOf_eq, add_re, ofReal_re, hzre, zero_add] using hX
  refine ⟨t, ht, htF, ?_⟩
  apply hder.hasDerivWithinAt.congr_of_eventuallyEq
  · have hm : ∀ᶠ X : ℝ in 𝓝[Ioi (0 : ℝ)] 0, 0 < X := self_mem_nhdsWithin
    filter_upwards [hm, hPath.eventually hWG] with X hX hWX
    have hzr : z + (X : ℂ) ∈ rightHalfPlane := by
      simpa only [rightHalfPlane, mem_setOf_eq, add_re, ofReal_re, hzre, zero_add] using hX
    rw [if_neg hX.ne']
    have hLine := right_variation_eq_linePoisson n hn p hp i hwidth hpos ha hb hθi hsitei
      hawayL hawayR hnegL hnegR hcrit hbij hsector hpole hsole hzr
    rw [hWX]
    exact hLine.symm
  · simp only [if_true, ofReal_zero, add_zero, hW0, sourcePotential_re_site]
theorem lineTraceOperator_seamVariationTrace_eq_source_exterior
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p)) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi y : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    (hawayL : ∀ t ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site t)
    (hawayR : ∀ t ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site t)
    (hnegL : ∀ t ∈ Ioo a θi, (phaseDeriv n p (site t)).re < 0)
    (hnegR : ∀ t ∈ Ioo θi b, (phaseDeriv n p (site t)).re < 0)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hsector : closure (rightCap (n : ℝ) p a b) ⊆ sector ((a + b) / 2))
    (hpole : site (p.1 i) ∈ closure (rightCap (n : ℝ) p a b))
    (hsole : ∀ j, j ≠ i → site (p.1 j) ∉ closure (rightCap (n : ℝ) p a b))
    (hy : y ∉ Icc ((n : ℝ) * boundaryAngle (n : ℝ) p a)
      ((n : ℝ) * boundaryAngle (n : ℝ) p b)) :
    ∃ t ∈ Ioo a θi ∪ Ioo θi b,
      coordinate ((a + b) / 2) n p (site t) = (y : ℂ) * I ∧
      lineTraceOperator (seamVariationTrace n hn p hp a b) y =
        (StationaryPhasePolynomial.variation n p (site t)).re ∧
      0 < lineTraceOperator (seamVariationTrace n hn p hp a b) y := by
  obtain ⟨t, ht, htF, hder⟩ :=
    hasDerivWithinAt_exterior_lineVariationPoisson n hn p hMax hp i hwidth hpos ha hb hθi
      hsitei hawayL hawayR hnegL hnegR hcrit hbij hsector hpole hsole hy
  let v := seamVariationTrace n hn p hp a b
  let u := variationTrace n hn p hp
  let J := Icc ((n : ℝ) * boundaryAngle (n : ℝ) p a) ((n : ℝ) * boundaryAngle (n : ℝ) p b)
  let P := fun X : ℝ => if X = 0 then 0 else lineVariationPoisson n hn p hp a b ((y : ℂ) * I + (X : ℂ))
  have huc : Continuous u := continuous_variationTrace n hn p hp
  have huT := periodic_variationTrace n hn p hp
  have hT : 2 * Real.pi * (n : ℝ) ≠ 0 :=
    (mul_pos Real.two_pi_pos (Nat.cast_pos.mpr hn)).ne'
  obtain ⟨M, hM⟩ := (huT.isBounded_of_continuous hT huc).exists_norm_le
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_range_self y))
  have hvEq : v = J.indicator u := by
    funext t'
    by_cases ht' : t' ∈ J
    · rw [indicator_of_mem ht']
      change (if t' ∈ J then u t' else 0) = u t'
      exact if_pos ht'
    · rw [indicator_of_notMem ht']
      change (if t' ∈ J then u t' else 0) = 0
      exact if_neg ht'
  have hv : Measurable v := by
    rw [hvEq]
    exact huc.measurable.indicator measurableSet_Icc
  have hvM (t' : ℝ) : ‖v t'‖ ≤ M := by
    rw [hvEq]
    by_cases ht' : t' ∈ J
    · rw [indicator_of_mem ht']
      exact hM _ (mem_range_self t')
    · rw [indicator_of_notMem ht', norm_zero]
      exact hMn
  have hOutside : ∀ᶠ t' in 𝓝 y, t' ∈ Jᶜ := isClosed_Icc.isOpen_compl.mem_nhds hy
  have hvzero : ∀ᶠ t' in 𝓝 y, v t' = 0 :=
    hOutside.mono fun _ ht' => by rw [hvEq, indicator_of_notMem ht']
  have hi := integrable_line_deficit_of_eventually_zero hv hvM hvzero
  have hP0 : P 0 = v y := by simp only [P, if_true, hvzero.self_of_nhds]
  have hP (X : ℝ) (hX : 0 < X) :
      P X = Real.pi⁻¹ * ∫ s : ℝ, X / normSq ((s : ℂ) * I - ((y : ℂ) * I + (X : ℂ))) * v s := by
    simp only [P, if_neg hX.ne', lineVariationPoisson, add_re, mul_I_re, ofReal_im, neg_zero,
      ofReal_re, zero_add, v]
  have hLine := hasDerivWithinAt_linePoisson_of_dividedDifference hv hvM hP0 hP hi
  have he : lineTraceOperator v y = (StationaryPhasePolynomial.variation n p (site t)).re := by
    have hd1 := hder.derivWithin (uniqueDiffWithinAt_Ioi 0)
    have hd2 := hLine.derivWithin (uniqueDiffWithinAt_Ioi 0)
    change derivWithin P (Ioi 0) 0 = _ at hd1
    linarith only [hd1, hd2]
  refine ⟨t, ht, htF, he, ?_⟩
  change 0 < lineTraceOperator v y
  rw [he]
  apply variation_re_pos_off_atoms hn p hMax hp (norm_site t)
  rcases ht with hL | hR
  · exact hawayL t ⟨hL.1.le, hL.2⟩
  · exact hawayR t ⟨hR.1, hR.2.le⟩
theorem variation_im_eq_zero_on_circle {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Shape ι) {w : ℂ} (hw : ‖w‖ = 1) :
    (StationaryPhasePolynomial.variation n p w).im = 0 := by
  rw [variation_eq_firstVariation_on_circle n p hw, ofReal_im]
end Krzyz.BoundaryVariation
namespace Krzyz.Proofs.ActualSourceCapChart
open AtomMotion BoundaryClosed BoundaryCapMap BoundaryVariation
theorem Signs.lineVariation_eq_source_exterior {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {p : Shape ι} {i : ι} {a b c : ℝ} (H : Signs n p i a b c)
    (hn : 0 < n) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i)) {y : ℝ}
    (hy : y ∉ Icc ((n : ℝ) * boundaryAngle (n : ℝ) p a)
      ((n : ℝ) * boundaryAngle (n : ℝ) p b)) :
    ∃ t ∈ Ioo a c ∪ Ioo c b,
      coordinate ((a + b) / 2) n p (site t) = (y : ℂ) * I ∧
      lineTraceOperator (seamVariationTrace n hn p hp a b) y =
        (StationaryPhasePolynomial.variation n p (site t)).re ∧
      0 < lineTraceOperator (seamVariationTrace n hn p hp a b) y := by
  obtain ⟨hpos, ha, hb⟩ := H.radii hn.ne' hp
  have hcrit := (phase_nonzero_in_cap hn.ne' p hMax hp hSite hpos).1
  obtain ⟨hsector, hpole, hsole⟩ := H.closed_cap_geometry hn.ne' hp hSite
  exact lineTraceOperator_seamVariationTrace_eq_source_exterior n hn p hMax hp i
    H.width hpos ha hb ⟨H.left_lt, H.right_lt⟩ H.center H.left_free H.right_free
    H.left_neg H.right_neg hcrit (H.bijective hn hMax hp hSite) hsector hpole hsole hy
end Krzyz.Proofs.ActualSourceCapChart
end Replay_BoundaryVariationExterior
noncomputable section Replay_BoundaryExteriorLineTrace
namespace Krzyz.Proofs.BoundaryExteriorLineTrace
open Filter Set MeasureTheory BoundaryCapMap
open scoped Topology
theorem lineTraceOperator_eq_neg_integral_inverse_square {v : ℝ → ℝ} {y M : ℝ}
    (hv : Measurable v) (hM : ∀ t, ‖v t‖ ≤ M) (hz : ∀ᶠ t in 𝓝 y, v t = 0) :
    lineTraceOperator v y = -(Real.pi⁻¹ * ∫ t : ℝ, v t/(y-t)^2) := by
  obtain ⟨ε,hε,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hz
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM y)
  let F (s : ℝ) := v (y+s)/s^2
  let G (s : ℝ) := v (y-s)/s^2
  have hF : Integrable F := by
    apply integrable_line_dividedDifference (hv.comp (measurable_const.add measurable_id))
      (half_pos hε) (B := 0) le_rfl hM₀
    · intro s hs
      have ht : y+s ∈ Metric.ball y ε := by
        simpa only [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left] using hs.trans_lt (half_lt_self hε)
      change |v (y+s)| ≤ 0 * s^2
      rw [hBall _ ht,abs_zero,zero_mul]
    · exact fun s => hM (y+s)
  have hG : Integrable G := by
    apply integrable_line_dividedDifference (hv.comp (measurable_const.sub measurable_id))
      (half_pos hε) (B := 0) le_rfl hM₀
    · intro s hs
      have ht : y-s ∈ Metric.ball y ε := by
        rw [Metric.mem_ball,Real.dist_eq,show y-s-y = -s by ring,abs_neg]
        exact hs.trans_lt (half_lt_self hε)
      change |v (y-s)| ≤ 0 * s^2
      rw [hBall _ ht,abs_zero,zero_mul]
    · exact fun s => hM (y-s)
  have hEven : (∫ s : ℝ, G s) = ∫ s : ℝ, F s := by
    calc
      _ = ∫ s : ℝ, F (-s) := by simp [F,G,sub_eq_add_neg]
      _ = _ := integral_neg_eq_self F volume
  have hTranslate : (∫ s : ℝ, F s) = ∫ t : ℝ, v t/(y-t)^2 := by
    calc
      _ = ∫ s : ℝ, v (s+y)/(y-(s+y))^2 := by
        apply integral_congr_ae
        filter_upwards with s
        rw [show y-(s+y) = -s by ring,neg_sq,add_comm s y]
      _ = _ := integral_add_right_eq_self (fun t : ℝ => v t/(y-t)^2) y
  have hDeficit : (fun s : ℝ => symmetricDeficit v y s/s^2) =
      fun s => -F s-G s := by
    funext s
    simp only [symmetricDeficit,hz.self_of_nhds,mul_zero,zero_sub,F,G,sub_div,neg_div]
  have hSub : (∫ s : ℝ, -F s-G s) = (∫ s : ℝ, -F s) - ∫ s : ℝ, G s :=
    integral_sub hF.neg hG
  rw [lineTraceOperator,hDeficit,hSub,integral_neg,hEven,hTranslate]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring
end Krzyz.Proofs.BoundaryExteriorLineTrace
end Replay_BoundaryExteriorLineTrace
noncomputable section Replay_BoundaryPeriodIntegral
namespace Krzyz.Proofs.BoundaryPeriodIntegral
open Set MeasureTheory MeasureTheory.Measure
theorem integral_eq_integral_tsum_period_shifts {T : ℝ} (hT : 0 < T) (a : ℝ)
    {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ x : ℝ, f x) = ∫ x in Ioc a (a+T), ∑' j : ℤ, f (x+j*T) := by
  let G := AddSubgroup.zmultiples T
  let J := Ioc a (a+T)
  let γ (j : ℤ) : G := ⟨j • T, ⟨j,rfl⟩⟩
  have hγ : Function.Bijective γ := by
    constructor
    · intro i j he
      exact (zsmul_left_strictMono hT).injective (congrArg Subtype.val he)
    · intro z
      obtain ⟨j,hj⟩ := (AddSubgroup.mem_zmultiples_iff.mp z.property)
      exact ⟨j,Subtype.ext hj⟩
  let E := Equiv.ofBijective γ hγ
  have hFD := isAddFundamentalDomain_Ioc hT a (volume : Measure ℝ)
  have hShift (j : ℤ) (x : ℝ) : (E j) +ᵥ x = x+j*T := by
    change j • T + x = x + j*T
    rw [zsmul_eq_mul,add_comm]
  calc
    _ = ∑' g : G, ∫ x in J, f (g +ᵥ x) := hFD.integral_eq_tsum'' f hf
    _ = ∫ x in J, ∑' g : G, f (g +ᵥ x) := by
      symm
      rw [integral_tsum]
      · exact fun g => (hf.1.comp_quasiMeasurePreserving
          (measurePreserving_vadd g volume).quasiMeasurePreserving).restrict
      · rw [← hFD.lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)]
        exact ne_of_lt hf.2
    _ = ∫ x in J, ∑' j : ℤ, f (x+j*T) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← E.tsum_eq]
      simp only [hShift]
end Krzyz.Proofs.BoundaryPeriodIntegral
end Replay_BoundaryPeriodIntegral
noncomputable section Replay_BoundaryPeriodizedKernel
namespace Krzyz.Proofs.BoundaryPeriodizedKernel
open Complex Set Filter
open scoped Topology
theorem complex_inverse_square_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    (∑' j : ℤ, 1 / (z + j)^2) = (Real.pi : ℂ)^2 / sin ((Real.pi : ℂ)*z)^2 := by
  let P : ℂ := Real.pi
  have hs : sin (P*z) ≠ 0 :=
    sin_pi_mul_ne_zero (UpperHalfPlane.coe_mem_integerComplement ⟨z,hz⟩)
  have hlin : HasDerivAt (fun w : ℂ => P*w) P z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul P
  have hcos := (Complex.hasDerivAt_cos (P*z)).comp z hlin
  have hsin := (Complex.hasDerivAt_sin (P*z)).comp z hlin
  have hder : HasDerivAt (fun w : ℂ => P * cot (P*w)) (-(P^2 / sin (P*z)^2)) z := by
    simp only [cot_eq_cos_div_sin]
    have he : P * ((-cos (P*z) * (cos (P*z)*P) +
        (-sin (P*z)*P) * sin (P*z)) / sin (P*z)^2) =
        -(P^2 / sin (P*z)^2) := by
      rw [← mul_div_assoc]
      have hid := Complex.sin_sq_add_cos_sq (P*z)
      have hn : P * (-cos (P*z) * (cos (P*z)*P) +
          (-sin (P*z)*P) * sin (P*z)) = -(P^2) := by
        linear_combination -(P^2) * hid
      rw [hn,neg_div]
    apply ((hcos.fun_div hsin hs).const_mul P).congr_deriv
    rw [← he]
    simp only [Function.comp_apply]
    ring
  have h := iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow
    (k := 1) (by decide) (show z ∈ UpperHalfPlane.upperHalfPlaneSet from hz)
  rw [iteratedDerivWithin_one, derivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz,
    hder.deriv] at h
  simpa only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, neg_one_mul, neg_inj] using h.symm
theorem inverse_square_integer {x : ℝ} (hx : ∀ j : ℤ, x + j ≠ 0) :
    Summable (fun j : ℤ => 1 / (x+j)^2) ∧
      (∑' j : ℤ, 1 / (x+j)^2) = Real.pi^2 / Real.sin (Real.pi*x)^2 := by
  let f (j : ℤ) (t : ℝ) := (1 : ℂ) / ((x : ℂ)+(t : ℂ)*I+j)^2
  have hs : Summable (fun j : ℤ => 1 / (x+j)^2) := by
    apply Complex.summable_ofReal.mp
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_intCast, Complex.ofReal_inv, one_div, Int.cast_one, one_mul, zpow_ofNat] using
      EisensteinSeries.linear_right_summable (x : ℂ) 1 (k := 2) (by decide)
  have hnonzero (j : ℤ) (t : ℝ) : (x : ℂ)+(t : ℂ)*I+j ≠ 0 := by
    intro he
    apply hx j
    simpa using congrArg Complex.re he
  have hcont (j : ℤ) : Continuous (f j) :=
    continuous_const.div (by fun_prop) (fun t => pow_ne_zero _ (hnonzero j t))
  have hbound (j : ℤ) (t : ℝ) : ‖f j t‖ ≤ 1 / (x+j)^2 := by
    have hRe : |x + (j : ℝ)| ≤ ‖(x : ℂ)+(t : ℂ)*I+j‖ := by
      simpa using Complex.abs_re_le_norm ((x : ℂ)+(t : ℂ)*I+j)
    have hsq : (x+(j : ℝ))^2 ≤ ‖(x : ℂ)+(t : ℂ)*I+j‖^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hRe 2
    change ‖(1 : ℂ) / ((x : ℂ)+(t : ℂ)*I+j)^2‖ ≤ _
    rw [norm_div, norm_one, norm_pow]
    exact one_div_le_one_div_of_le (sq_pos_of_ne_zero (hx j)) hsq
  have hsum := continuous_tsum hcont hs hbound
  let g (t : ℝ) := (Real.pi : ℂ)^2 / sin ((Real.pi : ℂ) * ((x : ℂ)+(t : ℂ)*I))^2
  have hxC : (x : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨j,hj⟩
    apply hx (-j)
    have he : (j : ℝ) = x := by simpa using congrArg Complex.re hj
    simp [← he]
  have hg : ContinuousAt g 0 := by
    apply continuousAt_const.div (by fun_prop)
    simpa [g] using pow_ne_zero 2 (sin_pi_mul_ne_zero hxC)
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (∑' j : ℤ, f j t) = g t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply complex_inverse_square_of_im_pos
    simpa using ht
  have hEq := tendsto_nhds_unique_of_eventuallyEq
    (hsum.continuousAt.continuousWithinAt : ContinuousWithinAt (fun t : ℝ => ∑' j : ℤ, f j t) (Ioi 0) 0)
    (hg.continuousWithinAt : ContinuousWithinAt g (Ioi 0) 0) hnear
  refine ⟨hs, Complex.ofReal_injective ?_⟩
  simpa only [f,g,Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_tsum,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_intCast,
    Complex.ofReal_sin,Complex.ofReal_mul] using hEq
theorem normSq_site_sub_one (t : ℝ) :
    normSq (AtomMotion.site t - 1) = 4 * Real.sin (t/2)^2 := by
  have h := Real.sin_sq_add_cos_sq t
  have hcos := Real.cos_two_mul (t/2)
  rw [show 2*(t/2) = t by ring] at hcos
  simp [AtomMotion.site, normSq_apply]
  nlinarith [Real.sin_sq_add_cos_sq (t/2)]
theorem inverse_square_periodized {q s : ℝ} (hq : 0 < q)
    (hs : ∀ j : ℤ, s + j*(2*Real.pi*q) ≠ 0) :
    Summable (fun j : ℤ => 1 / (s+j*(2*Real.pi*q))^2) ∧
      (∑' j : ℤ, 1 / (s+j*(2*Real.pi*q))^2) =
        1 / (q^2 * normSq (AtomMotion.site (s/q) - 1)) := by
  let T := 2*Real.pi*q
  have hT : 0 < T := by dsimp [T]; positivity
  let x := s/T
  have hScale (j : ℤ) : (x+j) * T = s+j*T := by
    dsimp [x]
    rw [add_mul,div_mul_cancel₀ _ hT.ne']
  have hx (j : ℤ) : x+j ≠ 0 := by
    intro he
    exact hs j (by rw [← hScale,he,zero_mul])
  have hTerm (j : ℤ) : 1 / (s+j*T)^2 = (T^2)⁻¹ * (1 / (x+j)^2) := by
    rw [← hScale,mul_pow]
    field_simp [hT.ne',hx j]
  obtain ⟨hSum,hVal⟩ := inverse_square_integer hx
  refine ⟨(hSum.mul_left (T^2)⁻¹).congr (fun j => (hTerm j).symm),?_⟩
  change (∑' j : ℤ, 1 / (s+j*T)^2) = _
  simp_rw [hTerm,tsum_mul_left,hVal,normSq_site_sub_one]
  have hx' : Real.pi*x = (s/q)/2 := by
    dsimp [x,T]
    field_simp [hq.ne',Real.pi_ne_zero]
  rw [hx']
  have hxC : (x : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨j,hj⟩
    apply hx (-j)
    have he : (j : ℝ) = x := by simpa using congrArg Complex.re hj
    simp [← he]
  have hsine : Real.sin ((s/q)/2) ≠ 0 := by
    rw [← hx']
    intro he
    exact sin_pi_mul_ne_zero hxC (by exact_mod_cast he)
  dsimp [T]
  field_simp [hq.ne',Real.pi_ne_zero,hsine]
  ring
theorem inverse_square_at_half_turn :
    (∑' j : ℤ, 1 / (Real.pi+j*(2*Real.pi))^2) = 1/4 := by
  have h := (inverse_square_periodized (q := 1) (s := Real.pi) one_pos
    (fun j hj => by
      rw [mul_one] at hj
      have hc : ((2*j+1 : ℤ) : ℝ) * Real.pi = 0 := by push_cast; linarith
      have hn : (2*j+1 : ℤ) = 0 := by
        exact_mod_cast (mul_eq_zero.mp hc).resolve_right Real.pi_ne_zero
      omega)).2
  simpa [normSq_site_sub_one,Real.sin_pi_div_two] using h
end Krzyz.Proofs.BoundaryPeriodizedKernel
end Replay_BoundaryPeriodizedKernel
noncomputable section Replay_BoundaryPeriodizedOperator
namespace Krzyz.Proofs.BoundaryPeriodizedOperator
open Set Filter MeasureTheory Complex AtomMotion BoundaryPeriodIntegral BoundaryPeriodizedKernel
open scoped NNReal ENNReal
theorem no_lattice_in_centered_cell {q s : ℝ} (hq : 0 < q)
    (hs : s ∈ Ioc (-(Real.pi*q)) (Real.pi*q)) (hn : s ≠ 0) (j : ℤ) :
    s+j*(2*Real.pi*q) ≠ 0 := by
  intro he
  rcases lt_trichotomy j 0 with hj | hj | hj
  · have hle : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have h := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2*Real.pi*q)
    linarith [hs.2,mul_pos Real.pi_pos hq]
  · apply hn
    simpa only [hj,Int.cast_zero,zero_mul,add_zero] using he
  · have hge : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have h := mul_le_mul_of_nonneg_right hge (by positivity : 0 ≤ 2*Real.pi*q)
    linarith [hs.1,mul_pos Real.pi_pos hq]
theorem centered_integral_eq_periodic {q : ℝ} (hq : 0 < q) {d : ℝ → ℝ}
    (hd : Function.Periodic d (2*Real.pi*q))
    (hi : Integrable (fun s : ℝ => d s / s^2)) :
    (∫ s : ℝ, d s / s^2) =
      (q^2)⁻¹ * (∫ s in Ioc (-(Real.pi*q)) (Real.pi*q),
        d s / normSq (site (s/q) - 1)) := by
  have hT : 0 < 2*Real.pi*q := by positivity
  have hcell : -(Real.pi*q)+2*Real.pi*q = Real.pi*q := by ring
  rw [integral_eq_integral_tsum_period_shifts hT (-(Real.pi*q)) hi, hcell, ← integral_const_mul]
  apply setIntegral_congr_ae measurableSet_Ioc
  filter_upwards [volume.ae_ne (0 : ℝ)] with s hs0 hs
  have hkernel := (inverse_square_periodized hq (no_lattice_in_centered_cell hq hs hs0)).2
  have hsum :
      (∑' j : ℤ, d (s+j*(2*Real.pi*q)) / (s+j*(2*Real.pi*q))^2) =
        d s * (∑' j : ℤ, 1 / (s+j*(2*Real.pi*q))^2) := by
    have hper (j : ℤ) : d (s+j*(2*Real.pi*q)) = d s := hd.int_mul j s
    simp_rw [hper, div_eq_mul_inv, one_mul, tsum_mul_left]
  rw [hsum,hkernel]
  simp only [div_eq_mul_inv, one_mul, mul_inv_rev]
  ring
theorem sum_integrals_of_integrable_absolute_quotient {ι : Type*} [Countable ι]
    {d : ι → ℝ → ℝ} (hm : ∀ i, Measurable (d i))
    (ha : ∀ s : ℝ, Summable fun i => |d i s|)
    (hi : Integrable (fun s : ℝ => (∑' i, |d i s|) / s^2)) :
    HasSum (fun i => ∫ s : ℝ, d i s / s^2)
      (∫ s : ℝ, (∑' i, d i s) / s^2) ∧
    Summable (fun i => ∫ s : ℝ, ‖d i s / s^2‖) := by
  let F (i : ι) (s : ℝ) := d i s / s^2
  have hmeas (i : ι) : Measurable (F i) := (hm i).div (measurable_id.pow_const 2)
  have hnorm (s : ℝ) : (∑' i, ‖F i s‖) = (∑' i, |d i s|) / s^2 := by
    simp_rw [F, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg s), div_eq_mul_inv,
      tsum_mul_right]
  have hsum (s : ℝ) : Summable fun i => ‖F i s‖ := by
    apply ((ha s).mul_right (s^2)⁻¹).congr
    intro i
    change |d i s| * (s^2)⁻¹ = ‖d i s / s^2‖
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg s),div_eq_mul_inv]
  have hF (i : ι) : Integrable (F i) := by
    apply hi.mono' (hmeas i).aestronglyMeasurable
    filter_upwards with s
    rw [← hnorm]
    exact (hsum s).le_tsum i fun j _ => norm_nonneg (F j s)
  have hnormSum : Summable (fun i => ∫ s : ℝ, ‖F i s‖) := by
    have hEnorm (s : ℝ) : (∑' i, ‖F i s‖ₑ) = ENNReal.ofReal (∑' i, ‖F i s‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (F i s)) (hsum s)]
      exact tsum_congr fun i => (ofReal_norm (F i s)).symm
    have hFinite : (∑' i, ∫⁻ s : ℝ, ‖F i s‖ₑ) ≠ ⊤ := by
      rw [← lintegral_tsum (fun i => (hmeas i).enorm.aemeasurable)]
      simp_rw [hEnorm,hnorm]
      exact (ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun s =>
          div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (sq_nonneg s))) ▸ ENNReal.ofReal_ne_top
    have hInt (i : ι) : (∫⁻ s : ℝ, ‖F i s‖ₑ) = ENNReal.ofReal (∫ s : ℝ, ‖F i s‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hF i).norm
        (Eventually.of_forall fun s => norm_nonneg (F i s))]
      exact lintegral_congr fun s => (ofReal_norm (F i s)).symm
    simp_rw [hInt] at hFinite
    have hnonneg (i : ι) : 0 ≤ ∫ s : ℝ, ‖F i s‖ := integral_nonneg fun _ => norm_nonneg _
    let v (i : ι) : ℝ≥0 := ⟨∫ s : ℝ, ‖F i s‖,hnonneg i⟩
    have hcoe (i : ι) : ENNReal.ofReal (∫ s : ℝ, ‖F i s‖) = (v i : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal (hnonneg i)
    simp_rw [hcoe] at hFinite
    have hv : Summable v := ENNReal.tsum_coe_ne_top_iff_summable.1 hFinite
    exact NNReal.summable_coe.mpr hv
  refine ⟨?_,hnormSum⟩
  simpa only [F,div_eq_mul_inv,tsum_mul_right] using
    hasSum_integral_of_summable_integral_norm hF hnormSum
set_option maxHeartbeats 500000 in
theorem hasSum_periodized_centered_operator {ι : Type*} [Countable ι]
    {q : ℝ} (hq : 0 < q) {d : ℝ → ℝ} {e : ι → ℝ → ℝ}
    (hd : Function.Periodic d (2*Real.pi*q))
    (hm : ∀ i, Measurable (e i))
    (he : ∀ s : ℝ, d s = ∑' i, e i s)
    (ha : ∀ s : ℝ, Summable fun i => |e i s|)
    (hi : Integrable (fun s : ℝ => (∑' i, |e i s|) / s^2)) :
    HasSum (fun i => (2*Real.pi)⁻¹ * ∫ s : ℝ, e i s / s^2)
      ((2*Real.pi*q^2)⁻¹ * (∫ s in Ioc (-(Real.pi*q)) (Real.pi*q),
        d s / normSq (site (s/q)-1))) ∧
    Summable (fun i => ∫ s : ℝ, ‖e i s / s^2‖) := by
  obtain ⟨hSum,hAbs⟩ := sum_integrals_of_integrable_absolute_quotient hm ha hi
  have hIntegrable : Integrable (fun s : ℝ => d s / s^2) := by
    rw [show (fun s : ℝ => d s / s^2) = (fun s => (∑' i, e i s) / s^2)
      from funext fun s => congrArg (fun a => a / s^2) (he s)]
    apply hi.mono' ((Measurable.tsum hm).div (measurable_id.pow_const 2)).aestronglyMeasurable
    filter_upwards with s
    change ‖(∑' i, e i s) / s^2‖ ≤ (∑' i, |e i s|) / s^2
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg s)]
    have hNormSum : Summable (fun i => ‖e i s‖) := by
      simpa only [Real.norm_eq_abs] using ha s
    have hNorm : |∑' i, e i s| ≤ ∑' i, |e i s| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun i => e i s) hNormSum
    exact div_le_div_of_nonneg_right hNorm (sq_nonneg s)
  let J := ∫ s in Ioc (-(Real.pi*q)) (Real.pi*q), d s / normSq (site (s/q)-1)
  have hPeriodized : (∫ s : ℝ, d s / s^2) = (q^2)⁻¹ * J :=
    centered_integral_eq_periodic hq hd hIntegrable
  have hInt : (∫ s : ℝ, (∑' i, e i s) / s^2) = ∫ s : ℝ, d s / s^2 :=
    integral_congr_ae (Eventually.of_forall fun s =>
      congrArg (fun v : ℝ => v / s^2) (he s).symm)
  have hCoefficient : (2*Real.pi)⁻¹ * (q^2)⁻¹ = (2*Real.pi*q^2)⁻¹ := by
    exact (mul_inv_rev (q^2) (2*Real.pi)).symm.trans
      (congrArg Inv.inv (mul_comm (q^2) (2*Real.pi)))
  have hValue : (2*Real.pi)⁻¹ * (∫ s : ℝ, (∑' i, e i s) / s^2) =
      (2*Real.pi*q^2)⁻¹ * J := by
    rw [hInt,hPeriodized,← mul_assoc,hCoefficient]
  exact ⟨hValue ▸ hSum.mul_left ((2*Real.pi)⁻¹),hAbs⟩
end Krzyz.Proofs.BoundaryPeriodizedOperator
end Replay_BoundaryPeriodizedOperator
noncomputable section Replay_BoundaryCapPeriodization
namespace Krzyz.Proofs.BoundaryCapPeriodization
open Set MeasureTheory Complex AtomMotion BoundaryCapMap BoundaryPeriodizedOperator
theorem summable_at_one {ι : Type*} (f : ι → ℝ) (j : ι)
    (h : ∀ i, i ≠ j → f i = 0) : Summable f := by
  classical
  exact summable_of_ne_finset_zero (s := {j}) fun i hi => h i (by simpa using hi)
theorem hasSum_centered_line_of_disjoint_traces {ι : Type*} [Countable ι]
    {q y r B M : ℝ} (hq : 0 < q) (hr : 0 < r) (hB : 0 ≤ B) (hM : 0 ≤ M)
    {u : ℝ → ℝ} {g : ι → ℝ → ℝ}
    (hu : Function.Periodic u (2*Real.pi*q)) (hg : ∀ i, Measurable (g i))
    (hU : ∀ t, |u t| ≤ M)
    (hOne : ∀ t, ∃ j, g j t = u t ∧ ∀ i, i ≠ j → g i t = 0)
    (hNear : ∃ j, ∀ t, |t-y| ≤ r → ∀ i, i ≠ j → g i t = 0)
    (hQuad : ∀ s, |s| ≤ r → |symmetricDeficit u y s| ≤ B*s^2) :
    HasSum (fun i => (2*Real.pi)⁻¹ * ∫ s : ℝ, symmetricDeficit (g i) y s / s^2)
      ((2*Real.pi*q^2)⁻¹ * (∫ s in Ioc (-(Real.pi*q)) (Real.pi*q),
        symmetricDeficit u y s / normSq (site (s/q)-1))) ∧
      Summable (fun i => ∫ s : ℝ, ‖symmetricDeficit (g i) y s / s^2‖) := by
  let e (i : ι) := symmetricDeficit (g i) y
  have hsum (t : ℝ) : Summable (fun i => g i t) ∧ Summable (fun i => |g i t|) ∧
      (∑' i, g i t) = u t ∧ (∑' i, |g i t|) = |u t| := by
    obtain ⟨j,hj,hzero⟩ := hOne t
    refine ⟨summable_at_one _ j hzero, summable_at_one _ j ?_, ?_, ?_⟩
    · intro i hi
      rw [hzero i hi,abs_zero]
    · rw [tsum_eq_single j hzero,hj]
    · rw [tsum_eq_single j (fun i hi => by rw [hzero i hi,abs_zero]),hj]
  have hRight (s : ℝ) : (∑' i, e i s) = symmetricDeficit u y s := by
    simp only [e,symmetricDeficit]
    rw [((hsum y).1.mul_left 2 |>.sub (hsum (y+s)).1).tsum_sub (hsum (y-s)).1,
      ((hsum y).1.mul_left 2).tsum_sub (hsum (y+s)).1, tsum_mul_left,
      (hsum y).2.2.1,(hsum (y+s)).2.2.1,(hsum (y-s)).2.2.1]
  have hbound (i : ι) (s : ℝ) :
      |e i s| ≤ 2*|g i y| + |g i (y+s)| + |g i (y-s)| := by
    dsimp [e,symmetricDeficit]
    have h₁ := abs_sub (2*g i y) (g i (y+s))
    rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h₁
    exact (abs_sub _ _).trans (add_le_add h₁ le_rfl)
  have hMaj (s : ℝ) : Summable (fun i => 2*|g i y| + |g i (y+s)| + |g i (y-s)|) :=
    (((hsum y).2.1.mul_left 2).add (hsum (y+s)).2.1).add (hsum (y-s)).2.1
  have heSum (s : ℝ) : Summable (fun i => |e i s|) :=
    (hMaj s).of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => hbound i s)
  let dAbs (s : ℝ) := ∑' i, |e i s|
  have hGlobal (s : ℝ) : |dAbs s| ≤ 4*M := by
    dsimp [dAbs]
    rw [abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)]
    have hle := Summable.tsum_le_tsum (fun i => hbound i s) (heSum s) (hMaj s)
    rw [Summable.tsum_add (((hsum y).2.1.mul_left 2).add (hsum (y+s)).2.1) (hsum (y-s)).2.1,
      Summable.tsum_add ((hsum y).2.1.mul_left 2) (hsum (y+s)).2.1, tsum_mul_left,
      (hsum y).2.2.2,(hsum (y+s)).2.2.2,(hsum (y-s)).2.2.2] at hle
    exact hle.trans (by linarith [hU y,hU (y+s),hU (y-s)])
  have hLocal (s : ℝ) (hs : |s| ≤ r) : |dAbs s| ≤ B*s^2 := by
    obtain ⟨j,hj⟩ := hNear
    have hzero (i : ι) (hi : i ≠ j) : e i s = 0 := by
      have hys : |y+s-y| ≤ r := by simpa only [show y+s-y = s by ring] using hs
      have hym : |y-s-y| ≤ r := by simpa only [show y-s-y = -s by ring,abs_neg] using hs
      simp [e,symmetricDeficit,hj y (by simpa using hr.le) i hi,
        hj (y+s) hys i hi,hj (y-s) hym i hi]
    have hEq : e j s = symmetricDeficit u y s := (tsum_eq_single j hzero).symm.trans (hRight s)
    dsimp [dAbs]
    rw [tsum_eq_single j (fun i hi => by rw [hzero i hi,abs_zero]),abs_abs,hEq]
    exact hQuad s hs
  have hMeas (i : ι) : Measurable (e i) := measurable_symmetricDeficit (hg i) y
  have hAbs : Integrable (fun s => dAbs s / s^2) :=
    integrable_line_dividedDifference (Measurable.tsum fun i => continuous_abs.measurable.comp (hMeas i))
      hr hB (by positivity) hLocal hGlobal
  have hPeriodic : Function.Periodic (symmetricDeficit u y) (2*Real.pi*q) := by
    intro s
    have hPlus : y+(s+2*Real.pi*q) = y+s+2*Real.pi*q := by ring
    have hMinus : y-(s+2*Real.pi*q) = (y-s)-2*Real.pi*q := by ring
    simp only [symmetricDeficit,hPlus,hMinus,hu (y+s),hu.sub_eq (y-s)]
  exact hasSum_periodized_centered_operator hq hPeriodic hMeas
    (fun s => (hRight s).symm) heSum hAbs
end Krzyz.Proofs.BoundaryCapPeriodization
end Replay_BoundaryCapPeriodization
noncomputable section Replay_BoundaryCapSupportPeriodization
namespace Krzyz.Proofs.BoundaryCapSupportPeriodization
open Filter Set MeasureTheory Complex AtomMotion BoundaryCapMap BoundaryCapPeriodization
  BoundaryClosed BoundaryTrace
open scoped Topology
def shiftedCut {ι : Type*} (T : ℝ) (u : ℝ → ℝ) (L R : ι → ℝ)
    (j : ι × ℤ) (t : ℝ) : ℝ :=
  if t+j.2*T ∈ Ioo (L j.1) (R j.1) then u (t+j.2*T) else 0
theorem symmetricDeficit_shiftedCut {ι : Type*}
    (T : ℝ) (u : ℝ → ℝ) (L R : ι → ℝ) (i : ι) (j : ℤ)
    (y s : ℝ) :
    symmetricDeficit (shiftedCut T u L R (i,j)) y s =
      symmetricDeficit (shiftedCut T u L R (i,0)) (y+j*T) s := by
  have hp : y+s+j*T = y+j*T+s := by ring
  have hm : y-s+j*T = y+j*T-s := by ring
  simp only [symmetricDeficit,shiftedCut,Int.cast_zero,zero_mul,add_zero,hp,hm]
theorem shiftedCut_eq_closed_of_endpoints_zero {ι : Type*}
    {T : ℝ} {u : ℝ → ℝ} {L R : ι → ℝ}
    (hL : ∀ i, u (L i) = 0) (hR : ∀ i, u (R i) = 0)
    (j : ι × ℤ) (t : ℝ) :
    shiftedCut T u L R j t =
      if t+j.2*T ∈ Icc (L j.1) (R j.1) then u (t+j.2*T) else 0 := by
  unfold shiftedCut
  by_cases ho : t+j.2*T ∈ Ioo (L j.1) (R j.1)
  · rw [if_pos ho,if_pos (Ioo_subset_Icc_self ho)]
  rw [if_neg ho]
  by_cases hc : t+j.2*T ∈ Icc (L j.1) (R j.1)
  · rw [if_pos hc]
    by_cases he : L j.1 = t+j.2*T
    · rw [← he,hL]
    · have hleft := lt_of_le_of_ne hc.1 he
      have hright : t+j.2*T = R j.1 :=
        le_antisymm hc.2 (le_of_not_gt fun hh => ho ⟨hleft,hh⟩)
      rw [hright,hR]
  · rw [if_neg hc]
theorem lifted_period_unique {T cut t : ℝ} (hT : 0 < T) {j k : ℤ}
    (hj : t+j*T ∈ Ico cut (cut+T)) (hk : t+k*T ∈ Ico cut (cut+T)) : j = k := by
  obtain ⟨w,_,hw⟩ := existsUnique_add_zsmul_mem_Ico hT t cut
  exact (hw j (by simpa only [zsmul_eq_mul] using hj)).trans
    (hw k (by simpa only [zsmul_eq_mul] using hk)).symm
theorem shifted_membership_unique {ι : Type*} {T cut : ℝ} (hT : 0 < T)
    {L R : ι → ℝ} (hInside : ∀ i, Ioo (L i) (R i) ⊆ Ico cut (cut+T))
    (hDisj : Pairwise fun i j => Disjoint (Ioo (L i) (R i)) (Ioo (L j) (R j)))
    {t : ℝ} {j k : ι × ℤ}
    (hj : t+j.2*T ∈ Ioo (L j.1) (R j.1)) (hk : t+k.2*T ∈ Ioo (L k.1) (R k.1)) :
    j = k := by
  have hshift := lifted_period_unique hT (hInside _ hj) (hInside _ hk)
  refine Prod.ext ?_ hshift
  by_contra hne
  exact Set.disjoint_left.mp (hDisj hne) hj (by simpa only [hshift] using hk)
theorem closed_lift_separation {ι : Type*} {T cut : ℝ} (hT : 0 < T)
    {L R : ι → ℝ} (hInside : ∀ i, cut < L i ∧ R i < cut+T)
    (hSep : ∀ i j, i ≠ j → R i < L j ∨ R j < L i)
    (i j : ι) (k : ℤ) (hne : i ≠ j ∨ k ≠ 0) :
    ∃ δ > 0, ∀ x ∈ Icc (L i) (R i), ∀ s ∈ Icc (L j) (R j),
      δ ≤ |x+k*T-s| := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hshift := mul_le_mul_of_nonneg_right hk' hT.le
    have hδ : 0 < L j+T-R i := by linarith [(hInside j).1,(hInside i).2]
    refine ⟨L j+T-R i,hδ,?_⟩
    intro x hx s hs
    rw [abs_of_nonpos (show x+k*T-s ≤ 0 by linarith [hx.2,hs.1])]
    linarith [hx.2,hs.1]
  · have hne' : i ≠ j := hne.resolve_right (by simp [hk])
    rcases hSep i j hne' with hij | hji
    · refine ⟨L j-R i,sub_pos.mpr hij,?_⟩
      intro x hx s hs
      simp only [hk,Int.cast_zero,zero_mul,add_zero]
      rw [abs_of_nonpos (show x-s ≤ 0 by linarith [hx.2,hs.1])]
      linarith [hx.2,hs.1]
    · refine ⟨L i-R j,sub_pos.mpr hji,?_⟩
      intro x hx s hs
      simp only [hk,Int.cast_zero,zero_mul,add_zero]
      rw [abs_of_nonneg (show 0 ≤ x-s by linarith [hx.1,hs.2])]
      linarith [hx.1,hs.2]
  · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hshift := mul_le_mul_of_nonneg_right hk' hT.le
    have hδ : 0 < L i+T-R j := by linarith [(hInside i).1,(hInside j).2]
    refine ⟨L i+T-R j,hδ,?_⟩
    intro x hx s hs
    rw [abs_of_nonneg (show 0 ≤ x+k*T-s by linarith [hx.1,hs.2])]
    linarith [hx.1,hs.2]
theorem uniform_closed_lift_separation {ι : Type*} [Fintype ι]
    {T cut : ℝ} (hT : 0 < T) {L R : ι → ℝ}
    (hInside : ∀ i, cut < L i ∧ R i < cut+T)
    (hSep : ∀ i j, i ≠ j → R i < L j ∨ R j < L i) (i : ι) :
    ∃ δ > 0, ∀ j (k : ℤ), i ≠ j ∨ k ≠ 0 →
      ∀ x ∈ Icc (L i) (R i), ∀ s ∈ Icc (L j) (R j), δ ≤ |x+k*T-s| := by
  classical
  have hFinite (j : ι) : ∃ d > 0, i ≠ j →
      ∀ x ∈ Icc (L i) (R i), ∀ s ∈ Icc (L j) (R j), d ≤ |x-s| := by
    by_cases h : i = j
    · exact ⟨1,one_pos,fun h' => (h' h).elim⟩
    · obtain ⟨d,hd,hGap⟩ := closed_lift_separation hT hInside hSep i j 0 (Or.inl h)
      exact ⟨d,hd,fun _ x hx s hs => by simpa using hGap x hx s hs⟩
  choose d hd hGap using hFinite
  let D := Finset.univ.image d
  have hD : D.Nonempty := ⟨d i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩
  let m := D.min' hD
  have hm : 0 < m := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (D.min'_mem hD)
    change 0 < D.min' hD
    rw [← hj]
    exact hd j
  let δ := min m (min (L i-cut) (cut+T-R i))
  have hδ : 0 < δ := lt_min hm (lt_min (sub_pos.mpr (hInside i).1)
    (sub_pos.mpr (hInside i).2))
  refine ⟨δ,hδ,?_⟩
  intro j k hne x hx s hs
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hshift := mul_le_mul_of_nonneg_right hk' hT.le
    have hb : δ ≤ cut+T-R i :=
      (min_le_right m (min (L i-cut) (cut+T-R i))).trans (min_le_right (L i-cut) (cut+T-R i))
    rw [abs_of_nonpos (show x+k*T-s ≤ 0 by linarith [hx.2,hs.1,(hInside j).1])]
    linarith [hx.2,hs.1,(hInside j).1]
  · have hne' : i ≠ j := hne.resolve_right (by simp [hk])
    have hmj : m ≤ d j := D.min'_le _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩)
    have hle : δ ≤ |x-s| := ((min_le_left m _).trans hmj).trans (hGap j hne' x hx s hs)
    simpa [hk] using hle
  · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hshift := mul_le_mul_of_nonneg_right hk' hT.le
    have hb : δ ≤ L i-cut :=
      (min_le_right m (min (L i-cut) (cut+T-R i))).trans (min_le_left (L i-cut) (cut+T-R i))
    rw [abs_of_nonneg (show 0 ≤ x+k*T-s by linarith [hx.1,hs.2,(hInside j).2])]
    linarith [hx.1,hs.2,(hInside j).2]
theorem hasSum_periodized_cuts {ι : Type*} [Fintype ι] [Nonempty ι]
    {q cut y B M : ℝ} (hq : 0 < q) (hB : 0 ≤ B) (hM : 0 ≤ M)
    {u : ℝ → ℝ} (huM : Measurable u) (hu : Function.Periodic u (2*Real.pi*q))
    (hU : ∀ t, |u t| ≤ M)
    {L R : ι → ℝ}
    (hInside : ∀ i, Ioo (L i) (R i) ⊆ Ico cut (cut+2*Real.pi*q))
    (hDisj : Pairwise fun i j => Disjoint (Ioo (L i) (R i)) (Ioo (L j) (R j)))
    (hZero : ∀ t ∈ Ico cut (cut+2*Real.pi*q),
      (∀ i, t ∉ Ioo (L i) (R i)) → u t = 0)
    (hY : (∃ j : ι × ℤ, y+j.2*(2*Real.pi*q) ∈ Ioo (L j.1) (R j.1)) ∨
      u =ᶠ[𝓝 y] (fun _ => 0))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hQuad : ∀ s, |s| ≤ ρ → |symmetricDeficit u y s| ≤ B*s^2) :
    HasSum (fun j : ι × ℤ => (2*Real.pi)⁻¹ * ∫ s : ℝ,
      symmetricDeficit (shiftedCut (2*Real.pi*q) u L R j) y s / s^2)
      ((2*Real.pi*q^2)⁻¹ * (∫ s in Ioc (-(Real.pi*q)) (Real.pi*q),
        symmetricDeficit u y s / normSq (site (s/q)-1))) ∧
      Summable (fun j : ι × ℤ => ∫ s : ℝ,
        ‖symmetricDeficit (shiftedCut (2*Real.pi*q) u L R j) y s / s^2‖) := by
  classical
  let T := 2*Real.pi*q
  have hT : 0 < T := by dsimp [T]; positivity
  let g := shiftedCut T u L R
  have hMeas (j : ι × ℤ) : Measurable (g j) := by
    apply Measurable.ite
    · exact (measurable_id.add measurable_const) measurableSet_Ioo
    · exact huM.comp (measurable_id.add measurable_const)
    · exact measurable_const
  have hOne (t : ℝ) : ∃ j, g j t = u t ∧ ∀ i, i ≠ j → g i t = 0 := by
    obtain ⟨k,hk,_⟩ := existsUnique_add_zsmul_mem_Ico hT t cut
    have hx : t+k*T ∈ Ico cut (cut+T) := by simpa only [zsmul_eq_mul] using hk
    by_cases ht : u t = 0
    · have hz (j : ι × ℤ) : g j t = 0 := by
        dsimp [g,shiftedCut]
        rw [hu.int_mul j.2 t,ht]
        split <;> rfl
      exact ⟨⟨Classical.choice inferInstance,0⟩,by rw [hz,ht],fun i _ => hz i⟩
    · have ht' : u (t+k*T) ≠ 0 := by rwa [hu.int_mul k t]
      obtain ⟨i,hi⟩ : ∃ i, t+k*T ∈ Ioo (L i) (R i) := by
        by_contra! he
        exact ht' (hZero _ hx he)
      let j : ι × ℤ := (i,k)
      refine ⟨j,?_,?_⟩
      · change (if t+k*T ∈ Ioo (L i) (R i) then u (t+k*T) else 0) = u t
        rw [if_pos hi,hu.int_mul k t]
      · intro i' hne
        apply if_neg
        intro he
        exact hne (shifted_membership_unique hT hInside hDisj he (show
          t+j.2*T ∈ Ioo (L j.1) (R j.1) from hi))
  rcases hY with ⟨j,hj⟩ | hLocal
  · let leftMargin := (y+j.2*T-L j.1)/2
    let rightMargin := (R j.1-(y+j.2*T))/2
    let r := min ρ (min leftMargin rightMargin)
    have hr : 0 < r := lt_min hρ (lt_min (half_pos (sub_pos.mpr hj.1))
      (half_pos (sub_pos.mpr hj.2)))
    have hNear : ∃ j, ∀ t, |t-y| ≤ r → ∀ i, i ≠ j → g i t = 0 := by
      refine ⟨j,?_⟩
      intro t ht i hij
      have hL : r ≤ (y+j.2*T-L j.1)/2 :=
        (min_le_right ρ (min leftMargin rightMargin)).trans (min_le_left leftMargin rightMargin)
      have hR : r ≤ (R j.1-(y+j.2*T))/2 :=
        (min_le_right ρ (min leftMargin rightMargin)).trans (min_le_right leftMargin rightMargin)
      have ht' : t+j.2*T ∈ Ioo (L j.1) (R j.1) := by
        have h := abs_le.mp ht
        exact ⟨by linarith [h.1,hL,hj.1],by linarith [h.2,hR,hj.2]⟩
      apply if_neg
      intro hi
      exact hij (shifted_membership_unique hT hInside hDisj hi ht')
    exact hasSum_centered_line_of_disjoint_traces hq hr hB hM hu hMeas hU hOne hNear
      (fun s hs => hQuad s (hs.trans (min_le_left _ _)))
  · obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff_ball.mp hLocal
    let r := min ρ (δ/2)
    have hr : 0 < r := lt_min hρ (half_pos hδ)
    have hNear : ∃ j, ∀ t, |t-y| ≤ r → ∀ i, i ≠ j → g i t = 0 := by
      refine ⟨(Classical.choice inferInstance,0),?_⟩
      intro t ht i _
      have htball : t ∈ Metric.ball y δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact (ht.trans (min_le_right ρ (δ/2))).trans_lt (half_lt_self hδ)
      have hz : u t = 0 := hball t htball
      dsimp [g,shiftedCut]
      rw [hu.int_mul i.2 t,hz]
      split <;> rfl
    exact hasSum_centered_line_of_disjoint_traces hq hr hB hM hu hMeas hU hOne hNear
      (fun s hs => hQuad s (hs.trans (min_le_left _ _)))
theorem hasSum_radial_of_physical_partition {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {cut : ℝ} {L R c : ι → ℝ}
    (hSigns : ∀ i, ActualSourceCapChart.Signs n p i (L i) (R i) (c i))
    (hInside : ∀ i, let A := fun t => (n : ℝ) * boundaryAngle (n : ℝ) p t
      Ioo (A (L i)) (A (R i)) ⊆ Ico (A cut) (A cut+2*Real.pi*(n : ℝ)))
    (hDisj : let A := fun t => (n : ℝ) * boundaryAngle (n : ℝ) p t
      Pairwise fun i j => Disjoint (Ioo (A (L i)) (A (R i))) (Ioo (A (L j)) (A (R j))))
    (hZero : let A := fun t => (n : ℝ) * boundaryAngle (n : ℝ) p t
      ∀ t ∈ Ico (A cut) (A cut+2*Real.pi*(n : ℝ)),
        (∀ i, t ∉ Ioo (A (L i)) (A (R i))) →
        scaledTrace (Nat.cast_pos.mpr hn) p hp t = 0)
    (i : ι) {θ : ℝ} (hθ : θ ∈ Ioo (L i) (R i)) :
    let q := (n : ℝ)
    let A := fun t => q * boundaryAngle q p t
    let y := A θ
    let u := scaledTrace (q := q) (Nat.cast_pos.mpr hn) p hp
    let g := shiftedCut (2*Real.pi*q) u (A ∘ L) (A ∘ R)
    HasSum (fun j : ι × ℤ => (2*Real.pi)⁻¹ * ∫ s : ℝ, symmetricDeficit (g j) y s / s^2)
      ((2*Real.pi*q^2)⁻¹ * (∫ s in Ioc (-(Real.pi*q)) (Real.pi*q),
        symmetricDeficit u y s / normSq (site (s/q)-1))) ∧
    Summable (fun j : ι × ℤ => ∫ s : ℝ, ‖symmetricDeficit (g j) y s / s^2‖) := by
  dsimp only
  let q := (n : ℝ)
  let A := fun t => q * boundaryAngle q p t
  have hq : 0 < q := Nat.cast_pos.mpr hn
  let u := scaledTrace hq p hp
  have hu := continuous_scaledTrace hq p hp
  have huT := periodic_scaledTrace hq p hp
  have hT : 0 < 2*Real.pi*q := by positivity
  obtain ⟨M,hM⟩ := (huT.isBounded_of_continuous hT.ne' hu).exists_norm_le
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_range_self (0 : ℝ)))
  have hU (t : ℝ) : |u t| ≤ M := hM _ (mem_range_self t)
  have hMono : StrictMono A := fun _ _ ht =>
    mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp ht) hq
  let H := hSigns i
  have hPos := (H.radii hn.ne' hp).1
  obtain ⟨hCrit,hReg⟩ :=
    ActualSourceCapChart.phase_nonzero_in_cap hn.ne' p hMax hp hSite hPos
  obtain ⟨r,B,hr,hB,hQuad⟩ := exists_local_symmetric_quadratic_scaledTrace
    n hn p hp H.width hPos hθ hCrit (H.bijective hn hMax hp hSite) (hReg θ hθ)
  have hy : A θ ∈ Ioo (A (L i)) (A (R i)) := ⟨hMono hθ.1,hMono hθ.2⟩
  exact hasSum_periodized_cuts hq hB hMn hu.measurable huT hU hInside hDisj hZero
    (Or.inl ⟨(i,0),by simpa using hy⟩) hr hQuad
end Krzyz.Proofs.BoundaryCapSupportPeriodization
end Replay_BoundaryCapSupportPeriodization
noncomputable section Replay_ActualIntervalRadialResponse
namespace Krzyz.Proofs.ActualIntervalRadialResponse
open Filter Set MeasureTheory AtomMotion BoundaryCapMap BoundaryClosed BoundaryTrace
  BoundaryExteriorLineTrace BoundaryPeriodizedOperator BoundaryCapSupportPeriodization
  ActualSourceCapChart
open scoped Topology
theorem exterior_gap_of_periodic_partition {ι : Type*} [Fintype ι]
    {T cut : ℝ} (hT : 0 < T) {L R : ι → ℝ}
    (hInside : ∀ j, cut < L j ∧ R j < cut+T)
    (hSep : ∀ i j, i ≠ j → R i < L j ∨ R j < L i)
    {u : ℝ → ℝ} (hPer : Function.Periodic u T)
    (hZero : ∀ t ∈ Ico cut (cut+T), (∀ j, t ∉ Ioo (L j) (R j)) → u t = 0)
    (i : ι) (hOrd : L i ≤ R i) :
    ∃ ε > 0, ∀ t, u t - (if t ∈ Icc (L i) (R i) then u t else 0) ≠ 0 →
      t ≤ L i-ε ∨ R i+ε ≤ t := by
  obtain ⟨ε, hε, hgap⟩ := uniform_closed_lift_separation hT hInside hSep i
  refine ⟨ε, hε, ?_⟩
  intro t ht
  have htOut : t ∉ Icc (L i) (R i) := by
    intro hm
    exact ht (by simp [hm])
  have htU : u t ≠ 0 := by simpa [htOut] using ht
  obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico hT t cut
  have hwin : t+k*T ∈ Ico cut (cut+T) := by simpa only [zsmul_eq_mul] using hk
  have hcap : ∃ j, t+k*T ∈ Ioo (L j) (R j) := by
    by_contra! hz
    exact htU ((hPer.int_mul k t).symm.trans (hZero _ hwin hz))
  obtain ⟨j, hj⟩ := hcap
  have hOther : i ≠ j ∨ k ≠ 0 := by
    by_contra! he
    obtain ⟨rfl, rfl⟩ := he
    have ht' : t ∈ Ioo (L i) (R i) := by simpa using hj
    exact htOut ⟨ht'.1.le, ht'.2.le⟩
  have hdist (x : ℝ) (hx : x ∈ Icc (L i) (R i)) : ε ≤ |x-t| := by
    have hd := hgap j k hOther x hx (t+k*T) ⟨hj.1.le, hj.2.le⟩
    rw [show x+k*T-(t+k*T) = x-t by ring] at hd
    exact hd
  by_cases h : t < L i
  · left
    have hd := hdist (L i) ⟨le_rfl,hOrd⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h.le)] at hd
    linarith
  · right
    have hb : R i < t := lt_of_not_ge fun hb => htOut ⟨le_of_not_gt h,hb⟩
    have hd := hdist (R i) ⟨hOrd,le_rfl⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hb.le)] at hd
    linarith
theorem two_lineTraceOperator_cut_eq_exterior {q y M : ℝ} (hq : 0 < q)
    {u v : ℝ → ℝ} (hT : Function.Periodic u (2*Real.pi*q))
    (heMeas : Measurable (fun t => u t-v t))
    (heBound : ∀ t, ‖u t-v t‖ ≤ M)
    (heZero : ∀ᶠ t in 𝓝 y, u t-v t = 0)
    (huI : Integrable (fun s : ℝ => symmetricDeficit u y s / s^2))
    (hvI : Integrable (fun s : ℝ => symmetricDeficit v y s / s^2))
    (hWeld : weldedTraceOperator q u v y = 1) :
    2 * lineTraceOperator v y =
      1 + Real.pi⁻¹ * ∫ t : ℝ, (u t-v t)/(y-t)^2 := by
  have hPer : Function.Periodic (symmetricDeficit u y) (2*Real.pi*q) := by
    intro s
    unfold symmetricDeficit
    have hp : y + (s+2*Real.pi*q) = (y+s)+(2*Real.pi*q) := by ring
    have hm : y - (s+2*Real.pi*q) + (2*Real.pi*q) = y-s := by ring
    calc
      _ = 2*u y - u ((y+s)+2*Real.pi*q) - u (y-(s+2*Real.pi*q)) := by rw [hp]
      _ = 2*u y - u (y+s) - u (y-s) := by
        rw [hT (y+s)]
        have hterm : u (y-(s+2*Real.pi*q)) = u (y-s) :=
          (hT _).symm.trans (congrArg u hm)
        rw [hterm]
  have hUnfold := centered_integral_eq_periodic hq hPer huI
  have hSum : lineTraceOperator u y + lineTraceOperator v y = 1 := by
    unfold lineTraceOperator
    rw [hUnfold]
    unfold weldedTraceOperator at hWeld
    rw [show (2*Real.pi*q^2)⁻¹ = (2*Real.pi)⁻¹*(q^2)⁻¹ by rw [mul_inv_rev, mul_comm]] at hWeld
    rw [← mul_assoc]
    exact hWeld
  have hLinear : lineTraceOperator (fun t => u t-v t) y =
      lineTraceOperator u y - lineTraceOperator v y := by
    unfold lineTraceOperator
    have hδ (s : ℝ) : symmetricDeficit (fun t => u t-v t) y s / s^2 =
        symmetricDeficit u y s / s^2 - symmetricDeficit v y s / s^2 := by
      simp only [symmetricDeficit, ← sub_div]
      ring
    simp_rw [hδ]
    rw [integral_sub huI hvI, mul_sub]
  have hExt := lineTraceOperator_eq_neg_integral_inverse_square heMeas heBound heZero
  linarith only [hSum,hLinear,hExt]
theorem actual_interval_radial_response {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {cut : ℝ} {L R c : ι → ℝ}
    (hSigns : ∀ i, ActualSourceCapChart.Signs n p i (L i) (R i) (c i))
    (hInside : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      ∀ i, A cut < A (L i) ∧ A (R i) < A cut+2*Real.pi*(n : ℝ))
    (hSep : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      ∀ i j, i ≠ j → A (R i) < A (L j) ∨ A (R j) < A (L i))
    (hZero : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      ∀ t ∈ Ico (A cut) (A cut+2*Real.pi*(n : ℝ)),
        (∀ i, t ∉ Ioo (A (L i)) (A (R i))) →
        scaledTrace (Nat.cast_pos.mpr hn) p hp t = 0)
    (i : ι) :
    let q := (n : ℝ)
    let A := fun t => q*boundaryAngle q p t
    let u := scaledTrace (Nat.cast_pos.mpr hn) p hp
    let a := A (L i)
    let b := A (R i)
    let v := fun t => if t ∈ Icc a b then u t else 0
    let e := fun t => u t-v t
    a < b ∧ Continuous v ∧ (∀ t, t ∉ Ioo a b → v t = 0) ∧
    Measurable e ∧ (∃ M, ∀ t, ‖e t‖ ≤ M) ∧ (∀ t, 0 ≤ e t) ∧
      (∃ ε > 0, ∀ t, e t ≠ 0 → t ≤ a-ε ∨ b+ε ≤ t) ∧
      ∀ y ∈ Ioo a b, Integrable (fun s : ℝ => symmetricDeficit v y s / s^2) ∧
        2*lineTraceOperator v y = 1 + Real.pi⁻¹ * ∫ t : ℝ, e t/(y-t)^2 := by
  dsimp only
  let q := (n : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr hn
  let A := fun t => q*boundaryAngle q p t
  let u := scaledTrace hq p hp
  let a := A (L i)
  let b := A (R i)
  let v := fun t => if t ∈ Icc a b then u t else 0
  let e := fun t => u t-v t
  have hT : 0 < 2*Real.pi*q := by positivity
  have hu := continuous_scaledTrace hq p hp
  have huT := periodic_scaledTrace hq p hp
  have hv : Measurable v := Measurable.ite measurableSet_Icc hu.measurable measurable_const
  have hem : Measurable e := hu.measurable.sub hv
  obtain ⟨M, hM⟩ := (huT.isBounded_of_continuous hT.ne' hu).exists_norm_le
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_range_self (0 : ℝ)))
  have huM (t : ℝ) : ‖u t‖ ≤ M := hM _ (mem_range_self t)
  have heM (t : ℝ) : ‖e t‖ ≤ M := by
    change ‖u t-(if t ∈ Icc a b then u t else 0)‖ ≤ M
    by_cases ht : t ∈ Icc a b
    · rw [if_pos ht,sub_self,norm_zero]
      exact hMn
    · rw [if_neg ht,sub_zero]
      exact huM t
  have heN (t : ℝ) : 0 ≤ e t := by
    change 0 ≤ u t-(if t ∈ Icc a b then u t else 0)
    by_cases ht : t ∈ Icc a b
    · simpa only [if_pos ht,sub_self] using (le_refl (0 : ℝ))
    · rw [if_neg ht,sub_zero]
      exact logTrace_nonneg hq p hp (t/q)
  have hab : a < b := mul_lt_mul_of_pos_left
    (strictMono_boundaryAngle hq p hp ((hSigns i).left_lt.trans (hSigns i).right_lt)) hq
  have hEnd : u a = 0 ∧ u b = 0 := by
    obtain ⟨_,hl,hr⟩ := (hSigns i).radii hn.ne' hp
    constructor
    · change scaledTrace hq p hp (q*boundaryAngle q p (L i)) = 0
      rw [scaledTrace_at_boundaryAngle,hl,mul_zero]
    · change scaledTrace hq p hp (q*boundaryAngle q p (R i)) = 0
      rw [scaledTrace_at_boundaryAngle,hr,mul_zero]
  have hvC : Continuous v := by
    change Continuous ((Icc a b).piecewise u (fun _ => 0))
    apply Continuous.piecewise _ hu continuous_const
    intro y hy
    rw [frontier_Icc hab.le] at hy
    rcases (show y = a ∨ y = b by simpa using hy) with rfl | rfl
    · exact hEnd.1
    · exact hEnd.2
  have hv₀ (y : ℝ) (hy : y ∉ Ioo a b) : v y = 0 := by
    by_cases hy' : y ∈ Icc a b
    · rw [show v y = u y from if_pos hy']
      by_cases ha : y = a
      · exact ha.symm ▸ hEnd.1
      · have hb : y = b := by
          by_contra h
          exact hy ⟨lt_of_le_of_ne hy'.1 (Ne.symm ha),lt_of_le_of_ne hy'.2 h⟩
        exact hb.symm ▸ hEnd.2
    · exact if_neg hy'
  refine ⟨hab,hvC,hv₀,hem, ⟨M,heM⟩, heN,
    exterior_gap_of_periodic_partition hT (L := A ∘ L) (R := A ∘ R)
      hInside hSep huT hZero i hab.le, ?_⟩
  intro y hy
  change y ∈ Ioo a b at hy
  have heZero : ∀ᶠ t in 𝓝 y, e t = 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact sub_eq_zero.mpr (if_pos (show t ∈ Icc a b from ⟨ht.1.le,ht.2.le⟩)).symm
  have hW := (hSigns i).welded_scaledTrace_eq_one hn hMax hp hSite hy
  have hy' := hy
  change y ∈ Ioo (q*boundaryAngle q p (L i)) (q*boundaryAngle q p (R i)) at hy'
  rw [← image_scaledBoundaryAngle_Ioo hq p hp (L i) (R i)] at hy'
  obtain ⟨θ,hθ,rfl⟩ := hy'
  obtain ⟨hpos,_,_⟩ := (hSigns i).radii hn.ne' hp
  obtain ⟨hcrit,hregular⟩ := phase_nonzero_in_cap hn.ne' p hMax hp hSite hpos
  obtain ⟨ε,B,hε,hB,hquad⟩ := exists_local_symmetric_quadratic_scaledTrace n hn p hp
    (hSigns i).width hpos hθ hcrit ((hSigns i).bijective hn hMax hp hSite) (hregular θ hθ)
  have huI : Integrable (fun s : ℝ => symmetricDeficit u (A θ) s / s^2) :=
    integrable_line_dividedDifference (measurable_symmetricDeficit hu.measurable _) hε hB
      (by positivity : 0 ≤ 4*M) hquad (abs_symmetricDeficit_le huM _)
  have hvI : Integrable (fun s : ℝ => symmetricDeficit v (A θ) s / s^2) :=
    integrable_seam_line_trace_dividedDifference_of_quadratic hq p hp hy hε hB hquad
  exact ⟨hvI,two_lineTraceOperator_cut_eq_exterior hq huT hem heM heZero huI hvI hW⟩
end Krzyz.Proofs.ActualIntervalRadialResponse
end Replay_ActualIntervalRadialResponse
noncomputable section Replay_HalfPlaneLinePoissonBoundary
namespace Krzyz.Proofs.HalfPlaneLinePoissonBoundary
open Complex Filter Set MeasureTheory BoundaryCapMap
open scoped Topology
theorem tendsto_zero_of_inverse_norm_bound {F : ℂ → ℂ} (w : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ z ∈ rightHalfPlane, ‖F z‖ ≤ C / ‖z-w‖) :
    Tendsto F ((Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 rightHalfPlane) (𝓝 0) := by
  let L := (Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 rightHalfPlane
  have hHalf : ∀ᶠ z in L, z ∈ rightHalfPlane :=
    (show ∀ᶠ z in 𝓟 rightHalfPlane, z ∈ rightHalfPlane from mem_principal_self _).filter_mono inf_le_right
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := ‖w‖ + (C+1)/ε
  have hLarge : ∀ᶠ z : ℂ in Filter.comap (norm : ℂ → ℝ) atTop, M < ‖z‖ := by
    apply eventually_comap.mpr
    exact (eventually_gt_atTop M).mono fun y hy z hz => hz.symm ▸ hy
  filter_upwards [hHalf, hLarge.filter_mono (show L ≤ _ from inf_le_left)] with z hz hNorm
  have hGap : (C+1)/ε < ‖z-w‖ := by
    have hsub := norm_sub_norm_le z w
    change ‖w‖ + (C+1)/ε < ‖z‖ at hNorm
    linarith only [hsub,hNorm]
  have hB : 0 < ‖z-w‖ := (div_pos (by linarith only [hC]) hε).trans hGap
  have hεBound : C < ε * ‖z-w‖ := by
    have he := (div_lt_iff₀ hε).mp hGap
    linarith only [he, mul_comm ε ‖z-w‖]
  rw [dist_zero_right]
  exact (hBound z hz).trans_lt ((div_lt_iff₀ hB).mpr (by simpa only [mul_comm ε ‖z-w‖] using hεBound))
theorem re_eq_linePoisson_of_axis_limits {F : ℂ → ℂ} {F₀ : ℝ → ℂ}
    (hF : DifferentiableOn ℂ F rightHalfPlane)
    (hAxis : ∀ y : ℝ, Tendsto F (𝓝[rightHalfPlane] ((y : ℂ)*I)) (𝓝 (F₀ y))) {c : ℂ}
    (hInf : Tendsto F ((Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 rightHalfPlane) (𝓝 c))
    {z : ℂ} (hz : z ∈ rightHalfPlane) :
    (F z).re = Real.pi⁻¹ * ∫ y : ℝ, z.re / normSq ((y : ℂ) * I - z) * (F₀ y).re := by
  have hFinite (w : ℂ) (hw : w.re = 0) : ∃ value, Tendsto F (𝓝[rightHalfPlane] w) (𝓝 value) := by
    have he : (w.im : ℂ)*I = w := by apply Complex.ext <;> simp [hw]
    have hN := congrArg (fun z => 𝓝[rightHalfPlane] z) he
    exact ⟨F₀ w.im, hN ▸ hAxis w.im⟩
  let A := extendFrom disk (F ∘ cayleyFromDisk)
  have hA : DiffContOnCl ℂ A disk := diffContOnCl_extendFrom_cayley F hF hFinite hInf
  have hCayley : ContinuousOn cayleyFromDisk disk := by
    unfold cayleyFromDisk
    refine (continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id) ?_
    intro w hw
    apply sub_ne_zero.mpr
    intro he
    have h := mem_disk.mp hw
    rw [← he,norm_one] at h
    exact (lt_irrefl _) h
  have hEq : EqOn A (F ∘ cayleyFromDisk) disk :=
    extendFrom_extends (hF.continuousOn.comp hCayley mapsTo_cayleyFromDisk)
  have hRe : EqOn (fun w => (A w).re) ((fun w => (F w).re) ∘ cayleyFromDisk) disk :=
    fun _ hw => congrArg Complex.re (hEq hw)
  have hBoundary (y : ℝ) : A (cayleyToDisk ((y : ℂ)*I)) = F₀ y :=
    extendFrom_cayley_eq_at_axis (by simp) (hAxis y)
  rw [rightPotential_eq_linePoisson_of_cayley_extension hA hRe hz]
  simp_rw [hBoundary]
theorem lineTraceOperator_eq_neg_of_halfPlane_extension {F : ℂ → ℂ} {u : ℝ → ℝ}
    (hF : DifferentiableOn ℂ F rightHalfPlane)
    (hAxis : ∀ y : ℝ, Tendsto F (𝓝[rightHalfPlane] ((y : ℂ)*I)) (𝓝 (F ((y : ℂ)*I)))) {c : ℂ}
    (hInf : Tendsto F ((Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 rightHalfPlane) (𝓝 c))
    (hu : Measurable u) {M : ℝ} (hM : ∀ y, ‖u y‖ ≤ M)
    (hTrace : ∀ y : ℝ, (F ((y : ℂ)*I)).re = u y) {x d : ℝ}
    (hNormal : HasDerivAt (fun X : ℝ => (F ((x : ℂ)*I+(X : ℂ))).re) d 0)
    (hI : Integrable (fun s : ℝ => symmetricDeficit u x s / s^2)) : lineTraceOperator u x = -d := by
  let P := fun X : ℝ => (F ((x : ℂ)*I+(X : ℂ))).re
  have hP₀ : P 0 = u x := by simpa only [P,Complex.ofReal_zero,add_zero] using hTrace x
  have hP (X : ℝ) (hX : 0 < X) : P X = Real.pi⁻¹ * ∫ t : ℝ,
      X / normSq ((t : ℂ)*I-((x : ℂ)*I+(X : ℂ))) * u t := by
    let z := (x : ℂ)*I+(X : ℂ)
    have hz : z.re = X := by simp [z]
    have hz' : z ∈ rightHalfPlane := by change 0 < z.re; rwa [hz]
    have h := re_eq_linePoisson_of_axis_limits hF hAxis hInf hz'
    simp_rw [hz,hTrace] at h
    exact h
  have hP' := hasDerivWithinAt_linePoisson_of_dividedDifference hu hM hP₀ hP hI
  have hEq := (hNormal.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))).symm.trans
    (hP'.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ)))
  linarith only [hEq]
end Krzyz.Proofs.HalfPlaneLinePoissonBoundary
end Replay_HalfPlaneLinePoissonBoundary
noncomputable section Replay_RightHalfPlaneArcsineBranch
namespace Krzyz.RightHalfPlaneVerticalIntegral
open Complex Set
def principalRoot (z : ℂ) : ℂ := exp (log z / ((2 : ℝ) : ℂ))
theorem principalRoot_sq {z : ℂ} (hz : z ≠ 0) : principalRoot z ^ 2 = z := by
  rw [principalRoot, pow_two, ← Complex.exp_add,
    show log z / ((2 : ℝ) : ℂ) + log z / ((2 : ℝ) : ℂ) = log z by norm_num,
    Complex.exp_log hz]
theorem norm_principalRoot {z : ℂ} (hz : z ≠ 0) : ‖principalRoot z‖ = Real.sqrt ‖z‖ := by
  have h := congrArg (norm : ℂ → ℝ) (principalRoot_sq hz)
  rw [norm_pow] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]
def arcsineDenominator (a b : ℝ) (z : ℂ) : ℂ :=
  principalRoot (z - (a : ℂ) * I) * principalRoot (z - (b : ℂ) * I)
theorem differentiableOn_arcsineDenominator (a b : ℝ) :
    DifferentiableOn ℂ (arcsineDenominator a b) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hpos : 0 < z.re := hz
  have hroot (t : ℝ) : DifferentiableAt ℂ (fun w => principalRoot (w - (t : ℂ) * I)) z := by
    have hs : z - (t : ℂ) * I ∈ slitPlane := by
      left
      simpa only [sub_re, mul_I_re, ofReal_im, neg_zero, sub_zero] using hpos
    have hshift : DifferentiableAt ℂ (fun w : ℂ => w - (t : ℂ) * I) z :=
      differentiableAt_id.sub_const _
    exact (((Complex.differentiableAt_log hs).comp z hshift).div_const _).cexp
  exact ((hroot a).mul (hroot b)).differentiableWithinAt
theorem axis_shift (y a : ℝ) : (y : ℂ) * I - (a : ℂ) * I = ((y - a : ℝ) : ℂ) * I := by
  rw [Complex.ofReal_sub, sub_mul]
theorem arg_axis_pos {s : ℝ} (hs : 0 < s) : arg ((s : ℂ) * I) = Real.pi / 2 := by
  rw [Complex.arg_real_mul I hs, Complex.arg_I]
theorem arg_axis_neg {s : ℝ} (hs : s < 0) : arg ((s : ℂ) * I) = -(Real.pi / 2) := by
  rw [show (s : ℂ) * I = ((-s : ℝ) : ℂ) * (-I) by simp only [Complex.ofReal_neg, neg_mul_neg],
    Complex.arg_real_mul (-I) (neg_pos.mpr hs), Complex.arg_neg_I]
theorem denominator_as_exp (a b y : ℝ) :
    arcsineDenominator a b ((y : ℂ) * I) =
      exp (log (((y - a : ℝ) : ℂ) * I) / ((2 : ℝ) : ℂ) +
        log (((y - b : ℝ) : ℂ) * I) / ((2 : ℝ) : ℂ)) := by
  rw [arcsineDenominator, axis_shift y a, axis_shift y b, principalRoot, principalRoot, ← Complex.exp_add]
theorem arcsineDenominator_on_axis_inside {a b y : ℝ} (ha : a < y) (hb : y < b) :
    arcsineDenominator a b ((y : ℂ) * I) = ((Real.sqrt ((y - a) * (b - y)) : ℝ) : ℂ) := by
  let B := arcsineDenominator a b ((y : ℂ) * I)
  let U := log (((y - a : ℝ) : ℂ) * I) / ((2 : ℝ) : ℂ) +
    log (((y - b : ℝ) : ℂ) * I) / ((2 : ℝ) : ℂ)
  have hBU : B = exp U := denominator_as_exp a b y
  have hIm : U.im = 0 := by
    change (log (((y - a : ℝ) : ℂ) * I) / ((2 : ℝ) : ℂ) +
      log (((y - b : ℝ) : ℂ) * I) / ((2 : ℝ) : ℂ)).im = 0
    rw [add_im, div_ofReal_im, div_ofReal_im, log_im, log_im,
      arg_axis_pos (sub_pos.mpr ha), arg_axis_neg (sub_neg.mpr hb)]
    ring
  have hPos : 0 < B.re := by rw [hBU, exp_re, hIm, Real.cos_zero, mul_one]; exact Real.exp_pos _
  have him : B.im = 0 := by rw [hBU, exp_im, hIm, Real.sin_zero, mul_zero]
  have ha' : (((y - a : ℝ) : ℂ) * I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ha.ne')) I_ne_zero
  have hb' : (((y - b : ℝ) : ℂ) * I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hb.ne)) I_ne_zero
  have hSq : B ^ 2 = (((y - a) * (b - y) : ℝ) : ℂ) := by
    dsimp only [B, arcsineDenominator]
    rw [axis_shift y a, axis_shift y b, mul_pow, principalRoot_sq ha', principalRoot_sq hb']
    push_cast
    calc
      _ = ((y : ℂ) - (a : ℂ)) * ((y : ℂ) - (b : ℂ)) * I ^ 2 := by ring
      _ = _ := by rw [I_sq]; ring
  have hReSq : B.re ^ 2 = (y - a) * (b - y) := by
    have h := congrArg Complex.re hSq
    simpa only [pow_two, mul_re, him, zero_mul, sub_zero, ofReal_re] using h
  change B = _
  apply Complex.ext
  · rw [ofReal_re, ← hReSq, Real.sqrt_sq hPos.le]
  · rw [ofReal_im, him]
theorem arcsineDenominator_re_on_axis_outside {a b y : ℝ} (hab : a ≤ b)
    (hy : y < a ∨ b < y) : (arcsineDenominator a b ((y : ℂ) * I)).re = 0 := by
  rw [denominator_as_exp, Complex.exp_re, Complex.add_im,
    Complex.div_ofReal_im, Complex.div_ofReal_im, Complex.log_im, Complex.log_im]
  rcases hy with h | h
  · rw [arg_axis_neg (sub_neg.mpr h), arg_axis_neg (sub_neg.mpr (h.trans_le hab)),
      show -(Real.pi / 2) / 2 + -(Real.pi / 2) / 2 = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  · rw [arg_axis_pos (sub_pos.mpr (hab.trans_lt h)), arg_axis_pos (sub_pos.mpr h),
      show Real.pi / 2 / 2 + Real.pi / 2 / 2 = Real.pi / 2 by ring,
      Real.cos_pi_div_two, mul_zero]
theorem arcsineDenominator_im_neg_below {a b y : ℝ} (hab : a ≤ b) (hy : y < a) :
    (arcsineDenominator a b ((y : ℂ) * I)).im < 0 := by
  rw [denominator_as_exp, Complex.exp_im, Complex.add_im,
    Complex.div_ofReal_im, Complex.div_ofReal_im, Complex.log_im, Complex.log_im,
    arg_axis_neg (sub_neg.mpr hy), arg_axis_neg (sub_neg.mpr (hy.trans_le hab)),
    show -(Real.pi / 2) / 2 + -(Real.pi / 2) / 2 = -(Real.pi / 2) by ring,
    Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one]
  exact neg_lt_zero.mpr (Real.exp_pos _)
theorem arcsineDenominator_im_pos_above {a b y : ℝ} (hab : a ≤ b) (hy : b < y) :
    0 < (arcsineDenominator a b ((y : ℂ) * I)).im := by
  rw [denominator_as_exp, Complex.exp_im, Complex.add_im,
    Complex.div_ofReal_im, Complex.div_ofReal_im, Complex.log_im, Complex.log_im,
    arg_axis_pos (sub_pos.mpr (hab.trans_lt hy)), arg_axis_pos (sub_pos.mpr hy),
    show Real.pi / 2 / 2 + Real.pi / 2 / 2 = Real.pi / 2 by ring,
    Real.sin_pi_div_two, mul_one]
  exact Real.exp_pos _
end Krzyz.RightHalfPlaneVerticalIntegral
end Replay_RightHalfPlaneArcsineBranch
noncomputable section Replay_IntervalLinePotentials
namespace Krzyz.Proofs.IntervalLinePotentials
open Complex Set RightHalfPlaneVerticalIntegral
def axis (t : ℝ) : ℂ := (t : ℂ) * I
theorem axis_sub (x y : ℝ) : axis x - axis y = axis (x-y) := by
  simp only [axis, Complex.ofReal_sub, sub_mul]
theorem axis_ne_zero {t : ℝ} (ht : t ≠ 0) : axis t ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) I_ne_zero
theorem axis_in_slit {t : ℝ} (ht : t ≠ 0) : axis t ∈ slitPlane := by
  right
  simpa only [axis, mul_I_im, ofReal_re] using ht
theorem hasDerivAt_root_shift (a : ℝ) (z : ℂ) (h : z-axis a ∈ slitPlane) :
    HasDerivAt (fun w => principalRoot (w-axis a))
      ((z-axis a)⁻¹ / ((2 : ℝ) : ℂ) * principalRoot (z-axis a)) z := by
  have hLog := (Complex.hasDerivAt_log h).comp z ((hasDerivAt_id' z).sub_const (axis a))
  have hExp := (hLog.div_const ((2 : ℝ) : ℂ)).cexp
  simpa [principalRoot, Function.comp_def, mul_comm] using hExp
theorem hasDerivAt_intervalBranch {a b : ℝ} {z : ℂ}
    (ha : z-axis a ∈ slitPlane) (hb : z-axis b ∈ slitPlane) :
    HasDerivAt (arcsineDenominator a b) ((z-axis ((a+b)/2)) / arcsineDenominator a b z) z := by
  let P := principalRoot (z-axis a)
  let Q := principalRoot (z-axis b)
  have hA := hasDerivAt_root_shift a z ha
  have hB := hasDerivAt_root_shift b z hb
  have hD : arcsineDenominator a b z = P*Q := rfl
  have hP : P^2 = z-axis a := principalRoot_sq (slitPlane_ne_zero ha)
  have hQ : Q^2 = z-axis b := principalRoot_sq (slitPlane_ne_zero hb)
  have hPn : P ≠ 0 := Complex.exp_ne_zero _
  have hQn : Q ≠ 0 := Complex.exp_ne_zero _
  have hC : z-axis ((a+b)/2) = (P^2+Q^2)/((2:ℝ):ℂ) := by
    rw [hP,hQ]
    unfold axis
    push_cast
    ring
  apply (hA.fun_mul hB).congr_deriv
  change ((z-axis a)⁻¹ / ((2:ℝ):ℂ) * P) * Q + P * ((z-axis b)⁻¹ / ((2:ℝ):ℂ) * Q) = _
  rw [← hP,← hQ,hD,hC]
  field_simp [hPn,hQn]
  ring
def intervalPotential (a b : ℝ) (z : ℂ) : ℂ :=
  arcsineDenominator a b z - (z-axis ((a+b)/2))
theorem intervalPotential_re_on_axis_inside {a b x : ℝ} (hx : x ∈ Ioo a b) :
    (intervalPotential a b (axis x)).re = Real.sqrt ((x-a)*(b-x)) := by
  unfold intervalPotential axis
  rw [arcsineDenominator_on_axis_inside hx.1 hx.2]
  simp only [sub_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, sub_zero]
theorem hasDerivAt_intervalBranch_axis_inside {a b x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (arcsineDenominator a b)
      (axis ((x-(a+b)/2)/Real.sqrt ((x-a)*(b-x)))) (axis x) := by
  have hA : axis x-axis a ∈ slitPlane := by rw [axis_sub]; exact axis_in_slit (sub_ne_zero.mpr hx.1.ne')
  have hB : axis x-axis b ∈ slitPlane := by rw [axis_sub]; exact axis_in_slit (sub_ne_zero.mpr hx.2.ne)
  apply (hasDerivAt_intervalBranch hA hB).congr_deriv
  rw [axis_sub, show arcsineDenominator a b (axis x) = _ from arcsineDenominator_on_axis_inside hx.1 hx.2]
  unfold axis
  rw [Complex.ofReal_div]
  ring
theorem intervalPotential_deriv_re_on_axis_inside {a b x : ℝ} (hx : x ∈ Ioo a b) :
    (deriv (intervalPotential a b) (axis x)).re = -1 := by
  have hd := (hasDerivAt_intervalBranch_axis_inside hx).fun_sub ((hasDerivAt_id' (axis x)).sub_const (axis ((a+b)/2)))
  have he : deriv (intervalPotential a b) (axis x) = axis ((x-(a+b)/2)/Real.sqrt ((x-a)*(b-x))) - 1 := hd.deriv
  rw [he]
  simp only [axis, sub_re, mul_I_re, ofReal_im, neg_zero, one_re, zero_sub]
def exteriorPotential (a b t : ℝ) (z : ℂ) : ℂ :=
  (arcsineDenominator a b z / arcsineDenominator a b (axis t) - 1) / (z-axis t)
theorem div_axis_re (z : ℂ) (d : ℝ) : (z/axis d).re = z.im/d := by
  rw [axis, div_mul_eq_div_div_swap, Complex.div_ofReal_re, Complex.div_I]
  simp only [neg_re, mul_I_re, neg_neg]
theorem div_axis_im (z : ℂ) (d : ℝ) : (z/axis d).im = -z.re/d := by
  rw [axis, div_mul_eq_div_div_swap, Complex.div_ofReal_im, Complex.div_I]
  simp only [neg_im, mul_I_im]
theorem branch_axis_exterior_eq_axis_im {a b t : ℝ} (hab : a ≤ b) (ht : t < a ∨ b < t) :
    arcsineDenominator a b (axis t) = axis (arcsineDenominator a b (axis t)).im := by
  apply Complex.ext
  · simpa only [axis, mul_I_re, ofReal_im, neg_zero] using arcsineDenominator_re_on_axis_outside hab ht
  · simp only [axis, mul_I_im, ofReal_re]
theorem exteriorPotential_re_on_axis_inside {a b t x : ℝ}
    (hx : x ∈ Ioo a b) (ht : t < a ∨ b < t) :
    (exteriorPotential a b t (axis x)).re =
      Real.sqrt ((x-a)*(b-x)) / ((t-x)*(arcsineDenominator a b (axis t)).im) := by
  let d := (arcsineDenominator a b (axis t)).im
  have hS : arcsineDenominator a b (axis t) = axis d := branch_axis_exterior_eq_axis_im (hx.1.trans hx.2).le ht
  have hD : arcsineDenominator a b (axis x) = ((Real.sqrt ((x-a)*(b-x)) : ℝ) : ℂ) :=
    arcsineDenominator_on_axis_inside hx.1 hx.2
  change (exteriorPotential a b t (axis x)).re = Real.sqrt ((x-a)*(b-x)) / ((t-x)*d)
  rw [exteriorPotential,axis_sub,div_axis_re,sub_im,one_im,sub_zero,hS,div_axis_im,hD,ofReal_re,
    neg_div,neg_div,div_div,show d*(x-t) = -((t-x)*d) by ring,div_neg_eq_neg_div,neg_neg]
theorem branch_axis_exterior_abs_im {a b t : ℝ} (hab : a ≤ b) (ht : t < a ∨ b < t) :
    |(arcsineDenominator a b (axis t)).im| = Real.sqrt ((t-a)*(t-b)) := by
  let D := arcsineDenominator a b (axis t)
  have ha : t-a ≠ 0 := by rcases ht with h | h; exacts [sub_ne_zero.mpr h.ne, sub_ne_zero.mpr (hab.trans_lt h).ne']
  have hb : t-b ≠ 0 := by rcases ht with h | h; exacts [sub_ne_zero.mpr (h.trans_le hab).ne, sub_ne_zero.mpr h.ne']
  have hD2 : D^2 = axis (t-a) * axis (t-b) := by
    dsimp only [D,arcsineDenominator]
    change (principalRoot (axis t-axis a) * principalRoot (axis t-axis b))^2 = _
    rw [axis_sub,axis_sub,mul_pow,principalRoot_sq (axis_ne_zero ha),principalRoot_sq (axis_ne_zero hb)]
  have hRe := congrArg Complex.re hD2
  have hZero : D.re = 0 := arcsineDenominator_re_on_axis_outside hab ht
  simp only [axis,pow_two,mul_re,hZero,mul_I_im,ofReal_im,ofReal_re,I_re,mul_zero,zero_mul,zero_sub,sub_zero] at hRe
  have hSq : D.im^2 = (t-a)*(t-b) := by nlinarith only [hRe]
  rw [← hSq,Real.sqrt_sq_eq_abs]
theorem exteriorPotential_re_eq_intervalKernel {a b t x : ℝ}
    (hx : x ∈ Ioo a b) (ht : t < a ∨ b < t) :
    (exteriorPotential a b t (axis x)).re =
      Real.sqrt ((x-a)*(b-x)) / (|t-x| * Real.sqrt ((t-a)*(t-b))) := by
  let D := arcsineDenominator a b (axis t)
  have hab := (hx.1.trans hx.2).le
  rw [exteriorPotential_re_on_axis_inside hx ht, ← branch_axis_exterior_abs_im hab ht]
  change _ / ((t-x)*D.im) = _ / (|t-x| * |D.im|)
  rcases ht with h | h
  · have hd : D.im < 0 := arcsineDenominator_im_neg_below hab h
    rw [abs_of_neg (sub_neg.mpr (h.trans hx.1)),abs_of_neg hd,neg_mul_neg]
  · have hd : 0 < D.im := arcsineDenominator_im_pos_above hab h
    rw [abs_of_pos (sub_pos.mpr (hx.2.trans h)),abs_of_pos hd]
theorem exteriorPotential_deriv_re_on_axis_inside {a b t x : ℝ}
    (hx : x ∈ Ioo a b) (ht : t < a ∨ b < t) :
    (deriv (exteriorPotential a b t) (axis x)).re = -(1/(x-t)^2) := by
  let S := arcsineDenominator a b (axis t)
  let D := arcsineDenominator a b (axis x)
  let U := axis ((x-(a+b)/2)/Real.sqrt ((x-a)*(b-x)))
  have hS : S = axis S.im := branch_axis_exterior_eq_axis_im (hx.1.trans hx.2).le ht
  have hD : D = ((Real.sqrt ((x-a)*(b-x)) : ℝ) : ℂ) := arcsineDenominator_on_axis_inside hx.1 hx.2
  have hxt : x ≠ t := by rcases ht with h | h; exacts [(h.trans hx.1).ne', (hx.2.trans h).ne]
  have hz : axis x-axis t ≠ 0 := by rw [axis_sub]; exact axis_ne_zero (sub_ne_zero.mpr hxt)
  have hF := (((hasDerivAt_intervalBranch_axis_inside hx).div_const S).sub_const 1).div
    ((hasDerivAt_id' (axis x)).sub_const (axis t)) hz
  have hDer : deriv (exteriorPotential a b t) (axis x) =
      ((U/S)*(axis x-axis t) - (D/S-1))/((axis x-axis t)^2) := by
    have hh := hF.deriv
    change deriv (exteriorPotential a b t) (axis x) = _ at hh
    simpa only [D,U,mul_one] using hh
  rw [hDer,axis_sub,show axis (x-t)^2 = ((-(x-t)^2 : ℝ) : ℂ) by
    unfold axis; rw [mul_pow, I_sq]; push_cast; ring, Complex.div_ofReal_re, sub_re]
  have hUR : (U/S).im = 0 := by rw [hS,div_axis_im]; unfold U axis; simp
  have hProd : ((U/S)*axis (x-t)).re = 0 := by
    rw [mul_re,hUR]
    simp [axis]
  have hDRe : (D/S).re = 0 := by rw [hS,div_axis_re,hD,ofReal_im,zero_div]
  rw [hProd,sub_re,hDRe,one_re]
  norm_num [div_neg_eq_neg_div]
end Krzyz.Proofs.IntervalLinePotentials
end Replay_IntervalLinePotentials
noncomputable section Replay_IntervalSemicircleCayley
namespace Krzyz.Proofs.IntervalLinePotentials
open Complex Set Filter RightHalfPlaneVerticalIntegral
open scoped Topology
def principalRootClosed (z : ℂ) : ℂ :=
  if z = 0 then 0 else principalRoot z
theorem norm_principalRootClosed (z : ℂ) : ‖principalRootClosed z‖ = Real.sqrt ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz, principalRootClosed]
  · simp [principalRootClosed, hz, norm_principalRoot hz]
theorem continuousAt_principalRootClosed {z : ℂ} (hz : 0 ≤ z.re) :
    ContinuousAt principalRootClosed z := by
  by_cases hzero : z = 0
  · subst z
    rw [ContinuousAt, show principalRootClosed 0 = 0 by simp [principalRootClosed],
      tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_principalRootClosed]
    have h : Tendsto (fun w : ℂ => Real.sqrt ‖w‖) (𝓝 0) (𝓝 (Real.sqrt ‖(0 : ℂ)‖)) :=
      (Real.continuous_sqrt.comp continuous_norm).continuousAt (x := (0 : ℂ))
    simpa only [norm_zero, Real.sqrt_zero] using h
  · have hslit : z ∈ slitPlane := by
      by_cases hpos : 0 < z.re
      · exact Or.inl hpos
      · right
        intro him
        apply hzero
        apply Complex.ext
        · simpa using (le_antisymm (le_of_not_gt hpos) hz)
        · simpa using him
    have hroot : ContinuousAt principalRoot z :=
      ((Complex.hasDerivAt_log hslit).div_const ((2 : ℝ) : ℂ)).cexp.continuousAt
    have hev : principalRootClosed =ᶠ[𝓝 z] principalRoot := by
      filter_upwards [isOpen_ne.mem_nhds hzero] with w hw
      simp [principalRootClosed, hw]
    exact hroot.congr_of_eventuallyEq hev
def axisPoint (x : ℝ) : ℂ := (x : ℂ) * I
def intervalPotentialClosed (a b : ℝ) (z : ℂ) : ℂ :=
  principalRootClosed (z - axisPoint a) * principalRootClosed (z - axisPoint b) -
    (z - axisPoint ((a+b)/2))
theorem continuousAt_intervalPotentialClosed (a b : ℝ) {z : ℂ} (hz : 0 ≤ z.re) :
    ContinuousAt (intervalPotentialClosed a b) z := by
  have hshift (t : ℝ) : ContinuousAt (fun w : ℂ => w - axisPoint t) z :=
    continuousAt_id.sub continuousAt_const
  have hs (t : ℝ) : ContinuousAt (fun w => principalRootClosed (w - axisPoint t)) z :=
    (continuousAt_principalRootClosed (by simpa [axisPoint, sub_re, mul_I_re] using hz)).comp
      (hshift t)
  exact ((hs a).mul (hs b)).sub (hshift _)
theorem intervalPotentialClosed_eq_intervalPotential (a b : ℝ) {z : ℂ}
    (ha : z ≠ axisPoint a) (hb : z ≠ axisPoint b) :
    intervalPotentialClosed a b z = intervalPotential a b z := by
  unfold intervalPotentialClosed intervalPotential arcsineDenominator
  change principalRootClosed (z - axisPoint a) * principalRootClosed (z - axisPoint b) - _ =
    principalRoot (z - axisPoint a) * principalRoot (z - axisPoint b) - (z - axisPoint ((a+b)/2))
  simp only [principalRootClosed, if_neg (sub_ne_zero.mpr ha), if_neg (sub_ne_zero.mpr hb)]
theorem intervalPotentialClosed_eventuallyEq (a b : ℝ) {z : ℂ}
    (ha : z ≠ axisPoint a) (hb : z ≠ axisPoint b) :
    intervalPotentialClosed a b =ᶠ[𝓝 z] intervalPotential a b := by
  filter_upwards [isOpen_ne.mem_nhds ha, isOpen_ne.mem_nhds hb] with w hwa hwb
  exact intervalPotentialClosed_eq_intervalPotential a b hwa hwb
theorem hasDerivAt_intervalPotentialClosed {a b : ℝ} {z : ℂ} (hz : 0 ≤ z.re)
    (ha : z ≠ axisPoint a) (hb : z ≠ axisPoint b) :
    HasDerivAt (intervalPotentialClosed a b)
      ((z-axisPoint ((a+b)/2))/arcsineDenominator a b z - 1) z := by
  have hSlit (t : ℝ) (ht : z ≠ axisPoint t) : z-axisPoint t ∈ slitPlane := by
    have hre : (z-axisPoint t).re = z.re := by simp [axisPoint]
    by_cases hp : 0 < z.re
    · left
      rwa [hre]
    · right
      intro him
      apply ht
      apply sub_eq_zero.mp
      apply Complex.ext
      · simpa only [hre, zero_re] using le_antisymm (le_of_not_gt hp) hz
      · simpa only [zero_im] using him
  have hd := (hasDerivAt_intervalBranch (hSlit a ha) (hSlit b hb)).fun_sub
    ((hasDerivAt_id' z).sub_const (axisPoint ((a+b)/2)))
  exact hd.congr_of_eventuallyEq (intervalPotentialClosed_eventuallyEq a b ha hb)
theorem intervalPotentialClosed_re_on_axis {a b x : ℝ} (hab : a ≤ b) :
    (intervalPotentialClosed a b ((x : ℂ) * I)).re =
      if x ∈ Ioo a b then Real.sqrt ((x-a)*(b-x)) else 0 := by
  by_cases ha : x = a
  · subst x
    simp [intervalPotentialClosed, axisPoint, principalRootClosed, sub_re]
  by_cases hb : x = b
  · subst x
    simp [intervalPotentialClosed, axisPoint, principalRootClosed, sub_re]
  rw [intervalPotentialClosed_eq_intervalPotential a b
    (by simpa [axisPoint] using ha) (by simpa [axisPoint] using hb)]
  by_cases hx : x ∈ Ioo a b
  · rw [if_pos hx]
    exact intervalPotential_re_on_axis_inside hx
  · rw [if_neg hx]
    have hout : x < a ∨ b < x := by
      by_contra! hh
      exact hx ⟨lt_of_le_of_ne hh.1 (Ne.symm ha), lt_of_le_of_ne hh.2 hb⟩
    have hD := arcsineDenominator_re_on_axis_outside hab hout
    change (arcsineDenominator a b ((x : ℂ) * I) - ((x : ℂ) * I - axisPoint ((a+b)/2))).re = 0
    simp [axisPoint, sub_re, hD]
theorem intervalBranch_re_pos {a b : ℝ} {z : ℂ} (hz : 0 < z.re) :
    0 < (arcsineDenominator a b z).re := by
  have harg (t : ℝ) : |(z - axisPoint t).arg| < Real.pi/2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa [axisPoint, sub_re, mul_I_re] using hz))
  have ha := abs_lt.mp (harg a)
  have hb := abs_lt.mp (harg b)
  unfold arcsineDenominator principalRoot
  rw [← Complex.exp_add, Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  simp only [Complex.add_im, Complex.div_ofReal_im, Complex.log_im]
  change -(Real.pi / 2) < (z-axisPoint a).arg / 2 + (z-axisPoint b).arg / 2 ∧
    (z-axisPoint a).arg / 2 + (z-axisPoint b).arg / 2 < Real.pi / 2
  exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
theorem norm_intervalPotentialClosed_le {a b : ℝ} {z : ℂ} (hz : 0 < z.re) :
    ‖intervalPotentialClosed a b z‖ ≤
      ((b-a)/2)^2 / ‖z-((((a+b)/2 : ℝ) : ℂ)*I)‖ := by
  let W := z-axisPoint ((a+b)/2)
  let D := arcsineDenominator a b z
  have hzNe (t : ℝ) : z ≠ axisPoint t := by
    intro h
    have he := congrArg Complex.re h
    simp [axisPoint] at he
    exact hz.ne' he
  have hD : D^2 = W^2 + (((b-a)/2 : ℝ) : ℂ)^2 := by
    change (principalRoot (z - axisPoint a) * principalRoot (z - axisPoint b))^2 = _
    rw [mul_pow, principalRoot_sq (sub_ne_zero.mpr (hzNe a)),
      principalRoot_sq (sub_ne_zero.mpr (hzNe b))]
    unfold W axisPoint
    push_cast
    linear_combination -(((b : ℂ) - (a : ℂ))/2)^2 * Complex.I_sq
  have hWr : 0 < W.re := by simpa [W, axisPoint, sub_re, mul_I_re] using hz
  have hDr : 0 < D.re := intervalBranch_re_pos hz
  have him := congrArg Complex.im hD
  simp only [pow_two, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, add_zero] at him
  have hsign : 0 ≤ D.im * W.im := by
    by_cases hi : 0 ≤ W.im
    · have hDi : 0 ≤ D.im := by
        by_contra! h
        nlinarith [mul_neg_of_pos_of_neg hDr h, mul_nonneg hWr.le hi]
      exact mul_nonneg hDi hi
    · have hDi : D.im ≤ 0 := by
        by_contra! h
        nlinarith [mul_pos hDr h, mul_neg_of_pos_of_neg hWr (lt_of_not_ge hi)]
      exact mul_nonneg_of_nonpos_of_nonpos hDi (le_of_not_ge hi)
  have hnorm : ‖W‖ ≤ ‖D+W‖ := by
    have hsq : ‖W‖^2 ≤ ‖D+W‖^2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
      nlinarith [sq_nonneg D.re, sq_nonneg D.im, mul_nonneg hDr.le hWr.le]
    nlinarith [norm_nonneg W, norm_nonneg (D+W)]
  have hWnorm : 0 < ‖W‖ := by
    apply norm_pos_iff.mpr
    intro he
    simp [he] at hWr
  have hprod : (D-W)*(D+W) = (((b-a)/2 : ℝ) : ℂ)^2 := by
    linear_combination hD
  have he := congrArg (norm : ℂ → ℝ) hprod
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at he
  rw [intervalPotentialClosed_eq_intervalPotential a b (hzNe a) (hzNe b)]
  change ‖D-W‖ ≤ _ / ‖W‖
  apply (le_div_iff₀ hWnorm).2
  exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg (D-W))).trans_eq he
end Krzyz.Proofs.IntervalLinePotentials
end Replay_IntervalSemicircleCayley
noncomputable section Replay_IntervalExteriorCayley
namespace Krzyz.Proofs.IntervalLinePotentials
open Complex Filter Set RightHalfPlaneVerticalIntegral
open scoped Topology
def rayAxis (t : ℝ) : ℂ := (t : ℂ) * I
theorem rayAxis_re (t : ℝ) : (rayAxis t).re = 0 := by simp [rayAxis]
theorem rayAxis_ne {x y : ℝ} (h : x ≠ y) : rayAxis x ≠ rayAxis y := by
  intro e
  exact h (by simpa [rayAxis] using congrArg Complex.im e)
theorem ne_rayAxis_of_pos {z : ℂ} (hz : 0 < z.re) (t : ℝ) : z ≠ rayAxis t := by
  intro e
  exact hz.ne' (by simpa only [rayAxis_re] using congrArg Complex.re e)
theorem away_from_endpoints {a b t : ℝ} (hab : a ≤ b) (ht : t < a ∨ b < t) :
    rayAxis t ≠ rayAxis a ∧ rayAxis t ≠ rayAxis b := by
  rcases ht with h | h
  · exact ⟨rayAxis_ne h.ne, rayAxis_ne (h.trans_le hab).ne⟩
  · exact ⟨rayAxis_ne (hab.trans_lt h).ne', rayAxis_ne h.ne'⟩
theorem branch_ne_zero (a b : ℝ) (z : ℂ) : arcsineDenominator a b z ≠ 0 :=
  mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)
def exteriorPotentialClosed (a b t : ℝ) (z : ℂ) : ℂ :=
  let U := intervalPotentialClosed a b
  let w := rayAxis t
  Function.update (fun v => (U v - U w)/(v-w)) w (deriv U w) z /
    arcsineDenominator a b w
theorem exteriorPotentialClosed_eq_quotient {a b t : ℝ} {z : ℂ} (hz : z ≠ rayAxis t) :
    exteriorPotentialClosed a b t z =
      ((intervalPotentialClosed a b z - intervalPotentialClosed a b (rayAxis t)) /
        (z-rayAxis t)) / arcsineDenominator a b (rayAxis t) := by
  simp only [exteriorPotentialClosed, Function.update_of_ne hz]
theorem continuousAt_exteriorPotentialClosed {a b t : ℝ} (hab : a ≤ b)
    (ht : t < a ∨ b < t) {z : ℂ} (hz : 0 ≤ z.re) :
    ContinuousAt (exteriorPotentialClosed a b t) z := by
  by_cases hz' : z = rayAxis t
  · subst z
    obtain ⟨ha,hb⟩ := away_from_endpoints hab ht
    have hd := hasDerivAt_intervalPotentialClosed (rayAxis_re t).ge ha hb
    have hr := hd.continuousAt_div
    rw [← hd.deriv] at hr
    exact hr.div_const _
  · have hQ : ContinuousAt (fun v : ℂ =>
        ((intervalPotentialClosed a b v - intervalPotentialClosed a b (rayAxis t)) /
          (v-rayAxis t)) / arcsineDenominator a b (rayAxis t)) z :=
      (((continuousAt_intervalPotentialClosed a b hz).sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hz')).div_const _
    apply hQ.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hz'] with w hw
    exact exteriorPotentialClosed_eq_quotient hw
theorem differentiableOn_exteriorPotentialClosed (a b t : ℝ) :
    DifferentiableOn ℂ (exteriorPotentialClosed a b t) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  have hz₁ := ne_rayAxis_of_pos hz' t
  have hd := hasDerivAt_intervalPotentialClosed hz'.le
    (ne_rayAxis_of_pos hz' a) (ne_rayAxis_of_pos hz' b)
  have hQ := ((hd.sub_const (intervalPotentialClosed a b (rayAxis t))).div
    ((hasDerivAt_id' z).sub_const (rayAxis t))
    (sub_ne_zero.mpr hz₁)).div_const (arcsineDenominator a b (rayAxis t))
  have hE : exteriorPotentialClosed a b t =ᶠ[𝓝 z] (fun v : ℂ =>
      ((intervalPotentialClosed a b v - intervalPotentialClosed a b (rayAxis t)) /
        (v-rayAxis t)) / arcsineDenominator a b (rayAxis t)) := by
    filter_upwards [isOpen_ne.mem_nhds hz₁] with w hw
    exact exteriorPotentialClosed_eq_quotient hw
  exact (hQ.congr_of_eventuallyEq hE).differentiableAt.differentiableWithinAt
theorem exteriorPotentialClosed_eventuallyEq {a b t : ℝ} (hab : a ≤ b)
    (ht : t < a ∨ b < t) {z : ℂ} (ha : z ≠ rayAxis a) (hb : z ≠ rayAxis b) (hw : z ≠ rayAxis t) :
    exteriorPotentialClosed a b t =ᶠ[𝓝 z]
      (fun v => exteriorPotential a b t v - (arcsineDenominator a b (rayAxis t))⁻¹) := by
  obtain ⟨hta,htb⟩ := away_from_endpoints hab ht
  filter_upwards [intervalPotentialClosed_eventuallyEq a b ha hb,isOpen_ne.mem_nhds hw] with v hv hV
  rw [exteriorPotentialClosed_eq_quotient hV, hv, intervalPotentialClosed_eq_intervalPotential a b hta htb]
  unfold intervalPotential exteriorPotential
  let S := arcsineDenominator a b (rayAxis t)
  change ((arcsineDenominator a b v-(v-rayAxis ((a+b)/2)) -
    (S-(rayAxis t-rayAxis ((a+b)/2))))/(v-rayAxis t))/S =
    (arcsineDenominator a b v/S-1)/(v-rayAxis t)-S⁻¹
  field_simp [sub_ne_zero.mpr hV, show S ≠ 0 from branch_ne_zero a b (rayAxis t)]
  ring
theorem inverse_branch_re_zero {a b t : ℝ} (hab : a ≤ b)
    (ht : t < a ∨ b < t) : ((arcsineDenominator a b (rayAxis t))⁻¹).re = 0 := by
  rw [Complex.inv_re, show (arcsineDenominator a b (rayAxis t)).re = 0 from
    arcsineDenominator_re_on_axis_outside hab ht,zero_div]
theorem exteriorPotentialClosed_re_on_axis_inside {a b t x : ℝ}
    (hx : x ∈ Ioo a b) (ht : t < a ∨ b < t) :
    (exteriorPotentialClosed a b t (rayAxis x)).re =
      Real.sqrt ((x-a)*(b-x)) / (|t-x| * Real.sqrt ((t-a)*(t-b))) := by
  have hab := (hx.1.trans hx.2).le
  have hxt : x ≠ t := by rcases ht with h | h; exacts [(h.trans hx.1).ne',(hx.2.trans h).ne]
  have he := exteriorPotentialClosed_eventuallyEq hab ht
    (rayAxis_ne hx.1.ne') (rayAxis_ne hx.2.ne) (rayAxis_ne hxt)
  rw [he.eq_of_nhds,Complex.sub_re,inverse_branch_re_zero hab ht,sub_zero]
  exact exteriorPotential_re_eq_intervalKernel hx ht
theorem exteriorPotentialClosed_re_on_axis_outside {a b t x : ℝ} (hab : a ≤ b)
    (ht : t < a ∨ b < t) (hx : x ∉ Ioo a b) :
    (exteriorPotentialClosed a b t (rayAxis x)).re = 0 := by
  let U := intervalPotentialClosed a b
  let S := arcsineDenominator a b (rayAxis t)
  have htr (v : ℝ) (hv : v ∉ Ioo a b) : (U (rayAxis v)).re = 0 := by
    change (intervalPotentialClosed a b ((v : ℂ)*I)).re = _
    rw [intervalPotentialClosed_re_on_axis hab, if_neg hv]
  have htO : t ∉ Ioo a b := by
    intro h
    rcases ht with ht' | ht'
    · exact ht'.not_ge h.1.le
    · exact ht'.not_ge h.2.le
  have hS : S.re = 0 := arcsineDenominator_re_on_axis_outside hab ht
  by_cases he : x = t
  · subst x
    obtain ⟨ha,hb⟩ := away_from_endpoints hab ht
    have hD := (hasDerivAt_intervalPotentialClosed (rayAxis_re t).ge ha hb).deriv
    change deriv U (rayAxis t) = (rayAxis t-rayAxis ((a+b)/2))/S - 1 at hD
    have hN : (rayAxis t-rayAxis ((a+b)/2)).re = 0 := by
      simp only [Complex.sub_re,rayAxis_re,sub_self]
    have hQ : ((rayAxis t-rayAxis ((a+b)/2))/S - 1).im = 0 := by
      simp only [Complex.sub_im,one_im,sub_zero,Complex.div_im,hN,hS,mul_zero,zero_mul,zero_div]
    change ((Function.update (fun v => (U v-U (rayAxis t))/(v-rayAxis t)) (rayAxis t)
      (deriv U (rayAxis t)) (rayAxis t))/S).re = 0
    rw [Function.update_self,hD,Complex.div_re,hQ,hS]
    simp
  · rw [exteriorPotentialClosed_eq_quotient (rayAxis_ne he)]
    change (((U (rayAxis x)-U (rayAxis t))/(rayAxis x-rayAxis t))/S).re = _
    rw [div_div,Complex.div_re,Complex.sub_re,htr x hx,htr t htO,sub_self]
    have hIm : ((rayAxis x-rayAxis t)*S).im = 0 := by
      simp only [Complex.mul_im,Complex.sub_re,rayAxis_re,sub_self,hS,zero_mul,mul_zero,zero_add]
    simp [hIm]
theorem hasDerivAt_real_horizontal {F : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (h : HasDerivAt F d (rayAxis x)) :
    HasDerivAt (fun X : ℝ => (F (rayAxis x+(X : ℂ))).re) d.re 0 := by
  have hs : HasDerivAt (fun z : ℂ => rayAxis x+z) 1 ((0 : ℝ) : ℂ) := by
    simpa only [one_mul] using (hasDerivAt_id' ((0 : ℝ) : ℂ)).const_add (rayAxis x)
  have h' : HasDerivAt F d (rayAxis x+((0 : ℝ) : ℂ)) := by simpa only [ofReal_zero,add_zero] using h
  have he := (h'.comp ((0 : ℝ) : ℂ) hs).real_of_complex
  simpa only [Function.comp_apply,mul_one] using he
theorem intervalPotentialClosed_normal {a b x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (fun X : ℝ => (intervalPotentialClosed a b (rayAxis x+(X : ℂ))).re) (-1) 0 := by
  have ha := rayAxis_ne hx.1.ne'
  have hb := rayAxis_ne hx.2.ne
  have hd := hasDerivAt_intervalPotentialClosed (rayAxis_re x).ge ha hb
  have h₀ := (intervalPotentialClosed_eventuallyEq a b ha hb).deriv_eq
  have hRe := intervalPotential_deriv_re_on_axis_inside hx
  change (deriv (intervalPotential a b) (rayAxis x)).re = -1 at hRe
  have hd' : HasDerivAt (intervalPotentialClosed a b) (deriv (intervalPotentialClosed a b) (rayAxis x)) (rayAxis x) :=
    hd.congr_deriv hd.deriv.symm
  have h := hasDerivAt_real_horizontal hd'
  rwa [h₀,hRe] at h
theorem exteriorPotentialClosed_normal {a b t x : ℝ} (hx : x ∈ Ioo a b)
    (ht : t < a ∨ b < t) :
    HasDerivAt (fun X : ℝ => (exteriorPotentialClosed a b t (rayAxis x+(X : ℂ))).re)
      (-(1/(x-t)^2)) 0 := by
  have hab := (hx.1.trans hx.2).le
  have hxt : x ≠ t := by rcases ht with h | h; exacts [(h.trans hx.1).ne',(hx.2.trans h).ne]
  have ha := rayAxis_ne hx.1.ne'
  have hb := rayAxis_ne hx.2.ne
  have hw := rayAxis_ne hxt
  have hA : rayAxis x-rayAxis a ∈ slitPlane := by
    right
    simpa [rayAxis] using sub_ne_zero.mpr hx.1.ne'
  have hB : rayAxis x-rayAxis b ∈ slitPlane := by
    right
    simpa [rayAxis] using sub_ne_zero.mpr hx.2.ne
  let D := arcsineDenominator a b (rayAxis t)
  have hd := (((hasDerivAt_intervalBranch hA hB).div_const D).sub_const 1).div
    ((hasDerivAt_id' (rayAxis x)).sub_const (rayAxis t)) (sub_ne_zero.mpr hw)
  have hDer : DifferentiableAt ℂ (exteriorPotential a b t) (rayAxis x) := hd.differentiableAt
  have hd' := (hDer.hasDerivAt.sub_const D⁻¹).congr_of_eventuallyEq
    (exteriorPotentialClosed_eventuallyEq hab ht ha hb hw)
  have h := hasDerivAt_real_horizontal hd'
  have hRe := exteriorPotential_deriv_re_on_axis_inside hx ht
  change (deriv (exteriorPotential a b t) (rayAxis x)).re = _ at hRe
  rwa [hRe] at h
end Krzyz.Proofs.IntervalLinePotentials
end Replay_IntervalExteriorCayley
noncomputable section Replay_IntervalNormalOperator
namespace Krzyz.Proofs.IntervalNormalOperator
open Complex Filter Set MeasureTheory BoundaryCapMap IntervalLinePotentials
open Krzyz.RightHalfPlaneVerticalIntegral HalfPlaneLinePoissonBoundary
open scoped Topology
def semicircleTrace (a b x : ℝ) : ℝ :=
  (intervalPotentialClosed a b ((x : ℂ)*I)).re
def exteriorLineTrace (a b t x : ℝ) : ℝ :=
  (exteriorPotentialClosed a b t ((x : ℂ)*I)).re
theorem continuous_axis : Continuous (fun x : ℝ => (x : ℂ)*I) :=
  Complex.continuous_ofReal.mul continuous_const
theorem continuous_semicircleTrace (a b : ℝ) : Continuous (semicircleTrace a b) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (continuous_re.continuousAt.comp (continuousAt_intervalPotentialClosed a b (by simp))).comp
    continuous_axis.continuousAt
theorem continuous_exteriorLineTrace {a b t : ℝ} (hab : a ≤ b) (ht : t < a ∨ b < t) :
    Continuous (exteriorLineTrace a b t) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (continuous_re.continuousAt.comp (continuousAt_exteriorPotentialClosed hab ht (by simp))).comp
    continuous_axis.continuousAt
theorem semicircleTrace_eq {a b x : ℝ} (hab : a ≤ b) :
    semicircleTrace a b x = if x ∈ Ioo a b then Real.sqrt ((x-a)*(b-x)) else 0 :=
  intervalPotentialClosed_re_on_axis hab
theorem exteriorLineTrace_eq {a b t x : ℝ} (hab : a ≤ b) (ht : t < a ∨ b < t) :
    exteriorLineTrace a b t x = if x ∈ Ioo a b
      then Real.sqrt ((x-a)*(b-x))/(|t-x| * Real.sqrt ((t-a)*(t-b))) else 0 := by
  by_cases hx : x ∈ Ioo a b
  · rw [if_pos hx]
    exact exteriorPotentialClosed_re_on_axis_inside hx ht
  · rw [if_neg hx]
    exact exteriorPotentialClosed_re_on_axis_outside hab ht hx
theorem bounded_of_supported_interval {a b : ℝ} {f : ℝ → ℝ} (hC : Continuous f)
    (hSupport : ∀ x, x ∉ Ioo a b → f x = 0) : ∃ M, ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hC.continuousOn).isBounded.exists_norm_le
  refine ⟨max M 0, fun x => ?_⟩
  by_cases hx : x ∈ Icc a b
  · exact (hM _ (mem_image_of_mem f hx)).trans (le_max_left _ _)
  · rw [hSupport x (fun h => hx (Ioo_subset_Icc_self h)),norm_zero]
    exact le_max_right _ _
theorem contDiffAt_semicircle_formula {a b x : ℝ} (hx : x ∈ Ioo a b) :
    ContDiffAt ℝ 2 (fun y => Real.sqrt ((y-a)*(b-y))) x :=
  ((contDiffAt_id.sub contDiffAt_const).mul (contDiffAt_const.sub contDiffAt_id)).sqrt
    (mul_ne_zero (sub_ne_zero.mpr hx.1.ne') (sub_ne_zero.mpr hx.2.ne'))
theorem contDiffAt_semicircleTrace {a b x : ℝ} (hx : x ∈ Ioo a b) :
    ContDiffAt ℝ 2 (semicircleTrace a b) x := by
  apply (contDiffAt_semicircle_formula hx).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  rw [semicircleTrace_eq (hx.1.trans hx.2).le,if_pos hy]
theorem contDiffAt_exteriorLineTrace {a b t x : ℝ} (hx : x ∈ Ioo a b)
    (ht : t < a ∨ b < t) : ContDiffAt ℝ 2 (exteriorLineTrace a b t) x := by
  have hab := (hx.1.trans hx.2).le
  have hR : 0 < Real.sqrt ((t-a)*(t-b)) := Real.sqrt_pos_of_pos (by
    rcases ht with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans_le hab))
    · exact mul_pos (sub_pos.mpr (hab.trans_lt h)) (sub_pos.mpr h))
  rcases ht with h | h
  · have hd : ContDiffAt ℝ 2 (fun y : ℝ => (y-t)*Real.sqrt ((t-a)*(t-b))) x :=
      (contDiffAt_id.sub contDiffAt_const).mul contDiffAt_const
    have hF := (contDiffAt_semicircle_formula hx).div hd
      (mul_ne_zero (sub_ne_zero.mpr (h.trans hx.1).ne') hR.ne')
    apply hF.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [exteriorLineTrace_eq hab (Or.inl h),if_pos hy,abs_of_neg (sub_neg.mpr (h.trans hy.1)),
      neg_sub,Pi.div_apply]
  · have hd : ContDiffAt ℝ 2 (fun y : ℝ => (t-y)*Real.sqrt ((t-a)*(t-b))) x :=
      (contDiffAt_const.sub contDiffAt_id).mul contDiffAt_const
    have hF := (contDiffAt_semicircle_formula hx).div hd
      (mul_ne_zero (sub_ne_zero.mpr (hx.2.trans h).ne') hR.ne')
    apply hF.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [exteriorLineTrace_eq hab (Or.inr h),if_pos hy,abs_of_pos (sub_pos.mpr (hy.2.trans h)),Pi.div_apply]
theorem integrable_line_deficit_of_contDiffAt {f : ℝ → ℝ} (hC : Continuous f)
    {M x : ℝ} (hM : ∀ y, ‖f y‖ ≤ M) (hD : ContDiffAt ℝ 2 f x) :
    Integrable (fun s : ℝ => symmetricDeficit f x s / s^2) := by
  obtain ⟨ε,B,hε,hB,hQ⟩ := exists_local_symmetric_quadratic_of_contDiffAt hD
  have hM0 : 0 ≤ M := (norm_nonneg (f x)).trans (hM x)
  apply integrable_line_dividedDifference (measurable_symmetricDeficit hC.measurable x) hε hB
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM0)
  · exact hQ
  · exact abs_symmetricDeficit_le hM x
theorem differentiableOn_intervalPotentialClosed (a b : ℝ) :
    DifferentiableOn ℂ (intervalPotentialClosed a b) rightHalfPlane := by
  intro z hz
  have hz' : 0 < z.re := hz
  have hN (x : ℝ) : z ≠ (x : ℂ)*I := by
    intro e
    exact hz'.ne' (by simpa using congrArg Complex.re e)
  exact (hasDerivAt_intervalPotentialClosed hz'.le (hN a) (hN b)).differentiableAt.differentiableWithinAt
theorem intervalPotentialClosed_at_infty (a b : ℝ) :
    Tendsto (intervalPotentialClosed a b)
      ((Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 rightHalfPlane) (𝓝 0) :=
  tendsto_zero_of_inverse_norm_bound ((((a+b)/2 : ℝ) : ℂ)*I) (sq_nonneg ((b-a)/2))
    (fun _ hz => norm_intervalPotentialClosed_le hz)
theorem exteriorPotentialClosed_at_infty (a b t : ℝ) :
    Tendsto (exteriorPotentialClosed a b t)
      ((Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 rightHalfPlane) (𝓝 0) := by
  let w : ℂ := (t : ℂ)*I
  let S := arcsineDenominator a b w
  let U := intervalPotentialClosed a b
  have hN := (intervalPotentialClosed_at_infty a b).sub (tendsto_const_nhds (x := U w))
  have hD : Tendsto (fun z : ℂ => (z-w)⁻¹)
    ((Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 rightHalfPlane) (𝓝 0) :=
    tendsto_zero_of_inverse_norm_bound w (by norm_num : (0 : ℝ) ≤ 1) (fun z _ => by
      rw [norm_inv,one_div])
  have h := ((hN.mul hD).div_const S)
  simp only [mul_zero,zero_div] at h
  apply h.congr'
  have hHalf : ∀ᶠ z : ℂ in (Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 rightHalfPlane,
      z ∈ rightHalfPlane :=
    (show ∀ᶠ z : ℂ in 𝓟 rightHalfPlane, z ∈ rightHalfPlane from mem_principal_self _).filter_mono inf_le_right
  filter_upwards [hHalf] with z hz
  have hz0 : 0 < z.re := hz
  have hz' : z ≠ w := by
    intro e
    exact hz0.ne' (by simpa [w] using congrArg Complex.re e)
  rw [exteriorPotentialClosed_eq_quotient hz']
  simp only [div_eq_mul_inv]
  rfl
theorem integrable_semicircle_lineDeficit {a b x : ℝ} (hx : x ∈ Ioo a b) :
    Integrable (fun s => symmetricDeficit (semicircleTrace a b) x s / s^2) := by
  have hC := continuous_semicircleTrace a b
  obtain ⟨M,hM⟩ := bounded_of_supported_interval hC (fun y hy => by
    rw [semicircleTrace_eq (hx.1.trans hx.2).le,if_neg hy])
  exact integrable_line_deficit_of_contDiffAt hC hM (contDiffAt_semicircleTrace hx)
theorem semicircle_lineTraceOperator {a b x : ℝ} (hx : x ∈ Ioo a b) :
    lineTraceOperator (semicircleTrace a b) x = 1 := by
  have hC := continuous_semicircleTrace a b
  obtain ⟨M,hM⟩ := bounded_of_supported_interval hC (fun y hy => by
    rw [semicircleTrace_eq (hx.1.trans hx.2).le,if_neg hy])
  have h := lineTraceOperator_eq_neg_of_halfPlane_extension
    (differentiableOn_intervalPotentialClosed a b)
    (fun y => (continuousAt_intervalPotentialClosed a b (by simp)).continuousWithinAt)
    (intervalPotentialClosed_at_infty a b) hC.measurable hM (fun _ => rfl)
    (intervalPotentialClosed_normal hx)
    (integrable_line_deficit_of_contDiffAt hC hM (contDiffAt_semicircleTrace hx))
  simpa only [neg_neg] using h
theorem exterior_lineTraceOperator {a b t x : ℝ} (hx : x ∈ Ioo a b)
    (ht : t < a ∨ b < t) : lineTraceOperator (exteriorLineTrace a b t) x = 1/(x-t)^2 := by
  have hab := (hx.1.trans hx.2).le
  have hC := continuous_exteriorLineTrace hab ht
  obtain ⟨M,hM⟩ := bounded_of_supported_interval hC (fun y hy => by
    rw [exteriorLineTrace_eq hab ht,if_neg hy])
  have h := lineTraceOperator_eq_neg_of_halfPlane_extension
    (differentiableOn_exteriorPotentialClosed a b t)
    (fun y => (continuousAt_exteriorPotentialClosed hab ht (by simp)).continuousWithinAt)
    (exteriorPotentialClosed_at_infty a b t) hC.measurable hM (fun _ => rfl)
    (exteriorPotentialClosed_normal hx ht)
    (integrable_line_deficit_of_contDiffAt hC hM (contDiffAt_exteriorLineTrace hx ht))
  simpa only [neg_neg] using h
end Krzyz.Proofs.IntervalNormalOperator
end Replay_IntervalNormalOperator
noncomputable section Replay_IntervalExteriorBounds
namespace Krzyz.Proofs.IntervalExteriorBounds
open Set Filter BoundaryCapMap IntervalNormalOperator
open scoped Topology NNReal
def pointKernel (a b t y : ℝ) : ℝ :=
  semicircleTrace a b y / (|t-y| * Real.sqrt ((t-a)*(t-b)))
theorem exteriorLineTrace_eq_pointKernel {a b t y : ℝ} (hab : a ≤ b) (ht : t < a ∨ b < t) :
    exteriorLineTrace a b t y = pointKernel a b t y := by
  by_cases hy : y ∈ Ioo a b
  · rw [exteriorLineTrace_eq hab ht,pointKernel,semicircleTrace_eq hab,if_pos hy,if_pos hy]
  · rw [exteriorLineTrace_eq hab ht,pointKernel,semicircleTrace_eq hab,if_neg hy,if_neg hy,zero_div]
theorem measurable_pointKernel (a b : ℝ) : Measurable (fun p : ℝ × ℝ => pointKernel a b p.1 p.2) := by
  have hT : Continuous fun p : ℝ × ℝ => semicircleTrace a b p.2 :=
    (continuous_semicircleTrace a b).comp continuous_snd
  have hA : Continuous fun p : ℝ × ℝ => p.1-a := continuous_fst.sub continuous_const
  have hB : Continuous fun p : ℝ × ℝ => p.1-b := continuous_fst.sub continuous_const
  have hX := (continuous_fst.sub (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))).abs
  exact hT.measurable.div
    (hX.mul (Real.continuous_sqrt.comp (hA.mul hB))).measurable
theorem strict_exterior_of_separated {a b ε t : ℝ} (hε : 0 < ε)
    (ht : t ≤ a-ε ∨ b+ε ≤ t) : t < a ∨ b < t := by
  rcases ht with h | h
  · exact Or.inl (by linarith only [h,hε])
  · exact Or.inr (by linarith only [h,hε])
theorem separated_distance_estimates {a b ε t : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (ht : t ≤ a-ε ∨ b+ε ≤ t) :
    let d := min |t-a| |t-b|
    ε ≤ d ∧ (∀ y ∈ Icc a b, d ≤ |t-y|) ∧ d ≤ Real.sqrt ((t-a)*(t-b)) := by
  dsimp only
  have hd (y : ℝ) (hy : y ∈ Icc a b) :
      ε ≤ |t-y| ∧ min |t-a| |t-b| ≤ |t-y| := by
    rcases ht with h | h
    · have hta : t-a < 0 := by linarith only [h,hε]
      rw [abs_of_neg (show t-y < 0 by linarith only [hta,hy.1])]
      refine ⟨by linarith only [h,hy.1],
        (min_le_left _ _).trans ?_⟩
      rw [abs_of_neg hta]
      linarith only [hy.1]
    · have htb : 0 < t-b := by linarith only [h,hε]
      rw [abs_of_pos (show 0 < t-y by linarith only [htb,hy.2])]
      refine ⟨by linarith only [h,hy.2],
        (min_le_right _ _).trans ?_⟩
      rw [abs_of_pos htb]
      linarith only [hy.2]
  have hεd := le_min ((hd a ⟨le_rfl,hab⟩).1) ((hd b ⟨hab,le_rfl⟩).1)
  refine ⟨hεd,fun y hy => (hd y hy).2,?_⟩
  have hR : (t-a)*(t-b) = |t-a| * |t-b| := by
    rcases strict_exterior_of_separated hε ht with h | h
    · rw [abs_of_neg (sub_neg.mpr h),abs_of_neg (sub_neg.mpr (h.trans_le hab)),neg_mul_neg]
    · rw [abs_of_pos (sub_pos.mpr (hab.trans_lt h)),abs_of_pos (sub_pos.mpr h)]
  have he := mul_le_mul (min_le_left |t-a| |t-b|) (min_le_right |t-a| |t-b|)
    (hε.le.trans hεd) (abs_nonneg _)
  rw [← hR,← pow_two] at he
  rw [← Real.sqrt_sq (hε.le.trans hεd)]
  exact Real.sqrt_le_sqrt he
theorem exists_separated_reciprocal_majorant {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, (t ≤ a-ε ∨ b+ε ≤ t) → ∀ y ∈ Icc a b,
      1 / (|t-y| * Real.sqrt ((t-a)*(t-b))) ≤ C/(1+t^2) := by
  let K := max |a| |b|
  let C := 2+(1+2*K^2)/ε^2
  have hK : 0 ≤ K := (abs_nonneg a).trans (le_max_left _ _)
  have hε₂ : 0 < ε^2 := sq_pos_of_pos hε
  have hD : 0 ≤ (1+2*K^2)/ε^2 := by positivity
  have hC : 0 < C := by dsimp only [C]; linarith only [hD]
  refine ⟨C,hC,fun t ht y hy => ?_⟩
  let d := min |t-a| |t-b|
  obtain ⟨hεd,hyD,hRD⟩ := separated_distance_estimates hab hε ht
  have hd : 0 < d := hε.trans_le hεd
  have hya : d ≤ |t-y| := hyD y hy
  have hyR : 0 < |t-y| * Real.sqrt ((t-a)*(t-b)) :=
    mul_pos (hd.trans_le hya) (hd.trans_le hRD)
  have hta := abs_add_le (t-a) a
  have htb := abs_add_le (t-b) b
  rw [sub_add_cancel] at hta htb
  have htd : |t|-K ≤ d := le_min
    (by linarith only [hta,le_max_left |a| |b|])
    (by linarith only [htb,le_max_right |a| |b|])
  have ht₂ : t^2 ≤ (d+K)^2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [htd]) 2
  have hE : 1+2*K^2 = ((1+2*K^2)/ε^2)*ε^2 := (div_mul_cancel₀ _ hε₂.ne').symm
  have hE' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hεd 2) hD
  have hBound : 1+t^2 ≤ C*d^2 := by
    dsimp only [C]
    nlinarith only [ht₂,sq_nonneg (d-K),hE,hE']
  have hProd : d^2 ≤ |t-y| * Real.sqrt ((t-a)*(t-b)) := by
    rw [pow_two]
    exact mul_le_mul hya hRD hd.le (abs_nonneg _)
  apply (div_le_div_iff₀ hyR (by positivity : 0 < 1+t^2)).mpr
  rw [one_mul]
  exact hBound.trans (mul_le_mul_of_nonneg_left hProd hC.le)
theorem reciprocal_symmetric_difference_formula
    (u v w d s : ℝ) (hd : d ≠ 0) (hm : d-s ≠ 0) (hp : d+s ≠ 0) :
    2*u/d-v/(d-s)-w/(d+s) =
      ((2*u-v-w) - s*(v-w)/d - (s^2/d)*(v/(d-s)+w/(d+s)))/d := by
  field_simp [hd,hm,hp]
  ring
theorem reciprocal_symmetric_difference_bound
    {u v w d s B M L ε : ℝ} (hε : 0 < ε)
    (hd : ε ≤ d) (hm : ε ≤ d-s) (hp : ε ≤ d+s) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hQ : |2*u-v-w| ≤ B*s^2) (hV : |v| ≤ M) (hW : |w| ≤ M)
    (hVW : |v-w| ≤ L*|s|) :
    |2*u/d-v/(d-s)-w/(d+s)| ≤
      ((B+L/ε+2*M/ε^2)*s^2)/d := by
  have hd₀ := hε.trans_le hd
  have hm₀ := hε.trans_le hm
  have hp₀ := hε.trans_le hp
  have hA : |s*(v-w)/d| ≤ (L/ε)*s^2 := by
    rw [abs_div,abs_mul,abs_of_pos hd₀]
    calc
      _ ≤ (|s| * (L*|s|))/d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hVW (abs_nonneg _)) hd₀.le
      _ = (L*s^2)/d := by rw [← sq_abs s]; ring
      _ ≤ (L*s^2)/ε := div_le_div_of_nonneg_left (mul_nonneg hL (sq_nonneg _)) hε hd
      _ = _ := by ring
  have hS : |v/(d-s)+w/(d+s)| ≤ 2*M/ε := by
    have h₂ (z k : ℝ) (hz : |z| ≤ M) (hk : ε ≤ k) : |z/k| ≤ M/ε := by
      have hk₀ := hε.trans_le hk
      rw [abs_div,abs_of_pos hk₀]
      exact (div_le_div_of_nonneg_right hz hk₀.le).trans
        (div_le_div_of_nonneg_left hM hε hk)
    calc
      _ ≤ |v/(d-s)| + |w/(d+s)| := abs_add_le _ _
      _ ≤ M/ε+M/ε := add_le_add (h₂ v (d-s) hV hm) (h₂ w (d+s) hW hp)
      _ = 2*M/ε := by ring
  have hP : |(s^2/d)*(v/(d-s)+w/(d+s))| ≤ (2*M/ε^2)*s^2 := by
    rw [abs_mul,abs_of_nonneg (div_nonneg (sq_nonneg _) hd₀.le)]
    calc
      _ ≤ (s^2/d)*(2*M/ε) := mul_le_mul_of_nonneg_left hS (div_nonneg (sq_nonneg _) hd₀.le)
      _ ≤ (s^2/ε)*(2*M/ε) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (sq_nonneg _) hε hd) (by positivity)
      _ = _ := by ring
  rw [reciprocal_symmetric_difference_formula _ _ _ _ _ hd₀.ne' hm₀.ne' hp₀.ne',abs_div,abs_of_pos hd₀]
  apply div_le_div_of_nonneg_right _ hd₀.le
  calc
    _ ≤ |2*u-v-w| + |s*(v-w)/d| + |(s^2/d)*(v/(d-s)+w/(d+s))| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ B*s^2+(L/ε)*s^2+(2*M/ε^2)*s^2 := add_le_add (add_le_add hQ hA) hP
    _ = _ := by ring
theorem exists_semicircle_sample_bounds {a b x : ℝ} (hx : x ∈ Ioo a b) :
    ∃ ρ B L : ℝ, 0 < ρ ∧ 0 ≤ B ∧ 0 ≤ L ∧ ∀ s, |s| ≤ ρ →
      x+s ∈ Icc a b ∧ x-s ∈ Icc a b ∧
      |symmetricDeficit (semicircleTrace a b) x s| ≤ B*s^2 ∧
      |semicircleTrace a b (x+s)-semicircleTrace a b (x-s)| ≤ L*|s| := by
  have hd := contDiffAt_semicircleTrace hx
  have hd₁ : ContDiffAt ℝ 1 (semicircleTrace a b) x := hd.of_le (by norm_num)
  obtain ⟨η,B,hη,hB,hQuad⟩ := exists_local_symmetric_quadratic_of_contDiffAt hd
  obtain ⟨L,U,hU,hLip⟩ := hd₁.exists_lipschitzOnWith
  have hO : U ∩ Ioo a b ∈ 𝓝 x := inter_mem hU (isOpen_Ioo.mem_nhds hx)
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hO
  let ρ := min η (r/2)
  refine ⟨ρ,B,2*(L:ℝ),lt_min hη (half_pos hr),hB,by positivity,fun s hs => ?_⟩
  have hs' : |s| < r := (hs.trans (min_le_right _ _)).trans_lt (half_lt_self hr)
  have hp : x+s ∈ U ∩ Ioo a b := hBall (by
    simpa only [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left] using hs')
  have hm : x-s ∈ U ∩ Ioo a b := hBall (by
    simpa only [Metric.mem_ball,Real.dist_eq,show x-s-x = -s by ring,abs_neg] using hs')
  refine ⟨Ioo_subset_Icc_self hp.2,Ioo_subset_Icc_self hm.2,
    hQuad s (hs.trans (min_le_left _ _)),?_⟩
  have hr := hLip.dist_le_mul (x+s) hp.1 (x-s) hm.1
  rw [Real.dist_eq,Real.dist_eq,show x+s-(x-s) = 2*s by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hr
  exact hr.trans_eq (by ring)
theorem exists_separated_pointKernel_bounds {a b ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo a b) :
    ∃ C₀ C₂ ρ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₂ ∧ 0 < ρ ∧
      (∀ t, (t ≤ a-ε ∨ b+ε ≤ t) → ∀ y, |pointKernel a b t y| ≤ C₀/(1+t^2)) ∧
      (∀ t, (t ≤ a-ε ∨ b+ε ≤ t) → ∀ s, |s| ≤ ρ →
        |symmetricDeficit (pointKernel a b t) x s| ≤ (C₂/(1+t^2))*s^2) := by
  have hab := (hx.1.trans hx.2).le
  obtain ⟨C,hC,hG⟩ := exists_separated_reciprocal_majorant hab hε
  obtain ⟨M,hM⟩ := bounded_of_supported_interval (continuous_semicircleTrace a b) (fun y hy => by
    rw [semicircleTrace_eq hab,if_neg hy])
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM x)
  obtain ⟨ρ,B,L,hρ,hB,hL,hLocal⟩ := exists_semicircle_sample_bounds hx
  let A := B+L/ε+2*M/ε^2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨M*C,A*C,ρ,mul_nonneg hM₀ hC.le,mul_nonneg hA hC.le,hρ,?_,?_⟩
  · intro t ht y
    by_cases hy : y ∈ Ioo a b
    · rw [pointKernel,abs_div,abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
      calc
        _ ≤ M/(|t-y| * Real.sqrt ((t-a)*(t-b))) :=
          div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hM y) (by positivity)
        _ = M*(1/(|t-y| * Real.sqrt ((t-a)*(t-b)))) := by rw [mul_one_div]
        _ ≤ M*(C/(1+t^2)) := mul_le_mul_of_nonneg_left (hG t ht y (Ioo_subset_Icc_self hy)) hM₀
        _ = _ := by rw [mul_div_assoc]
    · rw [pointKernel,semicircleTrace_eq hab,if_neg hy,zero_div,abs_zero]
      positivity
  · intro t ht s hs
    let d := |t-x|
    let R := Real.sqrt ((t-a)*(t-b))
    let τ := semicircleTrace a b
    obtain ⟨hp,hm,hQ,hV⟩ := hLocal s hs
    obtain ⟨hE,hY,hR⟩ := separated_distance_estimates hab hε ht
    have hR₀ : 0 < R := hε.trans_le (hE.trans hR)
    have hd : ε ≤ d := hE.trans (hY x (Ioo_subset_Icc_self hx))
    have hsign : ∃ v : ℝ, |v| = |s| ∧ v^2 = s^2 ∧ |t-(x+s)| = d-v ∧ |t-(x-s)| = d+v := by
      rcases ht with h | h
      · have hNeg (y : ℝ) (hy : y ∈ Icc a b) : t-y < 0 := by linarith only [h,hy.1,hε]
        refine ⟨-s,abs_neg s,neg_sq s,?_,?_⟩
        · simp only [d,abs_of_neg (hNeg _ hp),abs_of_neg (hNeg _ (Ioo_subset_Icc_self hx))]
          ring
        · simp only [d,abs_of_neg (hNeg _ hm),abs_of_neg (hNeg _ (Ioo_subset_Icc_self hx))]
          ring
      · have hPos (y : ℝ) (hy : y ∈ Icc a b) : 0 < t-y := by linarith only [h,hy.2,hε]
        refine ⟨s,rfl,rfl,?_,?_⟩
        · simp only [d,abs_of_pos (hPos _ hp),abs_of_pos (hPos _ (Ioo_subset_Icc_self hx))]
          ring
        · simp only [d,abs_of_pos (hPos _ hm),abs_of_pos (hPos _ (Ioo_subset_Icc_self hx))]
          ring
    obtain ⟨v,habs,hsq,hp',hm'⟩ := hsign
    have hdp : ε ≤ d-v := hp' ▸ hE.trans (hY _ hp)
    have hdm : ε ≤ d+v := hm' ▸ hE.trans (hY _ hm)
    have hQ' : |2*τ x-τ (x+s)-τ (x-s)| ≤ B*v^2 := by
      rw [hsq]
      exact hQ
    have hV' : |τ (x+s)-τ (x-s)| ≤ L*|v| := by rwa [habs]
    have hRaw := reciprocal_symmetric_difference_bound hε hd hdp hdm hL hM₀ hQ'
      (show |τ (x+s)| ≤ M from hM (x+s)) (show |τ (x-s)| ≤ M from hM (x-s)) hV'
    have hRound : symmetricDeficit (pointKernel a b t) x s =
        (2*τ x/d-τ (x+s)/(d-v)-τ (x-s)/(d+v))/R := by
      unfold symmetricDeficit pointKernel
      rw [hp',hm']
      change 2*(τ x/(d*R))-τ (x+s)/((d-v)*R)-τ (x-s)/((d+v)*R) = _
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [hRound,abs_div,abs_of_pos hR₀]
    calc
      _ ≤ (A*v^2/d)/R := div_le_div_of_nonneg_right hRaw hR₀.le
      _ = (A*s^2)*(1/(d*R)) := by rw [hsq,div_div,mul_one_div]
      _ ≤ (A*s^2)*(C/(1+t^2)) :=
        mul_le_mul_of_nonneg_left (hG t ht x (Ioo_subset_Icc_self hx)) (mul_nonneg hA (sq_nonneg _))
      _ = _ := by ring
end Krzyz.Proofs.IntervalExteriorBounds
end Replay_IntervalExteriorBounds
noncomputable section Replay_WeldedMaximumPrinciple
namespace Krzyz.WeldedMaximumPrinciple
open MeasureTheory Set
def deficit (v : ℝ → ℝ) (y s : ℝ) : ℝ := 2 * v y - v (y + s) - v (y - s)
theorem deficit_nonneg {v : ℝ → ℝ} {y : ℝ} (hmax : ∀ x, v x ≤ v y) (s : ℝ) :
    0 ≤ deficit v y s := by
  unfold deficit
  linarith only [hmax (y + s), hmax (y - s)]
theorem line_integral_pos {v : ℝ → ℝ} {y : ℝ} (hmax : ∀ x, v x ≤ v y)
    (hy : 0 < v y) (hzero : ∃ R : ℝ, ∀ x, R < |x| → v x = 0)
    (hI : Integrable (fun s : ℝ => deficit v y s / s ^ 2)) :
    0 < ∫ s : ℝ, deficit v y s / s ^ 2 := by
  obtain ⟨R, hR⟩ := hzero
  let B := max 0 R + |y| + 1
  have hBpos : 0 < B := by
    dsimp only [B]
    linarith only [le_max_left (0 : ℝ) R, abs_nonneg y]
  have hnonneg (s : ℝ) : 0 ≤ deficit v y s / s ^ 2 :=
    div_nonneg (deficit_nonneg hmax s) (sq_nonneg _)
  apply (integral_pos_iff_support_of_nonneg hnonneg hI).2
  have hsubset : Ioo B (B + 1) ⊆ Function.support (fun s : ℝ => deficit v y s / s ^ 2) := by
    intro s hs
    have hslo : max 0 R + |y| + 1 < s := hs.1
    have hyplus : R < |y + s| := by
      have this : R < y + s := by linarith only [hslo, neg_abs_le y, le_max_right (0 : ℝ) R]
      exact this.trans_le (le_abs_self _)
    have hyminus : R < |y - s| := by
      have this : R < -(y - s) := by linarith only [hslo, le_abs_self y, le_max_right (0 : ℝ) R]
      exact this.trans_le (neg_le_abs _)
    change deficit v y s / s ^ 2 ≠ 0
    rw [deficit, hR (y + s) hyplus, hR (y - s) hyminus, sub_zero, sub_zero]
    exact (div_pos (mul_pos (by norm_num) hy) (pow_pos (hBpos.trans hs.1) _)).ne'
  have hmeas : 0 < volume (Ioo B (B + 1)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact hmeas.trans_le (measure_mono hsubset)
theorem nonpos_of_welded_difference {g : ℝ → ℝ} {T c₁ c₂ : ℝ}
    (hT : T ≠ 0) (hper : Function.Periodic g T) (hcont : Continuous g)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) {μ : Measure ℝ} {d : ℝ → ℝ}
    (hd : ∀ s, 0 ≤ d s)
    (hlocal : ∀ y, 0 < g y → ∃ v : ℝ → ℝ,
      v y = g y ∧ (∀ t, v t ≤ max 0 (g t)) ∧
      (∃ R : ℝ, ∀ t, R < |t| → v t = 0) ∧
      Integrable (fun s : ℝ => deficit v y s / s ^ 2) ∧
      c₁ * (∫ s : ℝ, deficit g y s / d s ∂μ) + c₂ * (∫ s : ℝ, deficit v y s / s ^ 2) = 0) :
    ∀ x, g x ≤ 0 := by
  obtain ⟨a, ha⟩ := (hper.compact_of_continuous hT hcont).exists_isGreatest (range_nonempty g)
  obtain ⟨y, hy⟩ := ha.1
  have hgmax (t : ℝ) : g t ≤ g y := by
    rw [hy]
    exact ha.2 (mem_range_self t)
  intro x
  by_contra! hx
  have hypos : 0 < g y := hx.trans_le (hgmax x)
  obtain ⟨v, hv, hbound, hzero, hI, heq⟩ := hlocal y hypos
  have hvmax (t : ℝ) : v t ≤ v y := by
    rw [hv]
    exact (hbound t).trans (max_le hypos.le (hgmax t))
  have hline := line_integral_pos hvmax (hv.symm ▸ hypos) hzero hI
  have hperiod : 0 ≤ ∫ s : ℝ, deficit g y s / d s ∂μ :=
    integral_nonneg (fun s => div_nonneg (deficit_nonneg hgmax s) (hd s))
  linarith only [heq, mul_nonneg hc₁ hperiod, mul_pos hc₂ hline]
def localTraceDifference (I J : Set ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  I.indicator u x - J.indicator v x
theorem trace_le_of_contained_intervals {κ : Type*} {u v : ℝ → ℝ} (I J : κ → Set ℝ)
    {T c₁ c₂ : ℝ} (hT : T ≠ 0) (hper : Function.Periodic (fun x => u x - v x) T)
    (hcont : Continuous (fun x => u x - v x)) (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    {μ : Measure ℝ} {d : ℝ → ℝ} (hd : ∀ s, 0 ≤ d s)
    (hv₀ : ∀ x, 0 ≤ v x) (hsub : ∀ i, I i ⊆ J i)
    (hcover : ∀ x, 0 < u x → ∃ i, x ∈ I i)
    (hbounded : ∀ i, ∃ R : ℝ, ∀ t, R < |t| → t ∉ J i)
    (hEq : ∀ i y, y ∈ I i →
      Integrable (fun s : ℝ => deficit (localTraceDifference (I i) (J i) u v) y s / s ^ 2) ∧
      c₁ * (∫ s : ℝ, deficit (fun x => u x - v x) y s / d s ∂μ) +
      c₂ * (∫ s : ℝ, deficit (localTraceDifference (I i) (J i) u v) y s / s ^ 2) = 0) :
    ∀ x, u x ≤ v x := by
  classical
  let g (x : ℝ) := u x - v x
  have hlocal (y : ℝ) (hy : 0 < g y) : ∃ w : ℝ → ℝ,
      w y = g y ∧ (∀ t, w t ≤ max 0 (g t)) ∧
      (∃ R : ℝ, ∀ t, R < |t| → w t = 0) ∧
      Integrable (fun s : ℝ => deficit w y s / s ^ 2) ∧
      c₁ * (∫ s : ℝ, deficit g y s / d s ∂μ) + c₂ * (∫ s : ℝ, deficit w y s / s ^ 2) = 0 := by
    have hy₀ : 0 < u y := (hv₀ y).trans_lt (sub_pos.mp hy)
    obtain ⟨i, hi⟩ := hcover y hy₀
    obtain ⟨hIntegrable, hEquation⟩ := hEq i y hi
    let w := localTraceDifference (I i) (J i) u v
    have hMatch {t : ℝ} (ht : t ∈ I i) : w t = g t := by
      change (I i).indicator u t - (J i).indicator v t = u t - v t
      rw [indicator_of_mem ht, indicator_of_mem (hsub i ht)]
    refine ⟨w, hMatch hi, ?_, ?_, hIntegrable, hEquation⟩
    · intro t
      by_cases ht : t ∈ I i
      · rw [hMatch ht]
        exact le_max_right _ _
      · change (I i).indicator u t - (J i).indicator v t ≤ max 0 (g t)
        rw [indicator_of_notMem ht, zero_sub]
        exact (neg_nonpos.mpr (indicator_nonneg (fun x _ => hv₀ x) t)).trans (le_max_left _ _)
    · obtain ⟨R, hR⟩ := hbounded i
      refine ⟨R, fun t ht => ?_⟩
      have hJ := hR t ht
      have hI : t ∉ I i := fun h => hJ (hsub i h)
      change (I i).indicator u t - (J i).indicator v t = 0
      rw [indicator_of_notMem hI, indicator_of_notMem hJ, sub_self]
  intro x
  exact sub_nonpos.mp (nonpos_of_welded_difference hT hper hcont hc₁ hc₂ hd hlocal x)
theorem interval_subset_of_zero_residual_ae {a b A B : ℝ} {u r : ℝ → ℝ}
    (hu : ∀ x ∈ Ioo a b, 0 < u x)
    (hr : ∀ᵐ x ∂(volume.restrict (Ioo a b)), r x ≤ 0)
    (hstrict : ∀ᵐ x ∂(volume.restrict (Ioo a b)), x ∉ Icc A B → r x < 0)
    (hI : IntegrableOn (fun x => u x * r x) (Ioo a b))
    (hzero : (∫ x in Ioo a b, u x * r x) = 0) : Ioo a b ⊆ Ioo A B := by
  have hsub : Ioo a b ⊆ Icc A B := by
    intro x hx
    by_contra hxR
    let S := Ioo a b \ Icc A B
    let f (y : ℝ) := -(u y * r y)
    let μ := volume.restrict (Ioo a b)
    have hS : IsOpen S := isOpen_Ioo.sdiff isClosed_Icc
    have hSI : S ⊆ Ioo a b := sdiff_subset
    have hNonneg : 0 ≤ᵐ[μ] f := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo a b)),hr]
        with y hy hR
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hu y hy).le hR)
    have hSupp : S ≤ᵐ[μ] Function.support f := by
      filter_upwards [hstrict] with y hy hS'
      exact (neg_pos.mpr (mul_neg_of_pos_of_neg (hu y hS'.1) (hy hS'.2))).ne'
    have hVol : 0 < μ S := by
      change 0 < (volume.restrict (Ioo a b)) S
      rw [Measure.restrict_apply hS.measurableSet, inter_eq_left.mpr hSI]
      exact hS.measure_pos volume ⟨x, hx, hxR⟩
    have hPositive : 0 < ∫ y, f y ∂μ :=
      (integral_pos_iff_support_of_nonneg_ae hNonneg hI.neg).mpr (hVol.trans_le (measure_mono_ae hSupp))
    have hZeroNeg : (∫ y, f y ∂μ) = 0 := by
      change (∫ y in Ioo a b, -(u y * r y)) = 0
      rw [integral_neg, hzero, neg_zero]
    exact hPositive.ne' hZeroNeg
  simpa only [interior_Icc] using (isOpen_Ioo.subset_interior_iff.mpr hsub)
end Krzyz.WeldedMaximumPrinciple
end Replay_WeldedMaximumPrinciple
noncomputable section Replay_LineDirichletUniqueness
namespace Krzyz.Proofs.LineDirichletUniqueness
open Set MeasureTheory BoundaryCapMap
theorem nonpos_of_supported_line_normal_nonpos {a b : ℝ} {f : ℝ → ℝ}
    (hC : Continuous f) (hOutside : ∀ x, x ∉ Ioo a b → f x = 0)
    (hI : ∀ x ∈ Ioo a b, Integrable (fun s : ℝ => symmetricDeficit f x s / s^2))
    (hNormal : ∀ x ∈ Ioo a b, (∫ s : ℝ, symmetricDeficit f x s / s^2) ≤ 0) :
    ∀ x, f x ≤ 0 := by
  intro x
  by_contra! hx
  have hxI : x ∈ Ioo a b := by
    by_contra h
    exact hx.ne' (hOutside x h)
  obtain ⟨y,hy,hMax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc a b).Nonempty from ⟨x,Ioo_subset_Icc_self hxI⟩) hC.continuousOn
  have hyPos : 0 < f y := hx.trans_le (hMax (show x ∈ Icc a b from Ioo_subset_Icc_self hxI))
  have hyI : y ∈ Ioo a b := by
    by_contra h
    exact hyPos.ne' (hOutside y h)
  have hGlobal (t : ℝ) : f t ≤ f y := by
    by_cases ht : t ∈ Icc a b
    · exact hMax ht
    · rw [hOutside t (fun ht' => ht (Ioo_subset_Icc_self ht'))]
      exact hyPos.le
  have hZero : ∃ R : ℝ, ∀ t, R < |t| → f t = 0 := by
    let R := max |a| |b|
    refine ⟨R,?_⟩
    intro t ht
    apply hOutside
    intro hInterval
    have hA : -R ≤ t := (neg_le_neg (le_max_left (|a|) (|b|))).trans
      ((neg_abs_le a).trans hInterval.1.le)
    have hB : t ≤ R := hInterval.2.le.trans ((le_abs_self b).trans (le_max_right (|a|) (|b|)))
    exact (not_lt_of_ge (abs_le.mpr ⟨hA,hB⟩)) ht
  have hPos : 0 < ∫ s : ℝ, symmetricDeficit f y s / s^2 :=
    WeldedMaximumPrinciple.line_integral_pos hGlobal hyPos hZero (hI y hyI)
  exact (not_lt_of_ge (hNormal y hyI)) hPos
theorem eq_of_same_line_normal_and_exterior {a b : ℝ} {f g : ℝ → ℝ}
    (hF : Continuous f) (hG : Continuous g)
    (hOutside : ∀ x, x ∉ Ioo a b → f x = g x)
    (hFI : ∀ x ∈ Ioo a b, Integrable (fun s : ℝ => symmetricDeficit f x s / s^2))
    (hGI : ∀ x ∈ Ioo a b, Integrable (fun s : ℝ => symmetricDeficit g x s / s^2))
    (hSame : ∀ x ∈ Ioo a b, (∫ s : ℝ, symmetricDeficit f x s / s^2) =
      ∫ s : ℝ, symmetricDeficit g x s / s^2) : f = g := by
  have hSide (a₁ a₂ : ℝ → ℝ) (hC₁ : Continuous a₁) (hC₂ : Continuous a₂)
      (hO : ∀ x, x ∉ Ioo a b → a₁ x = a₂ x)
      (hI₁ : ∀ x ∈ Ioo a b, Integrable (fun s : ℝ => symmetricDeficit a₁ x s / s^2))
      (hI₂ : ∀ x ∈ Ioo a b, Integrable (fun s : ℝ => symmetricDeficit a₂ x s / s^2))
      (hN : ∀ x ∈ Ioo a b, (∫ s : ℝ, symmetricDeficit a₁ x s / s^2) = ∫ s : ℝ, symmetricDeficit a₂ x s / s^2) :
      ∀ x, a₁ x ≤ a₂ x := by
    let d := fun x => a₁ x - a₂ x
    have hE (x : ℝ) : (fun s => symmetricDeficit d x s / s^2) =
        fun s => symmetricDeficit a₁ x s / s^2 - symmetricDeficit a₂ x s / s^2 := by
      funext s
      rw [← sub_div]
      congr 1
      unfold symmetricDeficit d
      ring
    have hD := nonpos_of_supported_line_normal_nonpos (f := d) (hC₁.sub hC₂)
      (fun x hx => sub_eq_zero.mpr (hO x hx))
      (fun x hx => by rw [hE]; exact (hI₁ x hx).sub (hI₂ x hx))
      (fun x hx => by rw [hE,integral_sub (hI₁ x hx) (hI₂ x hx),hN x hx,sub_self])
    exact fun x => sub_nonpos.mp (hD x)
  funext x
  exact le_antisymm (hSide f g hF hG hOutside hFI hGI hSame x)
    (hSide g f hG hF (fun y hy => (hOutside y hy).symm) hGI hFI (fun y hy => (hSame y hy).symm) x)
end Krzyz.Proofs.LineDirichletUniqueness
end Replay_LineDirichletUniqueness
noncomputable section Replay_IntervalLineSuperposition
namespace Krzyz.Proofs.IntervalLineSuperposition
open Set Filter MeasureTheory BoundaryCapMap IntervalNormalOperator
open BoundaryExteriorLineTrace
open scoped Topology
theorem symmetricDeficit_add (u v : ℝ → ℝ) (x s : ℝ) :
    symmetricDeficit (u+v) x s = symmetricDeficit u x s + symmetricDeficit v x s := by
  unfold symmetricDeficit
  change 2*(u x+v x)-(u (x+s)+v (x+s))-(u (x-s)+v (x-s)) = _
  ring
theorem symmetricDeficit_mul (r : ℝ) (u : ℝ → ℝ) (x s : ℝ) :
    symmetricDeficit (fun y => r*u y) x s = r*symmetricDeficit u x s := by
  unfold symmetricDeficit
  ring
theorem integrable_lineDeficit_add {u v : ℝ → ℝ} {x : ℝ}
    (hu : Integrable (fun s => symmetricDeficit u x s / s^2))
    (hv : Integrable (fun s => symmetricDeficit v x s / s^2)) :
    Integrable (fun s => symmetricDeficit (u+v) x s / s^2) := by
  simp_rw [symmetricDeficit_add,add_div]
  exact hu.add hv
theorem integrable_lineDeficit_mul {u : ℝ → ℝ} {x : ℝ} (r : ℝ)
    (hu : Integrable (fun s => symmetricDeficit u x s / s^2)) :
    Integrable (fun s => symmetricDeficit (fun y => r*u y) x s / s^2) := by
  simp_rw [symmetricDeficit_mul,mul_div_assoc]
  exact hu.const_mul r
theorem lineTraceOperator_add {u v : ℝ → ℝ} {x : ℝ}
    (hu : Integrable (fun s => symmetricDeficit u x s / s^2))
    (hv : Integrable (fun s => symmetricDeficit v x s / s^2)) :
    lineTraceOperator (u+v) x = lineTraceOperator u x + lineTraceOperator v x := by
  unfold lineTraceOperator
  simp_rw [symmetricDeficit_add,add_div]
  rw [integral_add hu hv,mul_add]
theorem lineTraceOperator_mul (r : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    lineTraceOperator (fun y => r*u y) x = r*lineTraceOperator u x := by
  simp_rw [lineTraceOperator,symmetricDeficit_mul,mul_div_assoc,integral_const_mul]
  ring
theorem lineTraceOperator_integral {f : ℝ → ℝ → ℝ} (hF : ∀ y, Integrable (fun t => f t y)) {x : ℝ}
    (hP : Integrable (fun ts : ℝ × ℝ => symmetricDeficit (f ts.1) x ts.2 / ts.2^2)
      (volume.prod volume)) :
    let g := fun y => ∫ t, f t y
    Integrable (fun s => symmetricDeficit g x s / s^2) ∧
      lineTraceOperator g x = ∫ t, lineTraceOperator (f t) x := by
  dsimp only
  have hD (s : ℝ) :
      symmetricDeficit (fun y => ∫ t, f t y) x s / s^2 =
        ∫ t, symmetricDeficit (f t) x s / s^2 := by
    unfold symmetricDeficit
    have h₁ : Integrable (fun t => 2*f t x-f t (x+s)) :=
      ((hF x).const_mul 2).sub (hF (x+s))
    have h₂ : (∫ t, 2*f t x-f t (x+s)-f t (x-s)) =
        (∫ t, 2*f t x-f t (x+s)) - ∫ t, f t (x-s) :=
      integral_sub h₁ (hF (x-s))
    have h₃ : (∫ t, 2*f t x-f t (x+s)) =
        (∫ t, 2*f t x) - ∫ t, f t (x+s) := integral_sub ((hF x).const_mul 2) (hF (x+s))
    rw [integral_div,h₂,h₃,integral_const_mul]
  constructor
  · simpa only [hD] using hP.integral_prod_right
  · unfold lineTraceOperator
    simp_rw [hD]
    have hSwap := integral_integral_swap (f := fun t s => symmetricDeficit (f t) x s / s^2) hP
    rw [← hSwap,integral_const_mul]
theorem radial_eq_semicircle_add_exterior_integral {a b : ℝ} (hab : a < b) {u e : ℝ → ℝ}
    (hu : Continuous u) (hu₀ : ∀ y, y ∉ Ioo a b → u y = 0)
    (huI : ∀ x ∈ Ioo a b, Integrable (fun s => symmetricDeficit u x s / s^2))
    (heExt : ∀ t, e t ≠ 0 → t < a ∨ b < t)
    (hNormal : ∀ x ∈ Ioo a b,
      2*lineTraceOperator u x = 1+Real.pi⁻¹*(∫ t : ℝ, e t/(x-t)^2))
    (hF : ∀ y, Integrable (fun t => e t*exteriorLineTrace a b t y))
    (hC : Continuous (fun y => ∫ t : ℝ, e t*exteriorLineTrace a b t y))
    (hP : ∀ x ∈ Ioo a b, Integrable
      (fun ts : ℝ × ℝ =>
        symmetricDeficit (fun y => e ts.1*exteriorLineTrace a b ts.1 y) x ts.2 / ts.2^2)
      (volume.prod volume)) :
    ∀ x, 2*u x = semicircleTrace a b x +
      Real.pi⁻¹*(∫ t : ℝ, e t*exteriorLineTrace a b t x) := by
  let E := fun x => ∫ t : ℝ, e t*exteriorLineTrace a b t x
  let Q := fun x => semicircleTrace a b x + Real.pi⁻¹*E x
  have hT (x : ℝ) (hx : x ∈ Ioo a b) := integrable_semicircle_lineDeficit hx
  have hE₀ (x : ℝ) (hx : x ∉ Ioo a b) : E x = 0 := by
    have hzero : E x = ∫ t : ℝ, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : e t = 0
      · rw [ht,zero_mul]
      · rw [exteriorLineTrace_eq hab.le (heExt t ht),if_neg hx,mul_zero]
    rw [hzero,integral_zero]
  have hQ₀ (x : ℝ) (hx : x ∉ Ioo a b) : Q x = 0 := by
    simp only [Q,semicircleTrace_eq hab.le,if_neg hx,hE₀ x hx,mul_zero,add_zero]
  have hE (x : ℝ) (hx : x ∈ Ioo a b) := lineTraceOperator_integral hF (hP x hx)
  have hQIntegrable (x : ℝ) (hx : x ∈ Ioo a b) :
      Integrable (fun s => symmetricDeficit Q x s / s^2) :=
    integrable_lineDeficit_add (hT x hx) (integrable_lineDeficit_mul Real.pi⁻¹ (hE x hx).1)
  have hEOperator (x : ℝ) (hx : x ∈ Ioo a b) :
      lineTraceOperator E x = ∫ t : ℝ, e t/(x-t)^2 := by
    rw [(hE x hx).2]
    apply integral_congr_ae
    filter_upwards with t
    rw [lineTraceOperator_mul]
    by_cases he : e t = 0
    · rw [he,zero_mul,zero_div]
    · rw [exterior_lineTraceOperator hx (heExt t he),mul_one_div]
  have hNorm (x : ℝ) (hx : x ∈ Ioo a b) :
      lineTraceOperator (fun y => 2*u y) x = lineTraceOperator Q x := by
    rw [lineTraceOperator_mul, hNormal x hx]
    change _ = lineTraceOperator (semicircleTrace a b + fun y => Real.pi⁻¹*E y) x
    rw [lineTraceOperator_add (hT x hx) (integrable_lineDeficit_mul Real.pi⁻¹ (hE x hx).1),
      lineTraceOperator_mul,semicircle_lineTraceOperator hx,hEOperator x hx]
  have hQ : Continuous Q := (continuous_semicircleTrace a b).add (continuous_const.mul hC)
  have hEq := LineDirichletUniqueness.eq_of_same_line_normal_and_exterior
    (continuous_const.mul hu) hQ (a := a) (b := b)
    (fun y hy => by
      change 2*u y = Q y
      rw [hu₀ y hy,hQ₀ y hy,mul_zero])
    (fun x hx => integrable_lineDeficit_mul 2 (huI x hx)) hQIntegrable
    (fun x hx => by
      apply mul_left_cancel₀ (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
      exact hNorm x hx)
  exact fun x => congrFun hEq x
end Krzyz.Proofs.IntervalLineSuperposition
end Replay_IntervalLineSuperposition
noncomputable section Replay_IntervalSeparatedResponse
namespace Krzyz.Proofs.IntervalSeparatedResponse
open Set Filter MeasureTheory BoundaryCapMap IntervalExteriorBounds IntervalNormalOperator
  IntervalLineSuperposition
theorem dividedDifference_majorant {D w B M ρ s : ℝ}
    (hw : 0 ≤ w) (hB : 0 ≤ B) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hSmall : |s| ≤ ρ → |D| ≤ w*B*s^2) (hLarge : |D| ≤ w*M) :
    |D/s^2| ≤ w*(max (B*(1+ρ^2)) (M*(1+(ρ^2)⁻¹))/(1+s^2)) := by
  let K := max (B*(1+ρ^2)) (M*(1+(ρ^2)⁻¹))
  have hK : 0 ≤ K := (mul_nonneg hB (by positivity)).trans (le_max_left _ _)
  by_cases hs : s = 0
  · subst s
    simpa only [zero_pow two_ne_zero,div_zero,abs_zero,add_zero,div_one] using mul_nonneg hw hK
  have hs₂ : 0 < s^2 := sq_pos_of_ne_zero hs
  have h₁ : 0 < 1+s^2 := by positivity
  rw [abs_div,abs_of_pos hs₂,← mul_div_assoc]
  apply (div_le_div_iff₀ hs₂ h₁).mpr
  by_cases hs' : |s| ≤ ρ
  · have h := pow_le_pow_left₀ (abs_nonneg s) hs' 2
    rw [sq_abs] at h
    calc
      _ ≤ (w*B*s^2)*(1+s^2) := mul_le_mul_of_nonneg_right (hSmall hs') h₁.le
      _ ≤ (w*B*s^2)*(1+ρ^2) := mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by positivity)
      _ = w*(B*(1+ρ^2))*s^2 := by ring
      _ ≤ w*K*s^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hw) hs₂.le
  · have h := pow_le_pow_left₀ hρ.le (le_of_not_ge hs') 2
    rw [sq_abs] at h
    have hρ₂ := sq_pos_of_pos hρ
    have hD : 1 ≤ s^2/ρ^2 := (one_le_div₀ hρ₂).mpr h
    calc
      _ ≤ (w*M)*(1+s^2) := mul_le_mul_of_nonneg_right hLarge h₁.le
      _ ≤ (w*M)*(s^2/ρ^2+s^2) := mul_le_mul_of_nonneg_left (add_le_add hD le_rfl) (by positivity)
      _ = w*(M*(1+(ρ^2)⁻¹))*s^2 := by ring
      _ ≤ w*K*s^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hw) hs₂.le
theorem weighted_pointKernel_eq_exteriorLineTrace {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    {e : ℝ → ℝ} (hSep : ∀ t, e t ≠ 0 → t ≤ a-ε ∨ b+ε ≤ t) (t y : ℝ) :
    e t*pointKernel a b t y = e t*exteriorLineTrace a b t y := by
  by_cases ht : e t = 0
  · rw [ht,zero_mul,zero_mul]
  · rw [exteriorLineTrace_eq_pointKernel hab (strict_exterior_of_separated hε (hSep t ht))]
theorem weighted_pointKernel_measurable (a b : ℝ) {e : ℝ → ℝ} (he : Measurable e) :
    Measurable (fun p : ℝ × ℝ => e p.1*pointKernel a b p.1 p.2) :=
  (he.comp measurable_fst).mul (measurable_pointKernel a b)
theorem separated_response_integrability {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    {e : ℝ → ℝ} (he : Measurable e) {M : ℝ} (hM : ∀ t, |e t| ≤ M)
    (hSep : ∀ t, e t ≠ 0 → t ≤ a-ε ∨ b+ε ≤ t) :
    (∀ y, Integrable (fun t => e t*exteriorLineTrace a b t y)) ∧
    Continuous (fun y => ∫ t : ℝ, e t*exteriorLineTrace a b t y) ∧
    (∀ x ∈ Ioo a b, Integrable
      (fun ts : ℝ × ℝ =>
        symmetricDeficit (fun y => e ts.1*exteriorLineTrace a b ts.1 y) x ts.2 / ts.2^2)
      (volume.prod volume)) := by
  let f (t y : ℝ) := e t*pointKernel a b t y
  let w (t : ℝ) := (1+t^2)⁻¹
  have hf : ∀ t y, f t y = e t*exteriorLineTrace a b t y :=
    weighted_pointKernel_eq_exteriorLineTrace hab.le hε hSep
  have hMeasure : Measurable (Function.uncurry f) := weighted_pointKernel_measurable a b he
  have hwInt : Integrable w := integrable_inv_one_add_sq
  have hw₀ (t : ℝ) : 0 ≤ w t := by dsimp only [w]; positivity
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hPoint {A : ℝ} (hA : 0 ≤ A)
      (hF : ∀ t, (t ≤ a-ε ∨ b+ε ≤ t) → ∀ y, |pointKernel a b t y| ≤ A/(1+t^2))
      (t y : ℝ) : |f t y| ≤ (M*A)*w t := by
    by_cases ht : e t = 0
    · simp only [f,ht,zero_mul,abs_zero]
      exact mul_nonneg (mul_nonneg hM₀ hA) (hw₀ t)
    · simp only [f,abs_mul]
      calc
        _ ≤ M*(A/(1+t^2)) :=
          mul_le_mul (hM t) (hF t (hSep t ht) y) (abs_nonneg _) hM₀
        _ = _ := by simp only [w,div_eq_mul_inv,mul_assoc]
  have hMeas (y : ℝ) : Measurable (fun t => f t y) :=
    hMeasure.comp (measurable_id.prodMk measurable_const)
  have hCont (t : ℝ) : Continuous (f t) := by
    by_cases ht : e t = 0
    · simpa only [f,ht,zero_mul] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
    · have hF : f t = fun y => e t*exteriorLineTrace a b t y := funext (hf t)
      rw [hF]
      exact continuous_const.mul (continuous_exteriorLineTrace hab.le
        (strict_exterior_of_separated hε (hSep t ht)))
  obtain ⟨A,_,_,hA,_,_,hF,_⟩ :=
    exists_separated_pointKernel_bounds hε (show (a+b)/2 ∈ Ioo a b from ⟨by linarith,by linarith⟩)
  have hBoundInt := hwInt.const_mul (M*A)
  have hSlice (y : ℝ) : Integrable (fun t => f t y) :=
    hBoundInt.mono' (hMeas y).aestronglyMeasurable
      (Eventually.of_forall fun t => hPoint hA hF t y)
  have hIntegralCont : Continuous (fun y => ∫ t : ℝ, f t y) :=
    continuous_of_dominated (fun y => (hMeas y).aestronglyMeasurable)
      (fun y => Eventually.of_forall fun t => hPoint hA hF t y) hBoundInt (Eventually.of_forall hCont)
  refine ⟨fun y => (funext fun t => hf t y) ▸ hSlice y,?_,?_⟩
  · simpa only [hf] using hIntegralCont
  · intro x hx
    obtain ⟨C₀,C₂,r,hC₀,hC₂,hr,hGlobal,hLocal⟩ := exists_separated_pointKernel_bounds hε hx
    have hMDef (t s : ℝ) : |symmetricDeficit (f t) x s| ≤ w t*(4*(M*C₀)) := by
      have h := abs_symmetricDeficit_le (fun y => hPoint hC₀ hGlobal t y) x s
      calc
        _ ≤ 4*((M*C₀)*w t) := h
        _ = _ := by ring
    have hBDef (t s : ℝ) (hs : |s| ≤ r) :
        |symmetricDeficit (f t) x s| ≤ w t*(M*C₂)*s^2 := by
      by_cases ht : e t = 0
      · simp only [f,ht,zero_mul,symmetricDeficit,mul_zero,sub_zero,abs_zero]
        exact mul_nonneg (mul_nonneg (hw₀ t) (mul_nonneg hM₀ hC₂)) (sq_nonneg _)
      · have hD : symmetricDeficit (f t) x s = e t*symmetricDeficit (pointKernel a b t) x s := by
          unfold symmetricDeficit f
          ring
        rw [hD,abs_mul]
        calc
          _ ≤ M*((C₂/(1+t^2))*s^2) :=
            mul_le_mul (hM t) (hLocal t (hSep t ht) s hs) (abs_nonneg _) hM₀
          _ = _ := by unfold w; ring
    let K := max ((M*C₂)*(1+r^2)) ((4*(M*C₀))*(1+(r^2)⁻¹))
    have hInt : Integrable (fun p : ℝ × ℝ => w p.1*(K/(1+p.2^2))) (volume.prod volume) :=
      hwInt.mul_prod (by simpa only [w,div_eq_mul_inv] using hwInt.const_mul K)
    have hEval (g : ℝ × ℝ → ℝ) (hg : Measurable g) :
        Measurable (fun p : ℝ × ℝ => f p.1 (g p)) := hMeasure.comp (measurable_fst.prodMk hg)
    have hD : Measurable (fun p : ℝ × ℝ => symmetricDeficit (f p.1) x p.2/p.2^2) :=
      (((measurable_const.mul (hEval (fun _ => x) measurable_const)).sub
        (hEval _ (measurable_const.add measurable_snd))).sub
        (hEval _ (measurable_const.sub measurable_snd))).div (measurable_snd.pow_const 2)
    have hProd : Integrable (fun p : ℝ × ℝ => symmetricDeficit (f p.1) x p.2/p.2^2) (volume.prod volume) :=
      hInt.mono' hD.aestronglyMeasurable (Eventually.of_forall fun p =>
        dividedDifference_majorant (hw₀ p.1) (mul_nonneg hM₀ hC₂) (by positivity) hr
          (hBDef p.1 p.2) (hMDef p.1 p.2))
    simpa only [show ∀ t, f t = fun y => e t*exteriorLineTrace a b t y from fun t => funext (hf t)]
      using hProd
theorem radial_eq_semicircle_add_separated_exterior {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    {u e : ℝ → ℝ} (hu : Continuous u) (hu₀ : ∀ y, y ∉ Ioo a b → u y = 0)
    (huI : ∀ x ∈ Ioo a b, Integrable (fun s => symmetricDeficit u x s / s^2))
    (he : Measurable e) {M : ℝ} (hM : ∀ t, |e t| ≤ M)
    (hSep : ∀ t, e t ≠ 0 → t ≤ a-ε ∨ b+ε ≤ t)
    (hNormal : ∀ x ∈ Ioo a b,
      2*lineTraceOperator u x = 1+Real.pi⁻¹*(∫ t : ℝ, e t/(x-t)^2)) :
    ∀ x, 2*u x = semicircleTrace a b x +
      Real.pi⁻¹*(∫ t : ℝ, e t*pointKernel a b t x) := by
  obtain ⟨hF,hC,hP⟩ := separated_response_integrability hab hε he hM hSep
  have h := radial_eq_semicircle_add_exterior_integral hab hu hu₀ huI
    (fun t ht => strict_exterior_of_separated hε (hSep t ht)) hNormal hF hC hP
  intro x
  simpa only [weighted_pointKernel_eq_exteriorLineTrace hab.le hε hSep] using h x
end Krzyz.Proofs.IntervalSeparatedResponse
end Replay_IntervalSeparatedResponse
noncomputable section Replay_ExteriorPointTest
namespace Krzyz.Proofs.ExteriorPointTest
open Set Filter MeasureTheory
def torsion (c r x : ℝ) : ℝ := Real.sqrt (r^2-(x-c)^2)
def intervalPoisson (c r x t : ℝ) : ℝ :=
  torsion c r x / (Real.pi * |t-x| * Real.sqrt ((t-(c-r))*(t-(c+r))))
def signedPoissonMoment (c r : ℝ) (weight : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x in Ioo (c-r) (c+r), weight x*torsion c r x/(1-s*((x-c)/r))
theorem exterior_distance_pos {c r t : ℝ} (hr : 0 < r)
    (ht : t ∈ Iio (c-r) ∪ Ioi (c+r)) : r < |t-c| := by
  rcases ht with h | h
  · rw [abs_of_neg (show t-c < 0 by linarith [show t<c-r from h])]
    linarith [show t<c-r from h]
  · rw [abs_of_pos (show 0 < t-c by linarith [show c+r<t from h])]
    linarith [show c+r<t from h]
theorem exterior_response_eq_signed_moment {c r t : ℝ} (hr : 0 < r)
    (weight : ℝ → ℝ) (ht : t ∈ Iio (c-r) ∪ Ioi (c+r)) :
    (∫ x in Ioo (c-r) (c+r), weight x*intervalPoisson c r x t) =
      (Real.pi * |t-c| * Real.sqrt ((t-(c-r))*(t-(c+r))))⁻¹ *
        signedPoissonMoment c r weight (r/(t-c)) := by
  have hd := exterior_distance_pos hr ht
  have htc : t-c ≠ 0 := by
    intro he
    rw [he,abs_zero] at hd
    exact (not_lt_of_ge hr.le) hd
  rw [signedPoissonMoment, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have he : |t-x| = |t-c| * (1-(r/(t-c))*((x-c)/r)) := by
    rcases ht with h | h
    · have hneg : t-x < 0 := sub_neg.mpr ((show t<c-r from h).trans hx.1)
      rw [abs_of_neg hneg,abs_of_neg (show t-c<0 by linarith [show t<c-r from h])]
      field_simp [hr.ne',htc]
      ring
    · have hpos : 0 < t-x := sub_pos.mpr (hx.2.trans (show c+r<t from h))
      rw [abs_of_pos hpos,abs_of_pos (show 0<t-c by linarith [show c+r<t from h])]
      field_simp [hr.ne',htc]
      ring
  change weight x*intervalPoisson c r x t =
    (Real.pi * |t-c| * Real.sqrt ((t-(c-r))*(t-(c+r))))⁻¹ *
      (weight x*torsion c r x/(1-(r/(t-c))*((x-c)/r)))
  unfold intervalPoisson
  rw [he]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
theorem integral_mul_le_half_torsion_of_signed_moments {c r : ℝ} (hr : 0 < r)
    (u weight e : ℝ → ℝ) (hW : Measurable weight)
    {M : ℝ} (hBound : ∀ x, ‖weight x‖ ≤ M)
    (he : ∀ t, 0 ≤ e t)
    (hProd : Integrable
      (fun p : ℝ × ℝ => weight p.1*(intervalPoisson c r p.1 p.2*e p.2))
      ((volume.restrict (Ioo (c-r) (c+r))).prod (volume.restrict (Iio (c-r) ∪ Ioi (c+r)))))
    (hRep : ∀ᵐ x ∂(volume.restrict (Ioo (c-r) (c+r))),
      2*u x = torsion c r x + ∫ t in Iio (c-r) ∪ Ioi (c+r), intervalPoisson c r x t*e t)
    (hPlus : ∀ s ∈ Ioo (0 : ℝ) 1, signedPoissonMoment c r weight s ≤ 0)
    (hMinus : ∀ s ∈ Ioo (0 : ℝ) 1, signedPoissonMoment c r weight (-s) ≤ 0) :
    (∫ x in Ioo (c-r) (c+r), u x*weight x) ≤
      (1/2:ℝ)*(∫ x in Ioo (c-r) (c+r), torsion c r x*weight x) ∧
    ((∫ x in Ioo (c-r) (c+r), torsion c r x*weight x) < 0 →
      (∫ x in Ioo (c-r) (c+r), u x*weight x) < 0) := by
  let μ := (volume : Measure ℝ).restrict (Ioo (c-r) (c+r))
  let ν := (volume : Measure ℝ).restrict (Iio (c-r) ∪ Ioi (c+r))
  let F (p : ℝ × ℝ) := weight p.1*(intervalPoisson c r p.1 p.2*e p.2)
  let E (x : ℝ) := ∫ t, intervalPoisson c r x t*e t ∂ν
  have hF : Integrable F (μ.prod ν) := hProd
  have hτ : Integrable (fun x => torsion c r x*weight x) μ := by
    apply IntegrableOn.of_bound measure_Ioo_lt_top
      ((show Measurable (torsion c r) by unfold torsion; fun_prop).mul hW).aestronglyMeasurable
      (r*M)
    filter_upwards with x
    have hτ0 : 0 ≤ torsion c r x := Real.sqrt_nonneg _
    have hτr : torsion c r x ≤ r :=
      (Real.sqrt_le_left hr.le).mpr (by nlinarith only [sq_nonneg (x-c)])
    change ‖torsion c r x*weight x‖ ≤ r*M
    rw [norm_mul,Real.norm_eq_abs (torsion c r x),abs_of_nonneg hτ0]
    exact mul_le_mul hτr (hBound x) (norm_nonneg _) hr.le
  have hPoint (x : ℝ) : (∫ t, F (x,t) ∂ν) = E x*weight x := by
    dsimp [F,E]
    rw [integral_const_mul,mul_comm (weight x)]
  have hE : Integrable (fun x => E x*weight x) μ := by
    simpa only [hPoint] using hF.integral_prod_left
  have hExt : (∫ x, E x*weight x ∂μ) ≤ 0 := by
    calc
      _ = ∫ x, (∫ t, F (x,t) ∂ν) ∂μ := by simp_rw [hPoint]
      _ = ∫ t, (∫ x, F (x,t) ∂μ) ∂ν :=
        (integral_prod F hF).symm.trans (integral_prod_symm F hF)
      _ ≤ 0 := by
        apply integral_nonpos_of_ae
        filter_upwards [ae_restrict_mem (measurableSet_Iio.union measurableSet_Ioi)] with t ht
        have hT := exterior_distance_pos hr ht
        have hS : r/|t-c| ∈ Ioo (0:ℝ) 1 :=
          ⟨div_pos hr (hr.trans hT),(div_lt_one (hr.trans hT)).mpr hT⟩
        have hMoment : signedPoissonMoment c r weight (r/(t-c)) ≤ 0 := by
          rcases ht with hl | hh
          · rw [abs_of_neg (show t-c<0 by linarith [show t<c-r from hl]),div_neg] at hS
            simpa only [neg_neg] using hMinus (-(r/(t-c))) hS
          · rw [abs_of_pos (show 0<t-c by linarith [show c+r<t from hh])] at hS
            exact hPlus _ hS
        change (∫ x, weight x*(intervalPoisson c r x t*e t) ∂μ) ≤ 0
        have hFactor (x : ℝ) : weight x*(intervalPoisson c r x t*e t) =
            e t*(weight x*intervalPoisson c r x t) := by ring
        simp_rw [hFactor,integral_const_mul]
        rw [exterior_response_eq_signed_moment hr weight ht]
        exact mul_nonpos_of_nonneg_of_nonpos (he t)
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hMoment)
  have hEq : 2*(∫ x, u x*weight x ∂μ) =
      (∫ x, torsion c r x*weight x ∂μ) + ∫ x, E x*weight x ∂μ := by
    rw [← integral_const_mul,← integral_add hτ hE]
    apply integral_congr_ae
    filter_upwards [hRep] with x hx
    change 2*u x = torsion c r x+E x at hx
    rw [← mul_assoc,hx,add_mul]
  exact ⟨by linarith only [hEq,hExt],fun h => by linarith only [hEq,hExt,h]⟩
end Krzyz.Proofs.ExteriorPointTest
end Replay_ExteriorPointTest
noncomputable section Replay_IntervalSeparatedPointTest
namespace Krzyz.Proofs.IntervalSeparatedPointTest
open Filter Set MeasureTheory BoundaryCapMap IntervalNormalOperator IntervalExteriorBounds
  IntervalSeparatedResponse ExteriorPointTest
theorem semicircle_eq_torsion {c r x : ℝ} (hr : 0 < r) (hx : x ∈ Ioo (c-r) (c+r)) :
    semicircleTrace (c-r) (c+r) x = torsion c r x := by
  rw [semicircleTrace_eq (by linarith only [hr] : c-r ≤ c+r),if_pos hx,torsion]
  congr 1
  ring
theorem pointKernel_eq_pi_mul_poisson {c r x t : ℝ} (hr : 0 < r)
    (hx : x ∈ Ioo (c-r) (c+r)) :
    intervalPoisson c r x t = Real.pi⁻¹*pointKernel (c-r) (c+r) t x := by
  rw [intervalPoisson,pointKernel,semicircle_eq_torsion hr hx]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
theorem measurable_intervalPoisson (c r : ℝ) :
    Measurable (fun p : ℝ×ℝ => intervalPoisson c r p.1 p.2) := by
  unfold intervalPoisson torsion
  fun_prop
theorem signedPoissonMoment_translate (c r shift s : ℝ) (w : ℝ → ℝ) :
    signedPoissonMoment (c+shift) r (fun x => w (x-shift)) s =
      signedPoissonMoment c r w s := by
  let A := Ioo (c-r) (c+r)
  let B := Ioo ((c+shift)-r) ((c+shift)+r)
  let f := fun x => w x*torsion c r x/(1-s*((x-c)/r))
  unfold signedPoissonMoment
  change (∫ x in B, w (x-shift)*torsion (c+shift) r x/(1-s*((x-(c+shift))/r))) =
    ∫ x in A, f x
  rw [← integral_indicator (show MeasurableSet A from measurableSet_Ioo),
    ← integral_indicator (show MeasurableSet B from measurableSet_Ioo)]
  calc
    _ = ∫ x : ℝ, A.indicator f (x+(-shift)) := by
      apply integral_congr_ae
      filter_upwards with x
      have hI : x ∈ B ↔ x+(-shift) ∈ A := by
        change (c+shift-r < x ∧ x < c+shift+r) ↔
          (c-r < x+(-shift) ∧ x+(-shift) < c+r)
        constructor <;> intro hx <;> exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
      by_cases h : x ∈ B
      · rw [indicator_of_mem h,indicator_of_mem (hI.mp h)]
        simp only [f,torsion]
        have e₁ : x+(-shift)-c = x-(c+shift) := by ring
        rw [e₁,← sub_eq_add_neg x shift]
      · rw [indicator_of_notMem h,indicator_of_notMem (fun h' => h (hI.mpr h'))]
    _ = _ := integral_add_right_eq_self (A.indicator f) (-shift)
theorem radial_integral_le_half_torsion_of_signed_moments {c r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    {u e w : ℝ → ℝ} (hu : Continuous u)
    (hu₀ : ∀ y, y ∉ Ioo (c-r) (c+r) → u y = 0)
    (huI : ∀ x ∈ Ioo (c-r) (c+r), Integrable (fun s => symmetricDeficit u x s/s^2))
    (he : Measurable e) {M B : ℝ} (hM : ∀ t, |e t| ≤ M) (he₀ : ∀ t, 0 ≤ e t)
    (hSep : ∀ t, e t ≠ 0 → t ≤ (c-r)-ε ∨ (c+r)+ε ≤ t)
    (hNormal : ∀ x ∈ Ioo (c-r) (c+r),
      2*lineTraceOperator u x = 1+Real.pi⁻¹*(∫ t : ℝ, e t/(x-t)^2))
    (hw : Measurable w) (hB : ∀ x, ‖w x‖ ≤ B)
    (hPlus : ∀ s ∈ Ioo (0 : ℝ) 1, signedPoissonMoment c r w s ≤ 0)
    (hMinus : ∀ s ∈ Ioo (0 : ℝ) 1, signedPoissonMoment c r w (-s) ≤ 0) :
    (∫ x in Ioo (c-r) (c+r), u x*w x) ≤ (1/2:ℝ)*(∫ x in Ioo (c-r) (c+r), torsion c r x*w x) ∧
    ((∫ x in Ioo (c-r) (c+r), torsion c r x*w x) < 0 →
      (∫ x in Ioo (c-r) (c+r), u x*w x) < 0) := by
  let A := Ioo (c-r) (c+r)
  let E := Iio (c-r) ∪ Ioi (c+r)
  let μ := (volume : Measure ℝ).restrict A
  let ν := (volume : Measure ℝ).restrict E
  let K := pointKernel (c-r) (c+r)
  have hE : MeasurableSet E := measurableSet_Iio.union measurableSet_Ioi
  have hA : MeasurableSet A := measurableSet_Ioo
  have hab : c-r < c+r := by linarith only [hr]
  have hC : c ∈ A := ⟨by linarith only [hr],by linarith only [hr]⟩
  have hResp := radial_eq_semicircle_add_separated_exterior hab hε hu hu₀ huI he hM hSep hNormal
  obtain ⟨C,_,_,hC₀,_,_,hKernel,_⟩ := exists_separated_pointKernel_bounds hε hC
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM c)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB c)
  have hπ : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  have hWeight (p : ℝ×ℝ) (hx : p.1 ∈ A) :
      ‖w p.1*(intervalPoisson c r p.1 p.2*e p.2)‖ ≤
        B*(Real.pi⁻¹*(C*M))/(1+p.2^2) := by
    by_cases ht : e p.2 = 0
    · rw [ht,mul_zero,mul_zero,norm_zero]
      positivity
    · rw [pointKernel_eq_pi_mul_poisson hr hx,norm_mul,norm_mul,norm_mul,
        Real.norm_of_nonneg hπ]
      have hK : ‖K p.2 p.1‖ ≤ C/(1+p.2^2) :=
        hKernel p.2 (hSep p.2 ht) p.1
      calc
        _ ≤ B*((Real.pi⁻¹*(C/(1+p.2^2)))*M) := mul_le_mul (hB p.1)
          (mul_le_mul (mul_le_mul_of_nonneg_left hK hπ) (hM p.2) (abs_nonneg _) (by positivity))
          (by positivity) hB₀
        _ = _ := by ring
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hBoundInt : Integrable (fun t : ℝ => B*(Real.pi⁻¹*(C*M))/(1+t^2)) ν := by
    simpa only [div_eq_mul_inv] using
      (integrable_inv_one_add_sq.const_mul (B*(Real.pi⁻¹*(C*M)))).mono_measure Measure.restrict_le_self
  have hConst : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const _
  have hMaj : Integrable (fun p : ℝ×ℝ => B*(Real.pi⁻¹*(C*M))/(1+p.2^2)) (μ.prod ν) := by
    simpa only [one_mul] using hConst.mul_prod hBoundInt
  have hMeas : Measurable (fun p : ℝ×ℝ => w p.1*(intervalPoisson c r p.1 p.2*e p.2)) :=
    (hw.comp measurable_fst).mul ((measurable_intervalPoisson c r).mul (he.comp measurable_snd))
  have hAE : ∀ᵐ p : ℝ×ℝ ∂(μ.prod ν), p.1 ∈ A := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst hA)).mpr
    filter_upwards [(ae_restrict_mem hA : ∀ᵐ x ∂μ, x ∈ A)] with x hx
    exact Eventually.of_forall fun _ => hx
  have hProd := hMaj.mono' hMeas.aestronglyMeasurable (hAE.mono fun p hp => hWeight p hp)
  have hRep : ∀ᵐ x ∂μ, 2*u x = torsion c r x + ∫ t in E, intervalPoisson c r x t*e t := by
    filter_upwards [(ae_restrict_mem hA : ∀ᵐ x ∂μ, x ∈ A)] with x hx
    rw [hResp x,semicircle_eq_torsion hr hx,← integral_const_mul]
    rw [← integral_indicator hE]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ E
    · rw [indicator_of_mem ht,pointKernel_eq_pi_mul_poisson hr hx]
      ring
    · have hzero : e t = 0 := by
        by_contra hn
        exact ht (strict_exterior_of_separated hε (hSep t hn))
      rw [indicator_of_notMem ht,hzero,zero_mul,mul_zero]
  exact integral_mul_le_half_torsion_of_signed_moments hr u w e hw hB he₀ hProd hRep hPlus hMinus
end Krzyz.Proofs.IntervalSeparatedPointTest
end Replay_IntervalSeparatedPointTest
noncomputable section Replay_ReferenceFiniteAngular
namespace Krzyz.ReferenceFiniteAngular
open Set
open scoped Real
def factor (t s : ℝ) : ℝ := if s = 1 then 1 else (1 - t) / (1 - s * t)
def angularWeight (t s : ℝ) : ℝ := (1 + t) * factor t s
theorem denominator_pos {t s : ℝ} (ht : t ≤ 1) (hs : 0 ≤ s) (hs₁ : s < 1) :
    0 < 1 - s * t :=
  sub_pos.mpr ((mul_le_mul_of_nonneg_left ht hs).trans_lt (by simpa using hs₁))
theorem factor_nonneg {t s : ℝ} (ht : t ≤ 1) (hs : s ∈ Icc 0 1) : 0 ≤ factor t s := by
  by_cases he : s = 1
  · simp [factor, he]
  · rw [factor, if_neg he]
    exact div_nonneg (sub_nonneg.mpr ht) (denominator_pos ht hs.1 (lt_of_le_of_ne hs.2 he)).le
theorem factor_eq_fraction {t s : ℝ} (h : 1 - s * t ≠ 0) :
    factor t s = (1 - t) / (1 - s * t) := by
  by_cases hs : s = 1
  · subst s
    simp only [one_mul] at h
    simp [factor, h]
  · simp [factor, hs]
@[simp] theorem angularWeight_fixed_one (t : ℝ) : angularWeight t 1 = 1 + t := by
  simp [angularWeight, factor]
theorem angularWeight_of_denominator_ne_zero {t s : ℝ} (h : 1 - s * t ≠ 0) :
    angularWeight t s = (1 - t ^ 2) / (1 - s * t) := by
  rw [angularWeight, factor_eq_fraction h, ← mul_div_assoc]
  congr 1
  ring
@[simp] theorem angularWeight_one_one : angularWeight 1 1 = 2 := by
  norm_num [angularWeight, factor]
end Krzyz.ReferenceFiniteAngular
end Replay_ReferenceFiniteAngular
noncomputable section Replay_RayTail
namespace Krzyz.RayTail
open Filter
open scoped Topology
def location (a h : ℝ) (j : ℕ) : ℝ := a + h * j
@[simp] theorem location_zero (a h : ℝ) : location a h 0 = a := by
  simp [location]
theorem location_succ (a h : ℝ) (j : ℕ) : location a h (j + 1) = location a h j + h := by
  simp only [location, Nat.cast_add, Nat.cast_one]
  ring
theorem location_pos {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (j : ℕ) : 0 < location a h j :=
  add_pos_of_pos_of_nonneg ha (mul_nonneg hh (Nat.cast_nonneg _))
theorem upper_cell {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    h * ((x + h / 2)⁻¹) ^ 2 ≤ x⁻¹ - (x + h)⁻¹ := by
  have hd : 0 < x * (x + h) := mul_pos hx (add_pos hx hh)
  have he : x⁻¹ - (x + h)⁻¹ = h / (x * (x + h)) := by
    field_simp [hx.ne', (add_pos hx hh).ne']
    ring
  rw [he, inv_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hh.le hd (by nlinarith only [sq_nonneg h])
theorem lower_cell {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    x⁻¹ - (x + h)⁻¹ ≤ (h / 2) * (x⁻¹ ^ 2 + (x + h)⁻¹ ^ 2) := by
  have he : x⁻¹ - (x + h)⁻¹ = h * (x⁻¹ * (x + h)⁻¹) := by
    field_simp [hx.ne', (add_pos hx hh).ne']
    ring
  rw [he]
  calc
    _ ≤ h * ((x⁻¹ ^ 2 + (x + h)⁻¹ ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (x⁻¹ - (x + h)⁻¹)]) hh.le
    _ = _ := by ring
theorem reciprocalSquare_bounds {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    Summable (fun j : ℕ => (location a h j)⁻¹ ^ 2) ∧
      (1 / (2 * a ^ 2) + 1 / (h * a) ≤ ∑' j : ℕ, (location a h j)⁻¹ ^ 2) ∧
      (∑' j : ℕ, (location a h j)⁻¹ ^ 2) ≤ 1 / a ^ 2 + 1 / (h * (a + h / 2)) := by
  let u (j : ℕ) := (location a h j)⁻¹
  let f (j : ℕ) := u j ^ 2
  let b := a + h / 2
  have hb : 0 < b := add_pos ha (div_pos hh (by norm_num))
  have hshift (j : ℕ) : location a h (j + 1) = location b h j + h / 2 := by
    rw [location_succ]
    unfold location b
    ring
  have hUpper (N : ℕ) : h * (∑ j ∈ Finset.range N, f (j + 1)) ≤ b⁻¹ := by
    calc
      _ = ∑ j ∈ Finset.range N, h * f (j + 1) := by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range N, ((location b h j)⁻¹ - (location b h (j + 1))⁻¹) := by
        apply Finset.sum_le_sum
        intro j _
        change h * (location a h (j + 1))⁻¹ ^ 2 ≤ _
        rw [hshift j, location_succ b h j]
        exact upper_cell (location_pos hb hh.le j) hh
      _ = b⁻¹ - (location b h N)⁻¹ := by rw [Finset.sum_range_sub', location_zero]
      _ ≤ _ := sub_le_self _ (inv_nonneg.mpr (location_pos hb hh.le N).le)
  have hSumUpper (N : ℕ) : (∑ j ∈ Finset.range N, f j) ≤ f 0 + b⁻¹ / h := by
    cases N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
    | succ N =>
      rw [Finset.sum_range_succ']
      have hBound := (le_div_iff₀ hh).mpr (by simpa only [mul_comm h] using hUpper N)
      linarith only [hBound]
  have hf : Summable f := summable_of_sum_range_le (fun j => sq_nonneg (u j)) hSumUpper
  have hTrapezoid (N : ℕ) : u 0 - u N ≤
      (h / 2) * ((∑ j ∈ Finset.range N, f j) + ∑ j ∈ Finset.range N, f (j + 1)) := by
    calc
      _ = ∑ j ∈ Finset.range N, (u j - u (j + 1)) := (Finset.sum_range_sub' u N).symm
      _ ≤ ∑ j ∈ Finset.range N, (h / 2) * (f j + f (j + 1)) := by
        apply Finset.sum_le_sum
        intro j _
        unfold f u
        rw [location_succ a h j]
        exact lower_cell (location_pos ha hh.le j) hh
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hShiftSum (N : ℕ) : (∑ j ∈ Finset.range N, f (j + 1)) =
      (∑ j ∈ Finset.range N, f j) + f N - f 0 := by
    linarith only [Finset.sum_range_succ f N, Finset.sum_range_succ' f N]
  have hLocLim : Tendsto (location a h) atTop atTop := by
    have hAff := tendsto_atTop_add_const_right _ a
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hh)
    apply hAff.congr
    intro j
    change h * (j : ℝ) + a = a + h * j
    exact add_comm _ _
  have hULim : Tendsto u atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hLocLim
  have hFLim : Tendsto f atTop (𝓝 0) := by simpa only [f, zero_pow (by decide : 2 ≠ 0)] using hULim.pow 2
  have hPLim := hf.hasSum.tendsto_sum_nat
  have hLeft : Tendsto (fun N => u 0 - u N) atTop (𝓝 (u 0)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := u 0)).sub hULim
  have hRight : Tendsto (fun N => (h / 2) *
      (2 * (∑ j ∈ Finset.range N, f j) + f N - f 0)) atTop
      (𝓝 ((h / 2) * (2 * (∑' j, f j) - f 0))) := by
    simpa only [add_zero] using (((hPLim.const_mul 2).add hFLim).sub_const (f 0)).const_mul (h / 2)
  have hLimit : u 0 ≤ (h / 2) * (2 * (∑' j, f j) - f 0) := by
    apply le_of_tendsto_of_tendsto hLeft hRight (Eventually.of_forall ?_)
    intro N
    have hN := hTrapezoid N
    rw [hShiftSum N] at hN
    nlinarith only [hN]
  refine ⟨hf, (mul_le_mul_iff_right₀ hh).mp ?_, ?_⟩
  · change h * (1 / (2 * a ^ 2) + 1 / (h * a)) ≤ h * ∑' j, f j
    have he : h * (1 / (2 * a ^ 2) + 1 / (h * a)) = u 0 + (h / 2) * f 0 := by
      simp only [f, u, location_zero]
      field_simp [ha.ne', hh.ne']
      ring
    rw [he]
    nlinarith only [hLimit]
  · have he : f 0 + b⁻¹ / h = 1 / a ^ 2 + 1 / (h * (a + h / 2)) := by
      have hb' : a + h / 2 ≠ 0 := hb.ne'
      simp only [f, u, location_zero, b]
      field_simp [ha.ne', hh.ne', hb']
    exact (hf.tsum_le_of_sum_range_le hSumUpper).trans_eq he
theorem rationalRay_lower {a h : ℝ} (ha : 0 < a) (hh : 0 < h) {v : ℝ → ℝ}
    (hv : Summable (fun j : ℕ => v (location a h j)))
    (hpoint : ∀ j : ℕ, 2 / ((location a h j) ^ 2 + 1) ≤ v (location a h j)) :
    (1 + 2 * a / h) / (a ^ 2 + 1) ≤ ∑' j : ℕ, v (location a h j) := by
  obtain ⟨hs, hl, _⟩ := reciprocalSquare_bounds ha hh
  let c := 2 * a ^ 2 / (a ^ 2 + 1)
  have hc : 0 ≤ c := by unfold c; positivity
  have hcmp (j : ℕ) : c * (location a h j)⁻¹ ^ 2 ≤ v (location a h j) := by
    let x := location a h j
    have hx : 0 < x := location_pos ha hh.le j
    have hax : a ≤ x := le_add_of_nonneg_right (mul_nonneg hh.le (Nat.cast_nonneg j))
    have hsquare : a ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ha.le hax 2
    apply le_trans _ (hpoint j)
    change (2 * a ^ 2 / (a ^ 2 + 1)) * x⁻¹ ^ 2 ≤ 2 / (x ^ 2 + 1)
    rw [inv_pow, ← div_eq_mul_inv, div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hsquare]
  have hmajorant := Summable.tsum_le_tsum hcmp (hs.mul_left c) hv
  rw [tsum_mul_left] at hmajorant
  calc
    _ = c * (1 / (2 * a ^ 2) + 1 / (h * a)) := by
      unfold c
      field_simp [ha.ne', hh.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_left hl hc).trans hmajorant
end Krzyz.RayTail
end Replay_RayTail
noncomputable section Replay_ReferenceProfile
namespace Krzyz.ReferenceProfile
open Set
open scoped Real Topology
def capRadius : ℝ := π / 2 + 1
def contactRadius : ℝ := π / 2 - 1
def exteriorDistance (p : ℝ) : ℝ := p⁻¹ + 2 * Real.arctan p
def contactDistance (p : ℝ) : ℝ := 2 * Real.arctan p - p
theorem capRadius_pos : 0 < capRadius := by unfold capRadius; positivity
theorem contactRadius_pos : 0 < contactRadius := by
  unfold contactRadius
  linarith only [Real.pi_gt_d2]
@[simp] theorem exteriorDistance_one : exteriorDistance 1 = capRadius := by
  rw [exteriorDistance, capRadius, inv_one, Real.arctan_one]
  ring
@[simp] theorem contactDistance_zero : contactDistance 0 = 0 := by simp [contactDistance]
@[simp] theorem contactDistance_one : contactDistance 1 = contactRadius := by
  rw [contactDistance, contactRadius, Real.arctan_one]
  ring
theorem hasDerivAt_exteriorDistance {p : ℝ} (hp : p ≠ 0) :
    HasDerivAt exteriorDistance ((p ^ 2 - 1) / (p ^ 2 * (1 + p ^ 2))) p := by
  have h := (hasDerivAt_inv hp).fun_add ((Real.hasDerivAt_arctan p).const_mul 2)
  apply h.congr_deriv
  have hsum : (1 + p ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hp, hsum]
  ring
theorem hasDerivAt_contactDistance (p : ℝ) :
    HasDerivAt contactDistance ((1 - p ^ 2) / (1 + p ^ 2)) p := by
  have h := ((Real.hasDerivAt_arctan p).const_mul 2).fun_sub (hasDerivAt_id' p)
  apply h.congr_deriv
  have hsum : (1 + p ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hsum]
  ring
theorem continuousOn_exteriorDistance : ContinuousOn exteriorDistance (Ioc 0 1) :=
  fun _ hp => (hasDerivAt_exteriorDistance hp.1.ne').continuousAt.continuousWithinAt
theorem continuous_contactDistance : Continuous contactDistance :=
  continuous_iff_continuousAt.mpr fun p => (hasDerivAt_contactDistance p).continuousAt
theorem strictAntiOn_exteriorDistance : StrictAntiOn exteriorDistance (Ioc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1) continuousOn_exteriorDistance
  intro p hp
  rw [interior_Ioc] at hp
  rw [(hasDerivAt_exteriorDistance hp.1.ne').deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (pow_lt_one₀ hp.1.le hp.2 (by decide : 2 ≠ 0)))
    (mul_pos (pow_pos hp.1 2) (by positivity))
theorem strictMonoOn_contactDistance : StrictMonoOn contactDistance (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_contactDistance.continuousOn
  intro p hp
  rw [interior_Icc] at hp
  rw [(hasDerivAt_contactDistance p).deriv]
  exact div_pos (sub_pos.mpr (pow_lt_one₀ hp.1.le hp.2 (by decide : 2 ≠ 0))) (by positivity)
theorem existsUnique_exteriorParameter {d : ℝ} (hd : capRadius ≤ d) :
    ∃! p : ℝ, p ∈ Ioc 0 1 ∧ exteriorDistance p = d := by
  have hd0 := capRadius_pos.trans_le hd
  let a := 1 / (d + 1)
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1 := (div_le_one₀ (by positivity : 0 < d + 1)).mpr (by linarith)
  have hda : d ≤ exteriorDistance a := by
    have hi : a⁻¹ = d + 1 := by simp [a, one_div]
    rw [exteriorDistance, hi]
    linarith only [Real.arctan_nonneg.mpr ha.le]
  have hOn : ContinuousOn exteriorDistance (Icc a 1) :=
    continuousOn_exteriorDistance.mono fun _ hx => ⟨ha.trans_le hx.1, hx.2⟩
  have hdmem : d ∈ Icc (exteriorDistance 1) (exteriorDistance a) := by
    rw [exteriorDistance_one]
    exact ⟨hd, hda⟩
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc' ha1 hOn hdmem
  have hm : p ∈ Ioc 0 1 := ⟨ha.trans_le hp.1, hp.2⟩
  exact ⟨p, ⟨hm, he⟩, fun q hq =>
    strictAntiOn_exteriorDistance.injOn hq.1 hm (hq.2.trans he.symm)⟩
theorem existsUnique_contactParameter {d : ℝ} (hd : d ∈ Icc 0 contactRadius) :
    ∃! p : ℝ, p ∈ Icc 0 1 ∧ contactDistance p = d := by
  have hdmem : d ∈ Icc (contactDistance 0) (contactDistance 1) := by simpa using hd
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    continuous_contactDistance.continuousOn hdmem
  exact ⟨p, ⟨hp, he⟩, fun q hq => strictMonoOn_contactDistance.injOn hq.1 hp (hq.2.trans he.symm)⟩
def exteriorParameter (d : ℝ) : ℝ :=
  if hd : capRadius ≤ d then Classical.choose (existsUnique_exteriorParameter hd).exists else 1
def contactParameter (d : ℝ) : ℝ :=
  if hd : d ∈ Icc 0 contactRadius then Classical.choose (existsUnique_contactParameter hd).exists
  else if d < 0 then 0 else 1
theorem exteriorParameter_eq_distance {d : ℝ} (hd : capRadius ≤ d) :
    exteriorDistance (exteriorParameter d) = d := by
  rw [exteriorParameter, dif_pos hd]
  exact (Classical.choose_spec (existsUnique_exteriorParameter hd).exists).2
theorem contactParameter_eq_distance {d : ℝ} (hd : d ∈ Icc 0 contactRadius) :
    contactDistance (contactParameter d) = d := by
  rw [contactParameter, dif_pos hd]
  exact (Classical.choose_spec (existsUnique_contactParameter hd).exists).2
theorem exteriorParameter_mem (d : ℝ) : exteriorParameter d ∈ Ioc 0 1 := by
  unfold exteriorParameter
  split_ifs with hd
  · exact (Classical.choose_spec (existsUnique_exteriorParameter hd).exists).1
  · exact ⟨zero_lt_one, le_rfl⟩
theorem contactParameter_mem (d : ℝ) : contactParameter d ∈ Icc 0 1 := by
  unfold contactParameter
  split_ifs with hd
  · exact (Classical.choose_spec (existsUnique_contactParameter hd).exists).1
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
def exterior (d : ℝ) : ℝ := 2 * (exteriorParameter d) ^ 2 / (1 + (exteriorParameter d) ^ 2)
def contact (d : ℝ) : ℝ := 2 / (1 + (contactParameter d) ^ 2)
theorem exterior_nonneg (d : ℝ) : 0 ≤ exterior d := by unfold exterior; positivity
theorem exterior_le_one (d : ℝ) : exterior d ≤ 1 := by
  unfold exterior
  apply (div_le_one₀ (by positivity)).mpr
  have hp := exteriorParameter_mem d
  nlinarith only [pow_le_one₀ hp.1.le hp.2 (n := 2)]
theorem one_le_contact (d : ℝ) : 1 ≤ contact d := by
  unfold contact
  apply (le_div_iff₀ (by positivity)).mpr
  have hp := contactParameter_mem d
  nlinarith only [pow_le_one₀ hp.1 hp.2 (n := 2)]
theorem exterior_rational_bounds {d : ℝ} (hd : capRadius ≤ d) :
    2 / (d ^ 2 + 1) ≤ exterior d ∧ exterior d ≤ 2 / (d - π / 2) ^ 2 := by
  let p := exteriorParameter d
  have hp : p ∈ Ioc 0 1 := exteriorParameter_mem d
  have he : p⁻¹ + 2 * Real.arctan p = d := exteriorParameter_eq_distance hd
  have hdp : 0 < d - π / 2 := by
    unfold capRadius at hd
    linarith only [hd]
  have hlo : 1 ≤ d * p := by
    apply (div_le_iff₀ hp.1).mp
    rw [one_div, ← he]
    linarith only [Real.arctan_nonneg.mpr hp.1.le]
  have har : Real.arctan p ≤ π / 4 := by rw [← Real.arctan_one]; exact Real.arctan_mono hp.2
  have phi : p ≤ 1 / (d - π / 2) := by
    have ha : d - π / 2 ≤ 1 / p := by
      rw [one_div, ← he]
      linarith only [har]
    apply (le_div_iff₀ hdp).mpr
    have hb := (le_div_iff₀ hp.1).mp ha
    simpa only [mul_comm p] using hb
  constructor
  · change 2 / (d ^ 2 + 1) ≤ 2 * p ^ 2 / (1 + p ^ 2)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hsq := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hlo 2
    rw [one_pow, mul_pow] at hsq
    nlinarith only [hsq]
  · change 2 * p ^ 2 / (1 + p ^ 2) ≤ _
    calc
      _ ≤ 2 * p ^ 2 := div_le_self (by positivity) (by linarith only [sq_nonneg p])
      _ ≤ 2 * (1 / (d - π / 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.1.le phi 2) (by norm_num)
      _ = _ := by rw [div_pow, one_pow, mul_one_div]
end Krzyz.ReferenceProfile
end Replay_ReferenceProfile
noncomputable section Replay_ReferenceTail
namespace Krzyz.ReferenceTail
open ReferenceProfile RayTail
open scoped Real
def missingRay (z : ℝ) : ℝ := ∑' j : ℕ, exterior (location (z + π) (2 * π) j)
theorem exteriorRay_summable_and_upper {a : ℝ} (ha : capRadius ≤ a) :
    Summable (fun j : ℕ => exterior (location a (2 * π) j)) ∧
      (∑' j : ℕ, exterior (location a (2 * π) j)) ≤
        2 * (1 / (a - π / 2) ^ 2 + 1 / (2 * π * (a + π / 2))) := by
  let b := a - π / 2
  have hb : 0 < b := by
    unfold capRadius at ha
    dsimp [b]
    linarith only [ha]
  obtain ⟨hs, _, hu⟩ := reciprocalSquare_bounds hb Real.two_pi_pos
  have hmajor (j : ℕ) : exterior (location a (2 * π) j) ≤ 2 * (location b (2 * π) j)⁻¹ ^ 2 := by
    have hl : capRadius ≤ location a (2 * π) j :=
      ha.trans (le_add_of_nonneg_right (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg _)))
    have he : location a (2 * π) j - π / 2 = location b (2 * π) j := by
      unfold location b
      ring
    have huj := (exterior_rational_bounds hl).2
    rw [he, div_eq_mul_inv, ← inv_pow] at huj
    exact huj
  have hs' := hs.mul_left 2
  have he : Summable (fun j : ℕ => exterior (location a (2 * π) j)) :=
    Summable.of_nonneg_of_le (fun _ => exterior_nonneg _) hmajor hs'
  refine ⟨he, ?_⟩
  have hsum := Summable.tsum_le_tsum hmajor he hs'
  rw [tsum_mul_left] at hsum
  have hbshift : b + (2 * π) / 2 = a + π / 2 := by unfold b; ring
  rw [hbshift] at hu
  exact hsum.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
theorem missingRay_summable {z : ℝ} (hz : -contactRadius ≤ z) :
    Summable (fun j : ℕ => exterior (location (z + π) (2 * π) j)) := by
  have ha : capRadius ≤ z + π := by
    unfold capRadius contactRadius at *
    linarith only [hz]
  exact (exteriorRay_summable_and_upper ha).1
theorem missingRay_lower {z : ℝ} (hz : -contactRadius ≤ z) :
    (z + 2 * π) / (π * ((z + π) ^ 2 + 1)) ≤ missingRay z := by
  have ha : capRadius ≤ z + π := by
    unfold capRadius contactRadius at *
    linarith only [hz]
  have hpoint (j : ℕ) : 2 / (location (z + π) (2 * π) j ^ 2 + 1) ≤
      exterior (location (z + π) (2 * π) j) := by
    apply (exterior_rational_bounds ?_).1
    exact ha.trans (le_add_of_nonneg_right (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg _)))
  have h := rationalRay_lower (capRadius_pos.trans_le ha) Real.two_pi_pos (missingRay_summable hz) hpoint
  have he : (1 + 2 * (z + π) / (2 * π)) / ((z + π) ^ 2 + 1) =
      (z + 2 * π) / (π * ((z + π) ^ 2 + 1)) := by
    have hnonzero : ((z + π) ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hnonzero]
    ring
  rw [he] at h
  exact h
theorem missingRay_reciprocal_lower {z : ℝ} (hz : -contactRadius ≤ z) :
    1 / (π * (z + (π ^ 2 + 1) / (z + 2 * π))) ≤ missingRay z := by
  have hden : 0 < z + 2 * π := by
    unfold contactRadius at hz
    linarith only [hz, Real.pi_pos]
  have he : z + (π ^ 2 + 1) / (z + 2 * π) = ((z + π) ^ 2 + 1) / (z + 2 * π) := by
    apply (eq_div_iff hden.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hden.ne']
    ring
  rw [he, ← mul_div_assoc, one_div_div]
  exact missingRay_lower hz
theorem middle_tail {z α : ℝ} (hz : 4 * π ≤ z) (hα : α ≤ 881 / 1000) :
    (7 / 25) / (z - α) < missingRay z := by
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity : 0 < 4 * π) hz
  have hzdom : -contactRadius ≤ z := (neg_nonpos.mpr contactRadius_pos.le).trans hz0.le
  let D := z - α
  let R := (π ^ 2 + 1) / (z + 2 * π)
  have hD : (11679 / 1000 : ℝ) ≤ D := by
    unfold D
    linarith only [hz, hα, Real.pi_gt_d2]
  have hD0 : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have hR0 : 0 ≤ R := by unfold R; positivity
  have hR : R ≤ 3 / 5 := by
    unfold R
    apply (div_le_iff₀ (by positivity : 0 < z + 2 * π)).mpr
    have hsq : π ^ 2 ≤ (315 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ Real.pi_pos.le (by linarith only [Real.pi_lt_d2]) 2
    linarith only [hsq, hz, Real.pi_gt_d2]
  have hPos : 0 < π * (z + R) := mul_pos Real.pi_pos (add_pos_of_pos_of_nonneg hz0 hR0)
  have hcompare : (7 / 25) * (π * (z + R)) < D := calc
    _ = ((7 / 25) * π) * (D + α + R) := by unfold D; ring
    _ ≤ (441 / 500 : ℝ) * (D + 1481 / 1000) := by
      apply mul_le_mul <;> linarith only [Real.pi_lt_d2, hα, hR, hR0, hz0, show D = z - α from rfl]
    _ < D := by linarith only [hD]
  have hfrac : (7 / 25) / D < 1 / (π * (z + R)) :=
    (div_lt_div_iff₀ hD0 hPos).mpr (by rwa [one_mul])
  exact hfrac.trans_le (missingRay_reciprocal_lower hzdom)
end Krzyz.ReferenceTail
end Replay_ReferenceTail
noncomputable section Replay_ReferenceResidual
namespace Krzyz.ReferenceResidual
open ReferenceProfile ReferenceTail RayTail
open scoped Real
def latticeDistance (z : ℝ) : ℝ := ⨅ j : ℤ, |z - 2 * π * (j : ℝ)|
def rayDistance (z : ℝ) (j : ℤ) : ℝ := |z - (2 * (j : ℝ) + 1) * π|
def opposite (m : ℕ) (z : ℝ) : ℝ := 2 * (m : ℝ) * π - z
def periodicLoad (z : ℝ) : ℝ :=
  (∑' j : ℤ, exterior (rayDistance z j)) - contact (latticeDistance z)
def spanLoad (m : ℕ) (z : ℝ) : ℝ :=
  if -contactRadius ≤ z ∧ -contactRadius ≤ opposite m z then
    (∑ j ∈ Finset.range m, exterior (rayDistance z j)) - contact (latticeDistance z)
  else 0
theorem rayDistance_neg {z : ℝ} (hz : -contactRadius ≤ z) (j : ℕ) :
    rayDistance z (-((j : ℤ) + 1)) = location (z + π) (2 * π) j := by
  have hz₀ : 0 < z + π := by
    unfold contactRadius at hz
    linarith only [hz, Real.pi_pos]
  unfold rayDistance
  have he : z - (2 * ((-((j : ℤ) + 1) : ℤ) : ℝ) + 1) * π = location (z + π) (2 * π) j := by
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, location]
    ring
  rw [he, abs_of_pos (location_pos hz₀ Real.two_pi_pos.le j)]
theorem rayDistance_right {z : ℝ} {m : ℕ} (hz : -contactRadius ≤ opposite m z) (j : ℕ) :
    rayDistance z ((j + m : ℕ) : ℤ) = location (opposite m z + π) (2 * π) j := by
  have hz₀ : 0 < opposite m z + π := by
    unfold contactRadius at hz
    linarith only [hz, Real.pi_pos]
  unfold rayDistance
  rw [abs_sub_comm]
  have he : (2 * (((j + m : ℕ) : ℤ) : ℝ) + 1) * π - z =
      location (opposite m z + π) (2 * π) j := by
    unfold location opposite
    push_cast
    ring
  rw [he, abs_of_pos (location_pos hz₀ Real.two_pi_pos.le j)]
theorem spanLoad_eq_periodic_sub_tails {m : ℕ} {z : ℝ}
    (hz : -contactRadius ≤ z) (hopp : -contactRadius ≤ opposite m z) :
    spanLoad m z = periodicLoad z - missingRay z - missingRay (opposite m z) := by
  have hNeg : Summable (fun j : ℕ => exterior (rayDistance z (-((j : ℤ) + 1)))) := by
    simpa only [rayDistance_neg hz] using missingRay_summable hz
  have hRight : Summable (fun j : ℕ => exterior (rayDistance z ((j + m : ℕ) : ℤ))) := by
    simpa only [rayDistance_right hopp] using missingRay_summable hopp
  have hPos : Summable (fun j : ℕ => exterior (rayDistance z (j : ℤ))) :=
    (summable_nat_add_iff (f := fun j : ℕ => exterior (rayDistance z (j : ℤ))) m).mp hRight
  have hSumPos : (∑ j ∈ Finset.range m, exterior (rayDistance z j)) + missingRay (opposite m z) =
      ∑' j : ℕ, exterior (rayDistance z j) := by
    simpa only [rayDistance_right hopp, missingRay] using hPos.sum_add_tsum_nat_add m
  have hSumNeg : (∑' j : ℕ, exterior (rayDistance z (-((j : ℤ) + 1)))) = missingRay z := by
    simp only [rayDistance_neg hz, missingRay]
  have hFull : (∑' j : ℤ, exterior (rayDistance z j)) =
      (∑ j ∈ Finset.range m, exterior (rayDistance z j)) + missingRay (opposite m z) + missingRay z := by
    calc
      _ = (∑' j : ℕ, exterior (rayDistance z (j : ℤ))) +
          (∑' j : ℕ, exterior (rayDistance z (-((j : ℤ) + 1)))) :=
        tsum_of_nat_of_neg_add_one (f := fun j : ℤ => exterior (rayDistance z j)) hPos hNeg
      _ = _ := congrArg₂ (· + ·) hSumPos.symm hSumNeg
  rw [spanLoad, if_pos ⟨hz, hopp⟩, periodicLoad, hFull]
  ring
theorem middle_pointwise_control {m : ℕ} {z α β : ℝ}
    (hz : 4 * π ≤ z) (hopp : 4 * π ≤ opposite m z) (hα : α ≤ 881 / 1000)
    (hβ : β ≤ 881 / 1000) :
    spanLoad m z ≤ periodicLoad z - (7 / 25) *
      (1 / (z - α) + 1 / (opposite m z - β)) := by
  have hdom : -contactRadius ≤ 4 * π :=
    (neg_nonpos.mpr contactRadius_pos.le).trans (by positivity)
  rw [spanLoad_eq_periodic_sub_tails (hdom.trans hz) (hdom.trans hopp)]
  have h₁ := middle_tail hz hα
  have h₂ := middle_tail hopp hβ
  rw [mul_add, mul_one_div, mul_one_div]
  linarith only [h₁, h₂]
theorem span_one_nonpos (z : ℝ) : spanLoad 1 z ≤ 0 := by
  unfold spanLoad
  split_ifs
  · simp only [Finset.sum_range_one]
    exact sub_nonpos.mpr ((exterior_le_one _).trans (one_le_contact _))
  · exact le_rfl
end Krzyz.ReferenceResidual
end Replay_ReferenceResidual
noncomputable section Replay_ReferencePrimitives
namespace Krzyz.ReferencePrimitives
open MeasureTheory Set ReferenceProfile
def primitiveParameter (p : ℝ) : ℝ := 2 * p / (1 + p ^ 2)
def slope (p : ℝ) : ℝ := 2 * (1 - p ^ 2) / (1 + p ^ 2) ^ 2
theorem hasDerivAt_primitiveParameter (p : ℝ) : HasDerivAt primitiveParameter (slope p) p := by
  have htop : HasDerivAt (fun x : ℝ => 2 * x) 2 p := by
    simpa using (hasDerivAt_id' p).const_mul (2 : ℝ)
  have hbottom : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * p) p := by
    simpa using ((hasDerivAt_id' p).fun_pow 2).const_add (1 : ℝ)
  have hne : 1 + p ^ 2 ≠ 0 := by positivity
  apply (htop.fun_div hbottom hne).congr_deriv
  unfold slope
  field_simp [hne]
  ring
theorem continuous_slope : Continuous slope := by
  unfold slope
  exact ((continuous_const.sub (continuous_id.pow 2)).const_mul _).div
    ((continuous_const.add (continuous_id.pow 2)).pow 2) (fun _ => by positivity)
theorem exteriorParameter_leftInverse {p : ℝ} (hp : p ∈ Ioc 0 1) :
    exteriorParameter (exteriorDistance p) = p := by
  have hdom : capRadius ≤ exteriorDistance p := by
    rw [← exteriorDistance_one]
    exact strictAntiOn_exteriorDistance.antitoneOn hp ⟨zero_lt_one, le_rfl⟩ hp.2
  exact strictAntiOn_exteriorDistance.injOn (exteriorParameter_mem _) hp
    (exteriorParameter_eq_distance hdom)
theorem contactParameter_leftInverse {p : ℝ} (hp : p ∈ Icc 0 1) :
    contactParameter (contactDistance p) = p := by
  have hdom : contactDistance p ∈ Icc 0 contactRadius := by
    rw [← contactDistance_zero, ← contactDistance_one]
    exact ⟨strictMonoOn_contactDistance.monotoneOn ⟨le_rfl, zero_le_one⟩ hp hp.1,
      strictMonoOn_contactDistance.monotoneOn hp ⟨zero_le_one, le_rfl⟩ hp.2⟩
  exact strictMonoOn_contactDistance.injOn (contactParameter_mem _) hp (contactParameter_eq_distance hdom)
theorem integral_exterior {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (∫ d in exteriorDistance q..exteriorDistance p, exterior d) =
      primitiveParameter q - primitiveParameter p := by
  let A (u : ℝ) := (u ^ 2 - 1) / (u ^ 2 * (1 + u ^ 2))
  have hmem (u : ℝ) (hu : u ∈ uIcc p q) : u ∈ Ioc 0 1 := by
    rw [uIcc_of_le hpq] at hu
    exact ⟨hp.trans_le hu.1, hu.2.trans hq⟩
  have hDerivative (u : ℝ) (hu : u ∈ Ioo (min p q) (max p q)) :
      HasDerivAt exteriorDistance (A u) u := by
    rw [min_eq_left hpq, max_eq_right hpq] at hu
    exact hasDerivAt_exteriorDistance (hp.trans hu.1).ne'
  have hSign (u : ℝ) (hu : u ∈ Ioo (min p q) (max p q)) : A u ≤ 0 := by
    rw [min_eq_left hpq, max_eq_right hpq] at hu
    have hu₀ := hp.trans hu.1
    have hu₁ := hu.2.le.trans hq
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_one₀ hu₀.le hu₁ (n := 2)))
      (by positivity)
  have hSub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := exterior)
    (continuousOn_exteriorDistance.mono hmem) hDerivative hSign
  have hPoint (u : ℝ) (hu : u ∈ uIcc p q) : exterior (exteriorDistance u) * A u = -slope u := by
    have hu' := hmem u hu
    rw [exterior, exteriorParameter_leftInverse hu']
    unfold A slope
    have hsum : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp [hu'.1.ne', hsum]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u (_ : u ∈ uIcc p q) => hasDerivAt_primitiveParameter u)
    (continuous_slope.continuousOn.intervalIntegrable (μ := volume))
  calc
    _ = -(∫ d in exteriorDistance p..exteriorDistance q, exterior d) :=
      intervalIntegral.integral_symm _ _
    _ = -(∫ u in p..q, (exterior ∘ exteriorDistance) u * A u) := by rw [hSub]
    _ = -(∫ u in p..q, -slope u) := by
      congr 1
      exact intervalIntegral.integral_congr hPoint
    _ = _ := by rw [intervalIntegral.integral_neg, hFTC, neg_neg]
theorem integral_contact {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (∫ d in contactDistance p..contactDistance q, contact d) =
      primitiveParameter q - primitiveParameter p := by
  let A (u : ℝ) := (1 - u ^ 2) / (1 + u ^ 2)
  have hmem (u : ℝ) (hu : u ∈ uIcc p q) : u ∈ Icc 0 1 := by
    rw [uIcc_of_le hpq] at hu
    exact ⟨hp.trans hu.1, hu.2.trans hq⟩
  have hDerivative (u : ℝ) (_ : u ∈ Ioo (min p q) (max p q)) : HasDerivAt contactDistance (A u) u :=
    hasDerivAt_contactDistance u
  have hSign (u : ℝ) (hu : u ∈ Ioo (min p q) (max p q)) : 0 ≤ A u := by
    rw [min_eq_left hpq, max_eq_right hpq] at hu
    have hu' : u ∈ Icc 0 1 := ⟨hp.trans hu.1.le, hu.2.le.trans hq⟩
    exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ hu'.1 hu'.2 (n := 2))) (by positivity)
  have hSub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := contact)
    continuous_contactDistance.continuousOn hDerivative hSign
  have hPoint (u : ℝ) (hu : u ∈ uIcc p q) : contact (contactDistance u) * A u = slope u := by
    rw [contact, contactParameter_leftInverse (hmem u hu)]
    unfold A slope
    rw [div_mul_div_comm, ← pow_two]
  calc
    _ = ∫ u in p..q, (contact ∘ contactDistance) u * A u := hSub.symm
    _ = ∫ u in p..q, slope u := intervalIntegral.integral_congr hPoint
    _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u (_ : u ∈ uIcc p q) => hasDerivAt_primitiveParameter u)
      (continuous_slope.continuousOn.intervalIntegrable (μ := volume))
end Krzyz.ReferencePrimitives
end Replay_ReferencePrimitives
noncomputable section Replay_ReferenceProfileContinuity
namespace Krzyz.ReferenceProfile
open Set ReferencePrimitives
open scoped Real Topology
theorem continuousOn_leftInverse_image {K : Set ℝ} {f g : ℝ → ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hg : LeftInvOn g f K) :
    ContinuousOn g (f '' K) := by
  let T := f '' K
  have hb : BijOn f K T := ⟨fun x hx => ⟨x, hx, rfl⟩, hg.injOn, fun _ hy => hy⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e := Set.BijOn.equiv f hb
  have he : Continuous e := hf.mapsToRestrict hb.mapsTo
  let iso := he.homeoOfEquivCompactToT2
  rw [continuousOn_iff_continuous_restrict]
  have hi : Continuous (fun y : T => ((iso.symm y : K) : ℝ)) :=
    continuous_subtype_val.comp iso.symm.continuous
  refine hi.congr fun y => ?_
  have hy : f ((iso.symm y : K) : ℝ) = (y : ℝ) :=
    congrArg Subtype.val (iso.apply_symm_apply y)
  change ((iso.symm y : K) : ℝ) = g (y : ℝ)
  exact (hg (iso.symm y).property).symm.trans (congrArg g hy)
theorem continuousOn_exteriorParameter : ContinuousOn exteriorParameter (Ici capRadius) := by
  intro d hd
  let D := d + 1
  have hdD : d < D := lt_add_one d
  have hd₀ : capRadius ≤ d := hd
  have hD : capRadius ≤ D := hd₀.trans hdD.le
  let p := exteriorParameter D
  have hp : p ∈ Ioc 0 1 := exteriorParameter_mem D
  have hK : Icc p 1 ⊆ Ioc (0 : ℝ) 1 := fun _ hx => ⟨hp.1.trans_le hx.1, hx.2⟩
  have hInv : LeftInvOn exteriorParameter exteriorDistance (Icc p 1) :=
    fun _ hx => exteriorParameter_leftInverse (hK hx)
  have hOn := continuousOn_leftInverse_image isCompact_Icc
    (continuousOn_exteriorDistance.mono hK) hInv
  have hImage : Icc capRadius D ⊆ exteriorDistance '' Icc p 1 := by
    intro y hy
    have hp_y : p ≤ exteriorParameter y := by
      by_contra! hlt
      have he := strictAntiOn_exteriorDistance (exteriorParameter_mem y) hp hlt
      change exteriorDistance (exteriorParameter D) < exteriorDistance (exteriorParameter y) at he
      rw [exteriorParameter_eq_distance hD, exteriorParameter_eq_distance hy.1] at he
      exact (not_lt_of_ge hy.2) he
    exact ⟨exteriorParameter y, ⟨hp_y, (exteriorParameter_mem y).2⟩,
      exteriorParameter_eq_distance hy.1⟩
  have hAround : Icc capRadius D ∈ 𝓝[Ici capRadius] d :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hdD))
  exact ((hOn.mono hImage) d ⟨hd, hdD.le⟩).mono_of_mem_nhdsWithin hAround
theorem continuous_exteriorParameter : Continuous exteriorParameter := by
  let clamp (d : ℝ) := max d capRadius
  have hc : Continuous clamp := continuous_id.max continuous_const
  have hmap : MapsTo clamp univ (Ici capRadius) := fun d _ => le_max_right d capRadius
  have hcomp := continuousOn_univ.mp (continuousOn_exteriorParameter.comp hc.continuousOn hmap)
  have hjoin : exteriorParameter capRadius = 1 := by
    simpa only [exteriorDistance_one] using
      (exteriorParameter_leftInverse (p := 1) ⟨zero_lt_one, le_rfl⟩)
  refine hcomp.congr fun d => ?_
  change exteriorParameter (max d capRadius) = exteriorParameter d
  by_cases hd : capRadius ≤ d
  · rw [max_eq_left hd]
  · rw [max_eq_right (le_of_not_ge hd), hjoin, exteriorParameter, dif_neg hd]
theorem continuousOn_contactParameter : ContinuousOn contactParameter (Icc 0 contactRadius) := by
  have hInv : LeftInvOn contactParameter contactDistance (Icc 0 1) :=
    fun _ hx => contactParameter_leftInverse hx
  apply (continuousOn_leftInverse_image isCompact_Icc continuous_contactDistance.continuousOn hInv).mono
  intro d hd
  exact ⟨contactParameter d, contactParameter_mem d, contactParameter_eq_distance hd⟩
theorem continuous_contactParameter : Continuous contactParameter := by
  let clamp (d : ℝ) := min (max d 0) contactRadius
  have hc : Continuous clamp := (continuous_id.max continuous_const).min continuous_const
  have hmap : MapsTo clamp univ (Icc 0 contactRadius) := fun d _ =>
    ⟨le_min (le_max_right d 0) contactRadius_pos.le, min_le_right _ _⟩
  have hcomp := continuousOn_univ.mp (continuousOn_contactParameter.comp hc.continuousOn hmap)
  have hzero : contactParameter 0 = 0 := by
    simpa only [contactDistance_zero] using (contactParameter_leftInverse (p := 0) ⟨le_rfl, zero_le_one⟩)
  have hjoin : contactParameter contactRadius = 1 := by
    simpa only [contactDistance_one] using (contactParameter_leftInverse (p := 1) ⟨zero_le_one, le_rfl⟩)
  refine hcomp.congr fun d => ?_
  change contactParameter (min (max d 0) contactRadius) = contactParameter d
  rcases le_or_gt 0 d with hnonneg | hneg
  · rw [max_eq_left hnonneg]
    rcases le_or_gt d contactRadius with hwithin | hover
    · rw [min_eq_left hwithin]
    · have hnot : d ∉ Icc 0 contactRadius := fun hd => (not_le_of_gt hover) hd.2
      rw [min_eq_right hover.le, hjoin, contactParameter, dif_neg hnot, if_neg (not_lt_of_ge hnonneg)]
  · have hnot : d ∉ Icc 0 contactRadius := fun hd => (not_le_of_gt hneg) hd.1
    rw [max_eq_right hneg.le, min_eq_left contactRadius_pos.le, hzero, contactParameter, dif_neg hnot, if_pos hneg]
theorem continuous_exterior : Continuous exterior := by
  unfold exterior
  exact ((continuous_exteriorParameter.pow 2).const_mul _).div
    (continuous_const.add (continuous_exteriorParameter.pow 2)) (fun _ => by positivity)
theorem continuous_contact : Continuous contact := by
  unfold contact
  exact continuous_const.div (continuous_const.add (continuous_contactParameter.pow 2))
    (fun _ => by positivity)
theorem exteriorParameter_antitone : Antitone exteriorParameter := by
  intro x y hxy
  by_cases hx : capRadius ≤ x
  · have hy := hx.trans hxy
    by_contra! hbad
    have hlt := strictAntiOn_exteriorDistance (exteriorParameter_mem x) (exteriorParameter_mem y) hbad
    rw [exteriorParameter_eq_distance hx, exteriorParameter_eq_distance hy] at hlt
    exact (not_lt_of_ge hxy) hlt
  · have he : exteriorParameter x = 1 := by rw [exteriorParameter, dif_neg hx]
    rw [he]
    exact (exteriorParameter_mem y).2
theorem contactParameter_monotone : Monotone contactParameter := by
  intro x y hxy
  rcases lt_or_ge x 0 with hx | hx
  · have hd : x ∉ Icc 0 contactRadius := fun h => (not_le_of_gt hx) h.1
    have he : contactParameter x = 0 := by rw [contactParameter, dif_neg hd, if_pos hx]
    rw [he]
    exact (contactParameter_mem y).1
  · have hy₀ := hx.trans hxy
    rcases le_or_gt y contactRadius with hy | hy
    · have hxd : x ∈ Icc 0 contactRadius := ⟨hx, hxy.trans hy⟩
      have hyd : y ∈ Icc 0 contactRadius := ⟨hy₀, hy⟩
      by_contra! hbad
      have hlt := strictMonoOn_contactDistance (contactParameter_mem y) (contactParameter_mem x) hbad
      rw [contactParameter_eq_distance hyd, contactParameter_eq_distance hxd] at hlt
      exact (not_lt_of_ge hxy) hlt
    · have hd : y ∉ Icc 0 contactRadius := fun h => (not_le_of_gt hy) h.2
      have he : contactParameter y = 1 := by
        rw [contactParameter, dif_neg hd, if_neg (not_lt_of_ge hy₀)]
      rw [he]
      exact (contactParameter_mem x).2
theorem exterior_antitone : Antitone exterior := by
  intro x y hxy
  unfold exterior
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := pow_le_pow_left₀ (exteriorParameter_mem y).1.le (exteriorParameter_antitone hxy) 2
  nlinarith only [h]
theorem contact_antitone : Antitone contact := by
  intro x y hxy
  unfold contact
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := pow_le_pow_left₀ (contactParameter_mem x).1 (contactParameter_monotone hxy) 2
  nlinarith only [h]
end Krzyz.ReferenceProfile
end Replay_ReferenceProfileContinuity
noncomputable section Replay_ReferencePeriod
namespace Krzyz.ReferenceResidual
open Set ReferenceProfile ReferenceTail RayTail
open scoped Real Topology
theorem latticeDistance_eq_infDist (x : ℝ) :
    latticeDistance x = Metric.infDist x (range fun j : ℤ => 2 * π * (j : ℝ)) := by
  rw [Metric.infDist_eq_iInf]
  change sInf (range fun j : ℤ => |x - 2 * π * (j : ℝ)|) =
    sInf (range fun y : (range fun j : ℤ => 2 * π * (j : ℝ)) => dist x (y : ℝ))
  apply congrArg sInf
  ext d
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨⟨2 * π * (j : ℝ), mem_range_self j⟩, Real.dist_eq _ _⟩
  · rintro ⟨⟨y, ⟨j, rfl⟩⟩, rfl⟩
    exact ⟨j, (Real.dist_eq _ _).symm⟩
theorem continuous_latticeDistance : Continuous latticeDistance :=
  (Metric.continuous_infDist_pt _).congr fun x => (latticeDistance_eq_infDist x).symm
theorem latticeDistance_periodic : Function.Periodic latticeDistance (2 * π) := by
  intro x
  let e := Equiv.addRight (-1 : ℤ)
  have he : (fun j : ℤ => |x + 2 * π - 2 * π * (j : ℝ)|) =
      (fun j : ℤ => |x - 2 * π * (j : ℝ)|) ∘ e := by
    funext j
    change |x + 2 * π - 2 * π * (j : ℝ)| = |x - 2 * π * ((j + (-1 : ℤ) : ℤ) : ℝ)|
    congr 1
    push_cast
    ring
  change sInf (range fun j : ℤ => |x + 2 * π - 2 * π * (j : ℝ)|) =
    sInf (range fun j : ℤ => |x - 2 * π * (j : ℝ)|)
  rw [he, EquivLike.range_comp]
theorem latticeDistance_even : Function.Even latticeDistance := by
  intro x
  have he : (fun j : ℤ => |-x - 2 * π * (j : ℝ)|) =
      (fun j : ℤ => |x - 2 * π * (j : ℝ)|) ∘ Equiv.neg ℤ := by
    funext j
    change |-x - 2 * π * (j : ℝ)| = |x - 2 * π * ((-j : ℤ) : ℝ)|
    have h : -x - 2 * π * (j : ℝ) = -(x - 2 * π * ((-j : ℤ) : ℝ)) := by
      push_cast
      ring
    rw [h, abs_neg]
  change sInf (range fun j : ℤ => |-x - 2 * π * (j : ℝ)|) =
    sInf (range fun j : ℤ => |x - 2 * π * (j : ℝ)|)
  rw [he, EquivLike.range_comp]
theorem periodicLoad_periodic : Function.Periodic periodicLoad (2 * π) := by
  intro x
  unfold periodicLoad
  rw [latticeDistance_periodic x]
  congr 1
  let e := Equiv.addRight (-1 : ℤ)
  calc
    _ = ∑' j : ℤ, exterior (rayDistance x (e j)) := by
      apply tsum_congr
      intro j
      have he : x + 2 * π - (2 * (j : ℝ) + 1) * π = x - (2 * (e j : ℝ) + 1) * π := by
        change x + 2 * π - (2 * (j : ℝ) + 1) * π =
          x - (2 * ((j + (-1 : ℤ) : ℤ) : ℝ) + 1) * π
        push_cast
        ring
      simp only [rayDistance, he]
    _ = _ := e.tsum_eq (fun j : ℤ => exterior (rayDistance x j))
theorem periodicLoad_even : Function.Even periodicLoad := by
  intro x
  unfold periodicLoad
  rw [latticeDistance_even x]
  congr 1
  let e := (Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))
  calc
    _ = ∑' j : ℤ, exterior (rayDistance x (e j)) := by
      apply tsum_congr
      intro j
      have he : -x - (2 * (j : ℝ) + 1) * π = - (x - (2 * (e j : ℝ) + 1) * π) := by
        change -x - (2 * (j : ℝ) + 1) * π =
          - (x - (2 * ((-j + (-1 : ℤ) : ℤ) : ℝ) + 1) * π)
        push_cast
        ring
      rw [rayDistance, he, abs_neg, rayDistance]
    _ = _ := e.tsum_eq (fun j : ℤ => exterior (rayDistance x j))
def rayMajorant (R : ℝ) (j : ℤ) : ℝ := exterior (max (|(2 * (j : ℝ) + 1) * π| - R) 0)
theorem summable_rayMajorant {R : ℝ} (hR : 0 ≤ R) : Summable (rayMajorant R) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((R + capRadius) / (2 * π))
  let a := (2 * (N : ℝ) + 1) * π - R
  have ha : capRadius ≤ a := by
    have h := (div_le_iff₀ Real.two_pi_pos).mp hN
    unfold a
    nlinarith only [h, Real.pi_pos]
  have hshift (j : ℕ) : rayMajorant R ((j + N : ℕ) : ℤ) = exterior (location a (2 * π) j) := by
    have he : (2 * (((j + N : ℕ) : ℤ) : ℝ) + 1) * π = location a (2 * π) j + R := by
      unfold a location
      push_cast
      ring
    have hpos := location_pos (capRadius_pos.trans_le ha) Real.two_pi_pos.le j
    rw [rayMajorant, he, abs_of_pos (add_pos_of_pos_of_nonneg hpos hR), add_sub_cancel_right,
      max_eq_left hpos.le]
  have hpos : Summable (fun j : ℕ => rayMajorant R (j : ℤ)) := by
    apply (summable_nat_add_iff (f := fun j : ℕ => rayMajorant R (j : ℤ)) N).mp
    simpa only [hshift] using (exteriorRay_summable_and_upper ha).1
  have hneg (j : ℕ) : rayMajorant R (-((j : ℤ) + 1)) = rayMajorant R (j : ℤ) := by
    have he : (2 * ((-((j : ℤ) + 1) : ℤ) : ℝ) + 1) * π = - ((2 * (j : ℝ) + 1) * π) := by
      push_cast
      ring
    simp only [rayMajorant, he, abs_neg, Int.cast_natCast]
  apply Summable.of_nat_of_neg_add_one hpos
  simpa only [hneg] using hpos
theorem norm_ray_le_rayMajorant {R x : ℝ} (hx : |x| ≤ R) (j : ℤ) :
    ‖exterior (rayDistance x j)‖ ≤ rayMajorant R j := by
  let c := (2 * (j : ℝ) + 1) * π
  have htriangle : |c| ≤ |x - c| + |x| := calc
    _ = |x - (x - c)| := by rw [sub_sub_cancel]
    _ ≤ _ := (abs_sub _ _).trans_eq (add_comm _ _)
  rw [Real.norm_of_nonneg (exterior_nonneg _)]
  unfold rayMajorant
  apply exterior_antitone
  change max (|c| - R) 0 ≤ |x - c|
  exact max_le (by linarith only [htriangle, hx]) (abs_nonneg _)
theorem summable_periodic_exterior (x : ℝ) : Summable (fun j : ℤ => exterior (rayDistance x j)) := by
  refine Summable.of_nonneg_of_le (f := rayMajorant |x|) (fun _ => exterior_nonneg _) ?_
    (summable_rayMajorant (abs_nonneg x))
  intro j
  simpa only [Real.norm_of_nonneg (exterior_nonneg _)] using
    norm_ray_le_rayMajorant (le_rfl : |x| ≤ |x|) j
theorem continuous_periodicLoad : Continuous periodicLoad := by
  unfold periodicLoad
  apply Continuous.sub _ (continuous_contact.comp continuous_latticeDistance)
  apply continuous_iff_continuousAt.mpr
  intro x
  let R := |x| + 1
  have hR : 0 ≤ R := by unfold R; positivity
  have hU (j : ℤ) : Continuous (fun z => exterior (rayDistance z j)) :=
    continuous_exterior.comp (continuous_abs.comp (continuous_id.sub continuous_const))
  have hOn : ContinuousOn (fun z => ∑' j : ℤ, exterior (rayDistance z j)) (Icc (-R) R) :=
    continuousOn_tsum (fun j => (hU j).continuousOn) (summable_rayMajorant hR)
      (fun j _ hz => norm_ray_le_rayMajorant (abs_le.mpr hz) j)
  have hnb : Icc (-R) R ∈ 𝓝 x := Icc_mem_nhds_iff.mpr
    ⟨by unfold R; linarith only [neg_abs_le x], by unfold R; linarith only [le_abs_self x]⟩
  have hx : x ∈ Icc (-R) R := mem_of_mem_nhds hnb
  exact (hOn x hx).continuousAt hnb
theorem continuousOn_spanLoad_active (m : ℕ) :
    ContinuousOn (spanLoad m) {z | -contactRadius ≤ z ∧ -contactRadius ≤ opposite m z} := by
  have hsum : Continuous (fun z => ∑ j ∈ Finset.range m, exterior (rayDistance z j)) :=
    continuous_finsetSum _ fun j _ =>
      continuous_exterior.comp (continuous_abs.comp (continuous_id.sub continuous_const))
  refine (hsum.sub (continuous_contact.comp continuous_latticeDistance)).continuousOn.congr ?_
  intro z hz
  exact if_pos hz
end Krzyz.ReferenceResidual
end Replay_ReferencePeriod
noncomputable section Replay_ReferenceClip
namespace Krzyz.ReferenceResidual
open Set ReferenceProfile ReferenceTail RayTail
open scoped Real
def oneSidedLoad (z : ℝ) : ℝ :=
  if -contactRadius ≤ z then periodicLoad z - missingRay z else 0
theorem continuousOn_missingRay : ContinuousOn missingRay (Ici (-contactRadius)) := by
  unfold missingRay
  refine continuousOn_tsum ?_ (missingRay_summable (z := -contactRadius) le_rfl) ?_
  · intro j
    exact (continuous_exterior.comp ((continuous_id.add continuous_const).add continuous_const)).continuousOn
  · intro j z hz
    rw [Real.norm_of_nonneg (exterior_nonneg _)]
    apply exterior_antitone
    unfold location
    exact add_le_add (add_le_add (mem_Ici.mp hz) le_rfl) le_rfl
theorem opposite_involution (m : ℕ) : Function.Involutive (opposite m) := by
  intro z
  unfold opposite
  ring
theorem periodicLoad_opposite (m : ℕ) (z : ℝ) : periodicLoad (opposite m z) = periodicLoad z := by
  have he : opposite m z = (m : ℝ) * (2 * π) - z := by unfold opposite; ring
  rw [he]
  exact (periodicLoad_periodic.nat_mul_sub_eq m).trans (periodicLoad_even z)
theorem spanLoad_opposite (m : ℕ) (z : ℝ) : spanLoad m (opposite m z) = spanLoad m z := by
  have hf := opposite_involution m z
  by_cases h : -contactRadius ≤ z ∧ -contactRadius ≤ opposite m z
  · rw [spanLoad_eq_periodic_sub_tails h.1 h.2,
      spanLoad_eq_periodic_sub_tails h.2 (hf.symm ▸ h.1), hf, periodicLoad_opposite]
    ring
  · have hr : ¬(-contactRadius ≤ opposite m z ∧ -contactRadius ≤ opposite m (opposite m z)) := by
      simpa only [hf, and_comm] using h
    simp only [spanLoad, if_neg hr, if_neg h]
theorem spanLoad_eq_oneSided_sub_tail {m : ℕ} {z : ℝ} (hr : -contactRadius ≤ opposite m z) :
    spanLoad m z = oneSidedLoad z - (if -contactRadius ≤ z then missingRay (opposite m z) else 0) := by
  by_cases hl : -contactRadius ≤ z
  · rw [spanLoad_eq_periodic_sub_tails hl hr, oneSidedLoad, if_pos hl, if_pos hl]
  · have h : ¬(-contactRadius ≤ z ∧ -contactRadius ≤ opposite m z) := fun h => hl h.1
    rw [spanLoad, if_neg h, oneSidedLoad, if_neg hl, if_neg hl, sub_zero]
theorem spanLoad_le_oneSided {m : ℕ} {z : ℝ} (hr : -contactRadius ≤ opposite m z) :
    spanLoad m z ≤ oneSidedLoad z := by
  rw [spanLoad_eq_oneSided_sub_tail hr]
  apply sub_le_self
  split_ifs
  · exact tsum_nonneg fun _ => exterior_nonneg _
  · exact le_rfl
end Krzyz.ReferenceResidual
end Replay_ReferenceClip
noncomputable section Replay_ReferenceNearReduction
namespace Krzyz.ReferenceNear
open MeasureTheory Set ReferenceProfile ReferenceResidual ReferenceTail
open scoped Real
def spanLength (m : ℕ) (α β : ℝ) : ℝ := 2 * (m : ℝ) * π - α - β
def nearLength (α : ℝ) : ℝ := 14 * π - α
theorem span_mul_pi {m : ℕ} (hm : 9 ≤ m) : (9 : ℝ) * π ≤ (m : ℝ) * π :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast hm) Real.pi_pos.le
theorem nearLength_pos {α : ℝ} (hα : |α| ≤ 881 / 1000) : 0 < nearLength α := by
  unfold nearLength
  linarith only [(abs_le.mp hα).2, Real.pi_gt_three]
theorem spanLength_gt {m : ℕ} (hm : 9 ≤ m) {α β : ℝ}
    (hα : |α| ≤ 881 / 1000) (hβ : |β| ≤ 881 / 1000) : 54 < spanLength m α β := by
  unfold spanLength
  linarith only [span_mul_pi hm, (abs_le.mp hα).2, (abs_le.mp hβ).2, Real.pi_gt_d4]
def nearWeightDenominator (ℓ L s : ℝ) : ℝ := ℓ * (1 - s) + 2 * s * L
def nearWeightParameter (ℓ L s : ℝ) : ℝ := ℓ * (1 - s) / nearWeightDenominator ℓ L s
def nearNormalizedWeight (h v u : ℝ) : ℝ :=
  u ^ 2 * Real.sqrt (1 - h * u ^ 2) / (v + (1 - v) * u ^ 2)
theorem nearWeightDenominator_pos {ℓ L s : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) : 0 < nearWeightDenominator ℓ L s := by
  unfold nearWeightDenominator
  rcases lt_or_eq_of_le hs with h | h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hℓ.le (sub_nonneg.mpr hs₁))
      (mul_pos (mul_pos (by norm_num) h) hL)
  · subst s
    simpa using hℓ
theorem nearWeightParameter_mem {ℓ L s : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) : nearWeightParameter ℓ L s ∈ Icc 0 1 := by
  have hden := nearWeightDenominator_pos hℓ hL hs hs₁
  refine ⟨div_nonneg (mul_nonneg hℓ.le (sub_nonneg.mpr hs₁)) hden.le, (div_le_one₀ hden).2 ?_⟩
  unfold nearWeightDenominator
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hs) hL.le)
theorem nearNormalizedWeight_mem {h v u : ℝ} (hh : 0 ≤ h) (hv : v ∈ Icc 0 1)
    (hu : u ∈ Icc 0 1) : nearNormalizedWeight h v u ∈ Icc 0 1 := by
  let d := v + (1 - v) * u ^ 2
  have hd : 0 ≤ d := add_nonneg hv.1 (mul_nonneg (sub_nonneg.mpr hv.2) (sq_nonneg _))
  have hroot : Real.sqrt (1 - h * u ^ 2) ≤ 1 := by
    calc
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (sub_le_self _ (mul_nonneg hh (sq_nonneg _)))
      _ = 1 := Real.sqrt_one
  have hnum : u ^ 2 * Real.sqrt (1 - h * u ^ 2) ≤ d := by
    calc
      _ ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left hroot (sq_nonneg _)
      _ ≤ _ := by
        have hsq : u ^ 2 ≤ 1 := by
          have h := pow_le_pow_left₀ hu.1 hu.2 2
          simpa only [one_pow] using h
        unfold d
        nlinarith only [mul_nonneg hv.1 (sub_nonneg.mpr hsq)]
  change u ^ 2 * Real.sqrt (1 - h * u ^ 2) / d ∈ Icc 0 1
  refine ⟨div_nonneg (by positivity) hd, ?_⟩
  rcases lt_or_eq_of_le hd with hpos | hzero
  · exact (div_le_one₀ hpos).2 hnum
  · rw [← hzero, div_zero]
    exact zero_le_one
theorem nearWeight_change_density {ℓ L s u : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hu : 0 ≤ u) :
    MiddleBlock.weight ℓ s (L * u ^ 2) * (2 * L * u) =
      (2 * L * Real.sqrt L / nearWeightDenominator ℓ L s) *
        nearNormalizedWeight (L / ℓ) (nearWeightParameter ℓ L s) u := by
  let J := nearWeightDenominator ℓ L s
  let v := nearWeightParameter ℓ L s
  let d := v + (1 - v) * u ^ 2
  let r := Real.sqrt (1 - (L / ℓ) * u ^ 2)
  have hJ : 0 < J := nearWeightDenominator_pos hℓ hL hs hs₁
  have hden : ℓ * (1 - s) + 2 * s * (L * u ^ 2) = J * d := by
    have hv : J * v = ℓ * (1 - s) := by
      change J * (ℓ * (1 - s) / J) = ℓ * (1 - s)
      field_simp [hJ.ne']
    have hsum : J = ℓ * (1 - s) + 2 * s * L := rfl
    unfold d
    calc
      _ = ℓ * (1 - s) + (J - ℓ * (1 - s)) * u ^ 2 := by rw [hsum]; ring
      _ = _ := by rw [← hv]; ring
  have hrad : (L * u ^ 2) / ℓ = (L / ℓ) * u ^ 2 := by ring
  unfold MiddleBlock.weight nearNormalizedWeight
  rw [hden, hrad, Real.sqrt_mul hL.le, Real.sqrt_sq hu]
  change (Real.sqrt L * u * r / (J * d)) * (2 * L * u) =
    (2 * L * Real.sqrt L / J) * (u ^ 2 * r / d)
  by_cases hd : d = 0
  · simp [hd]
  · field_simp [hJ.ne', hd]
end Krzyz.ReferenceNear
end Replay_ReferenceNearReduction
noncomputable section Replay_ReferenceNearComparison
namespace Krzyz.ReferenceNear
open MeasureTheory Set ReferenceProfile ReferenceResidual ReferenceTail
open scoped Real
theorem measurable_nearNormalizedWeight (h v : ℝ) : Measurable (nearNormalizedWeight h v) := by
  have hsq : Continuous (fun u : ℝ => u ^ 2) := continuous_id.pow 2
  have hroot : Continuous (fun u : ℝ => Real.sqrt (1 - h * u ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hsq.const_mul h))
  have hden : Continuous (fun u : ℝ => v + (1 - v) * u ^ 2) :=
    continuous_const.add (hsq.const_mul (1 - v))
  exact (hsq.mul hroot).measurable.div hden.measurable
theorem intervalIntegrable_comp_of_clipped {f g w : ℝ → ℝ} {S : Set ℝ}
    (hf : Continuous f) (hS : IsClosed S) (hg : ContinuousOn g S)
    (hgzero : ∀ z ∉ S, g z = 0) (hw : Measurable w) (hwBound : ∀ u ∈ Icc 0 1, w u ∈ Icc 0 1) :
    IntervalIntegrable (fun u => g (f u) * w u) volume 0 1 := by
  classical
  let D := Icc (0 : ℝ) 1 ∩ f ⁻¹' S
  have hD : IsCompact D := isCompact_Icc.inter_right (hS.preimage hf)
  have hcont : ContinuousOn (fun u => ‖g (f u)‖) D :=
    (hg.comp hf.continuousOn (fun _ hu => hu.2)).norm
  obtain ⟨M, hM⟩ := hD.bddAbove_image hcont
  have hmeasG : Measurable g := by
    have hEq : S.piecewise g (fun _ => 0) = g := by
      funext z
      by_cases hz : z ∈ S
      · exact piecewise_eq_of_mem S g _ hz
      · rw [piecewise_eq_of_notMem S g _ hz, hgzero z hz]
    rw [← hEq]
    exact hg.measurable_piecewise continuousOn_const hS.measurableSet
  have hmeas : Measurable (fun u => g (f u) * w u) := (hmeasG.comp hf.measurable).mul hw
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
  apply Measure.integrableOn_of_bounded (μ := volume) (M := max M 0)
    (by simp [Real.volume_Icc]) hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu
  have huW := hwBound u hu
  have huG : ‖g (f u)‖ ≤ max M 0 := by
    by_cases h : f u ∈ S
    · exact (hM ⟨u, ⟨hu, h⟩, rfl⟩).trans (le_max_left _ _)
    · rw [hgzero _ h, norm_zero]
      exact le_max_right _ _
  rw [norm_mul, Real.norm_of_nonneg huW.1]
  exact (mul_le_mul huG huW.2 huW.1 (le_max_right _ _)).trans_eq (mul_one _)
theorem near_integrable_span (m : ℕ) {f w : ℝ → ℝ} (hf : Continuous f)
    (hw : Measurable w) (hW : ∀ u ∈ Icc 0 1, w u ∈ Icc 0 1) :
    IntervalIntegrable (fun u => spanLoad m (f u) * w u) volume 0 1 := by
  let S : Set ℝ := Ici (-contactRadius) ∩ opposite m ⁻¹' Ici (-contactRadius)
  have hOpp : Continuous (opposite m) := continuous_const.sub continuous_id
  have hS : IsClosed S := isClosed_Ici.inter (isClosed_Ici.preimage hOpp)
  exact intervalIntegrable_comp_of_clipped (S := S) hf hS (continuousOn_spanLoad_active m)
    (fun z hz => if_neg hz) hw hW
theorem intervalIntegrable_near_weightedSpan {m : ℕ} (hm : 9 ≤ m) {α β s : ℝ}
    (hα : |α| ≤ 881 / 1000) (hβ : |β| ≤ 881 / 1000) (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    IntervalIntegrable (fun z => spanLoad m z * MiddleBlock.weight (spanLength m α β) s (z - α))
      volume α (14 * π) := by
  let L := nearLength α
  let ℓ := spanLength m α β
  let h := L / ℓ
  let v := nearWeightParameter ℓ L s
  let c := 2 * L * Real.sqrt L / nearWeightDenominator ℓ L s
  let f (u : ℝ) := α + L * u ^ 2
  let f' (u : ℝ) := 2 * L * u
  let g (z : ℝ) := spanLoad m z * MiddleBlock.weight ℓ s (z - α)
  have hL := nearLength_pos hα
  have hℓ : 0 < ℓ := by linarith only [spanLength_gt hm hα hβ]
  have hf : Continuous f := continuous_const.add ((continuous_id.pow 2).const_mul L)
  have hf₀ : f 0 = α := by simp [f]
  have hf₁ : f 1 = 14 * π := by unfold f L nearLength; ring
  have hD (u : ℝ) : HasDerivAt f (f' u) u := by
    apply ((((hasDerivAt_id' u).fun_pow 2).const_mul L).const_add α).congr_deriv
    unfold f'
    ring
  have hCV := integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg (a := (0 : ℝ)) (b := 1) (g := g)
    hf.continuousOn (fun u _ => hD u) (fun u hu => by
      unfold f'
      exact mul_nonneg (mul_nonneg (by norm_num) hL.le) hu.1.le) zero_le_one
  rw [hf₀, hf₁] at hCV
  have hv : v ∈ Icc 0 1 := nearWeightParameter_mem hℓ hL hs hs₁
  have hW : ∀ u ∈ Icc 0 1, nearNormalizedWeight h v u ∈ Icc 0 1 :=
    fun _ hu => nearNormalizedWeight_mem (div_nonneg hL.le hℓ.le) hv hu
  have hint := (near_integrable_span m hf (measurable_nearNormalizedWeight h v) hW).const_mul c
  have hnormal := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hint
  have hab : α ≤ 14 * π := by
    unfold nearLength at hL
    linarith only [hL]
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
  apply hCV.mp
  apply hnormal.congr_fun _ measurableSet_Icc
  intro u hu
  have hArg : f u - α = L * u ^ 2 := by unfold f; ring
  change c * (spanLoad m (f u) * nearNormalizedWeight h v u) =
    (2 * L * u) * (spanLoad m (f u) * MiddleBlock.weight ℓ s (f u - α))
  rw [hArg, show (2 * L * u) * (spanLoad m (f u) * MiddleBlock.weight ℓ s (L * u ^ 2)) =
    spanLoad m (f u) * (MiddleBlock.weight ℓ s (L * u ^ 2) * (2 * L * u)) by ring,
    nearWeight_change_density hℓ hL hs hs₁ hu.1]
  change c * (spanLoad m (f u) * nearNormalizedWeight h v u) =
    spanLoad m (f u) * (c * nearNormalizedWeight h v u)
  ring
end Krzyz.ReferenceNear
end Replay_ReferenceNearComparison
noncomputable section Replay_ReferencePanelBounds
namespace Krzyz.ReferenceNear
open MeasureTheory Set
end Krzyz.ReferenceNear
end Replay_ReferencePanelBounds
noncomputable section Replay_ReferenceFiniteQuadrature
namespace Krzyz.ReferenceFiniteAngular
open Set MeasureTheory ReferenceProfile ReferenceResidual
open scoped Real
def radius (m : ℕ) (α β : ℝ) : ℝ := (m : ℝ) * π - (α + β) / 2
def position (m : ℕ) (α β t : ℝ) : ℝ := (m : ℝ) * π + (α - β) / 2 + radius m α β * t
theorem radius_pos_of_offsets {m : ℕ} {α β : ℝ} (hm : 2 ≤ m)
    (hα : |α| ≤ 9 * π / 32) (hβ : |β| ≤ 9 * π / 32) : 0 < radius m α β := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h := mul_le_mul_of_nonneg_right hmR Real.pi_pos.le
  unfold radius
  linarith only [h, (abs_le.mp hα).2, (abs_le.mp hβ).2, Real.pi_pos]
theorem cosine_substitution (b : ℝ → ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (∫ t in (-1 : ℝ)..1, b t * (√(1 - t ^ 2) / (1 - s * t))) =
      ∫ θ in 0..π, b (Real.cos θ) * angularWeight (Real.cos θ) s := by
  let g := fun t : ℝ => b t * (√(1 - t ^ 2) / (1 - s * t))
  have hsin (θ : ℝ) (hθ : θ ∈ Ioo (min 0 π) (max 0 π)) : -Real.sin θ ≤ 0 := by
    rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := g)
    Real.continuous_cos.continuousOn (fun θ _ => Real.hasDerivAt_cos θ) hsin
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at he
  simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg, neg_inj] at he
  change (∫ t in (-1 : ℝ)..1, g t) = _
  rw [← he]
  apply intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le
  intro θ hθ
  have ht : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  have hd : 0 < 1 - s * Real.cos θ := by
    by_cases h : s = 1
    · simpa [h] using sub_pos.mpr ht
    · have hst := mul_le_mul_of_nonneg_left ht.le hs.1
      linarith only [hst, lt_of_le_of_ne hs.2 h]
  change g (Real.cos θ) * Real.sin θ = b (Real.cos θ) * angularWeight (Real.cos θ) s
  rw [angularWeight_of_denominator_ne_zero hd.ne']
  unfold g
  rw [← Real.sin_eq_sqrt_one_sub_cos_sq hθ.1.le hθ.2.le,
    show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith only [Real.sin_sq_add_cos_sq θ]]
  ring
def angularIntegrand (m : ℕ) (α β s θ : ℝ) : ℝ :=
  spanLoad m (position m α β (Real.cos θ)) * angularWeight (Real.cos θ) s
def momentPlus (m : ℕ) (α β s : ℝ) : ℝ :=
  radius m α β ^ 2 * ∫ θ in 0..π, angularIntegrand m α β s θ
def momentMinus (m : ℕ) (α β s : ℝ) : ℝ :=
  radius m α β ^ 2 * ∫ θ in 0..π,
    spanLoad m (position m α β (Real.cos θ)) * angularWeight (-Real.cos θ) s
theorem norm_spanLoad_le (m : ℕ) (z : ℝ) : ‖spanLoad m z‖ ≤ (m : ℝ) + 2 := by
  unfold spanLoad
  split_ifs
  · have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range m, exterior (rayDistance z j) :=
      Finset.sum_nonneg fun _ _ => exterior_nonneg _
    have hsum_le : (∑ j ∈ Finset.range m, exterior (rayDistance z j)) ≤ (m : ℝ) := by
      calc
        _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun _ _ => exterior_le_one _
        _ = _ := by simp
    have hc₀ := one_le_contact (latticeDistance z)
    have hc₂ : contact (latticeDistance z) ≤ 2 := by
      unfold contact
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [sq_nonneg (contactParameter (latticeDistance z))])
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hsum_nonneg, hsum_le, hc₀, hc₂, Nat.cast_nonneg (α := ℝ) m]
  · rw [norm_zero]
    positivity
theorem measurable_spanLoad (m : ℕ) : Measurable (spanLoad m) := by
  let S : Set ℝ := Icc (-contactRadius) (2 * (m : ℝ) * π + contactRadius)
  have hS (z : ℝ) : z ∈ S ↔ -contactRadius ≤ z ∧ -contactRadius ≤ opposite m z := by
    unfold S opposite
    exact and_congr_right (fun _ => by constructor <;> intro h <;> linarith only [h])
  have hcont : ContinuousOn (spanLoad m) S :=
    (continuousOn_spanLoad_active m).mono (fun z hz => (hS z).mp hz)
  have he : S.piecewise (spanLoad m) (fun _ => 0) = spanLoad m := by
    funext z
    by_cases hz : z ∈ S
    · exact piecewise_eq_of_mem S _ _ hz
    · rw [piecewise_eq_of_notMem S _ _ hz, spanLoad, if_neg (mt (hS z).mpr hz)]
  rw [← he]
  exact hcont.measurable_piecewise continuousOn_const measurableSet_Icc
theorem momentMinus_eq_momentPlus_swap (m : ℕ) (α β s : ℝ) :
    momentMinus m α β s = momentPlus m β α s := by
  have hr : radius m α β = radius m β α := by unfold radius; ring
  let f := fun θ => spanLoad m (position m α β (Real.cos θ)) * angularWeight (-Real.cos θ) s
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) f π
  rw [sub_self, sub_zero] at h
  unfold momentMinus momentPlus
  rw [hr]
  congr 1
  change (∫ θ in 0..π, f θ) = ∫ θ in 0..π, angularIntegrand m β α s θ
  rw [← h]
  apply intervalIntegral.integral_congr
  intro θ _
  change spanLoad m (position m α β (Real.cos (π - θ))) * angularWeight (-Real.cos (π - θ)) s =
    spanLoad m (position m β α (Real.cos θ)) * angularWeight (Real.cos θ) s
  rw [Real.cos_pi_sub, neg_neg]
  have he : opposite m (position m β α (Real.cos θ)) = position m α β (-Real.cos θ) := by
    unfold opposite position radius
    ring
  rw [← he, spanLoad_opposite]
end Krzyz.ReferenceFiniteAngular
end Replay_ReferenceFiniteQuadrature
noncomputable section Replay_ExteriorPointAngular
namespace Krzyz.Proofs.ExteriorPointAngular
open Set MeasureTheory ExteriorPointTest ReferenceFiniteAngular ReferenceResidual
theorem signedPoissonMoment_eq_affine {c r : ℝ} (hr : 0 < r)
    (weight : ℝ → ℝ) (s : ℝ) :
    signedPoissonMoment c r weight s =
      r^2 * ∫ t in (-1 : ℝ)..1, weight (c+r*t)*(Real.sqrt (1-t^2)/(1-s*t)) := by
  let F (x : ℝ) := weight x*torsion c r x/(1-s*((x-c)/r))
  let G (t : ℝ) := weight (c+r*t)*(Real.sqrt (1-t^2)/(1-s*t))
  have hab : c-r ≤ c+r := by linarith only [hr]
  have hAffine := intervalIntegral.smul_integral_comp_mul_add
    (a := (-1 : ℝ)) (b := (1 : ℝ)) F r c
  rw [show r*(-1 : ℝ)+c = c-r by ring,show r*1+c = c+r by ring,smul_eq_mul] at hAffine
  have hNorm (t : ℝ) : F (r*t+c) = r*G t := by
    rw [add_comm (r*t) c]
    dsimp [F,G,torsion]
    rw [show r^2-(c+r*t-c)^2 = r^2*(1-t^2) by ring,
      Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le,
      show (c+r*t-c)/r = t from (div_eq_iff hr.ne').mpr (by ring)]
    ring
  have hNormInt : (∫ t in (-1 : ℝ)..1, F (r*t+c)) =
      r * ∫ t in (-1 : ℝ)..1, G t := by
    simp_rw [hNorm,intervalIntegral.integral_const_mul]
  change (∫ x in Ioo (c-r) (c+r), F x) = r^2*(∫ t in (-1 : ℝ)..1, G t)
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hab,
    ← hAffine,hNormInt]
  ring
theorem signedPoissonMoment_eq_momentPlus (m : ℕ) (α β s : ℝ)
    (hr : 0 < radius m α β) (hs : s ∈ Ico (0:ℝ) 1) :
    signedPoissonMoment ((m:ℝ)*Real.pi+(α-β)/2) (radius m α β) (spanLoad m) s =
      momentPlus m α β s := by
  rw [signedPoissonMoment_eq_affine hr,momentPlus]
  exact congrArg (fun u : ℝ => (radius m α β)^2*u)
    (cosine_substitution (fun t => spanLoad m (position m α β t)) ⟨hs.1,hs.2.le⟩)
theorem signedPoissonMoment_eq_momentMinus (m : ℕ) (α β s : ℝ)
    (hr : 0 < radius m α β) (hs : s ∈ Ico (0:ℝ) 1) :
    signedPoissonMoment ((m:ℝ)*Real.pi+(α-β)/2) (radius m α β) (spanLoad m) (-s) =
      momentMinus m α β s := by
  rw [signedPoissonMoment_eq_affine hr,momentMinus_eq_momentPlus_swap]
  let r := radius m α β
  let f := fun t : ℝ => spanLoad m (position m α β t)*
    (Real.sqrt (1-t^2)/(1-(-s)*t))
  have hswap : radius m β α = r := by unfold r radius; ring
  have hNeg := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  simp only [neg_neg] at hNeg
  have hReflect (t : ℝ) : f (-t) = spanLoad m (position m β α t)*
      (Real.sqrt (1-t^2)/(1-s*t)) := by
    have hpt : position m α β (-t) = opposite m (position m β α t) := by
      unfold position opposite radius
      ring
    simp only [f,hpt,spanLoad_opposite,neg_sq,neg_mul_neg]
  change r^2*(∫ t in (-1 : ℝ)..1, f t) = _
  rw [← hNeg,momentPlus,hswap]
  simp_rw [hReflect]
  exact congrArg (fun u : ℝ => r^2*u)
    (cosine_substitution (fun t => spanLoad m (position m β α t)) ⟨hs.1,hs.2.le⟩)
end Krzyz.Proofs.ExteriorPointAngular
end Replay_ExteriorPointAngular
noncomputable section Replay_ActualRadialSpanComparison
namespace Krzyz.Proofs.ActualRadialSpanComparison
open Filter Set MeasureTheory AtomMotion BoundaryClosed BoundaryTrace ActualSourceCapChart
  ActualIntervalRadialResponse IntervalSeparatedPointTest ExteriorPointAngular ExteriorPointTest
  ReferenceResidual ReferenceFiniteAngular
theorem actual_cap_span_integral_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {cut : ℝ} {L R c : ι → ℝ}
    (hSigns : ∀ i, Signs n p i (L i) (R i) (c i))
    (hInside : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      ∀ i, A cut < A (L i) ∧ A (R i) < A cut+2*Real.pi*(n : ℝ))
    (hSep : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      ∀ i j, i ≠ j → A (R i) < A (L j) ∨ A (R j) < A (L i))
    (hZero : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      ∀ t ∈ Ico (A cut) (A cut+2*Real.pi*(n : ℝ)),
        (∀ i, t ∉ Ioo (A (L i)) (A (R i))) →
        scaledTrace (Nat.cast_pos.mpr hn) p hp t = 0)
    (i : ι) {m : ℕ} {α β shift : ℝ}
    (hLeft : (n : ℝ)*boundaryAngle (n : ℝ) p (L i) = shift+α)
    (hRight : (n : ℝ)*boundaryAngle (n : ℝ) p (R i) = shift+2*(m : ℝ)*Real.pi-β)
    (hMoments : ∀ s ∈ Ioo (0 : ℝ) 1, momentPlus m α β s ≤ 0 ∧ momentMinus m α β s ≤ 0) :
    let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
    let u := scaledTrace (Nat.cast_pos.mpr hn) p hp
    let integral := ∫ x in Ioo (A (L i)) (A (R i)), u x*spanLoad m (x-shift)
    integral ≤ (1/2 : ℝ)*momentPlus m α β 0 ∧
      (momentPlus m α β 0 < 0 → integral < 0) := by
  dsimp only
  let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
  let u := scaledTrace (Nat.cast_pos.mpr hn) p hp
  let a := A (L i)
  let b := A (R i)
  let v := fun t => if t ∈ Icc a b then u t else 0
  let e := fun t => u t-v t
  let w := fun t => spanLoad m (t-shift)
  let c₀ := (m : ℝ)*Real.pi+(α-β)/2
  let r := radius m α β
  obtain ⟨hab,hV,hOutside,he,⟨M,hM⟩,hPos,⟨ε,hε,hSeparated⟩,hNormal⟩ :=
    actual_interval_radial_response n hn p hMax hp hSite hSigns hInside hSep hZero i
  have hA : a = (c₀+shift)-r := hLeft.trans (by dsimp [c₀,r,radius]; ring)
  have hB : b = (c₀+shift)+r := hRight.trans (by dsimp [c₀,r,radius]; ring)
  have hr : 0 < r := by linarith only [hab,hA,hB]
  have hI : Ioo ((c₀+shift)-r) ((c₀+shift)+r) = Ioo a b := by rw [← hA,← hB]
  have hPlus (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : signedPoissonMoment (c₀+shift) r w s ≤ 0 := by
    rw [signedPoissonMoment_translate c₀ r shift s (spanLoad m),
      signedPoissonMoment_eq_momentPlus m α β s hr ⟨hs.1.le,hs.2⟩]
    exact (hMoments s hs).1
  have hMinus (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : signedPoissonMoment (c₀+shift) r w (-s) ≤ 0 := by
    rw [signedPoissonMoment_translate c₀ r shift (-s) (spanLoad m),
      signedPoissonMoment_eq_momentMinus m α β s hr ⟨hs.1.le,hs.2⟩]
    exact (hMoments s hs).2
  have hShift : Measurable w := (measurable_spanLoad m).comp (measurable_id.sub measurable_const)
  have hApply := radial_integral_le_half_torsion_of_signed_moments
    (c := c₀+shift) (u := v) (e := e) (w := w) (M := M) (B := (m : ℝ)+2)
    hr hε hV
    (fun y hy => hOutside y (by rwa [hI] at hy))
    (fun x hx => (hNormal x (hI ▸ hx)).1)
    he hM hPos
    (fun t ht => by
      rw [← hA, ← hB]
      exact hSeparated t ht)
    (fun x hx => (hNormal x (hI ▸ hx)).2)
    hShift (fun t => norm_spanLoad_le m (t-shift)) hPlus hMinus
  have hH₀ : (∫ x in Ioo ((c₀+shift)-r) ((c₀+shift)+r), torsion (c₀+shift) r x*w x) =
      momentPlus m α β 0 := by
    calc
      _ = signedPoissonMoment (c₀+shift) r w 0 := by
        unfold signedPoissonMoment
        simp only [zero_mul,sub_zero,div_one,mul_comm (w _)]
      _ = signedPoissonMoment c₀ r (spanLoad m) 0 :=
        signedPoissonMoment_translate c₀ r shift 0 (spanLoad m)
      _ = _ := signedPoissonMoment_eq_momentPlus m α β 0 hr ⟨le_rfl,zero_lt_one⟩
  have hCut : (∫ x in Ioo a b, v x*w x) = ∫ x in Ioo a b, u x*w x := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    change (if x ∈ Icc a b then u x else 0)*w x = u x*w x
    rw [if_pos (Ioo_subset_Icc_self hx)]
  rw [hH₀,hI,hCut] at hApply
  exact hApply
theorem cap_loss_nonpos_and_strict {a b shift K : ℝ} {m : ℕ} (hm : 0 < m)
    {u residual : ℝ → ℝ} (hU : Continuous u) (hU₀ : ∀ x ∈ Ioo a b, 0 ≤ u x)
    (hK : 0 < K)
    (hMajor : ∀ᵐ x ∂(volume.restrict (Ioo a b)), residual x ≤ K*spanLoad m (x-shift))
    (hIntegrable : IntegrableOn (fun x => u x*residual x) (Ioo a b))
    (hLong : 2 ≤ m → (∫ x in Ioo a b, u x*spanLoad m (x-shift)) < 0) :
    (∫ x in Ioo a b, u x*residual x) ≤ 0 ∧
      (2 ≤ m → (∫ x in Ioo a b, u x*residual x) < 0) := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  let w := fun x => spanLoad m (x-shift)
  have hW : Measurable w := (measurable_spanLoad m).comp (measurable_id.sub measurable_const)
  have hUI : Integrable u μ :=
    (hU.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hP : Integrable (fun x => u x*w x) μ :=
    hUI.mul_bdd hW.aestronglyMeasurable (Eventually.of_forall fun x => norm_spanLoad_le m (x-shift))
  have hM : (∫ x in Ioo a b, u x*residual x) ≤ K*(∫ x in Ioo a b, u x*w x) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hIntegrable (hP.const_mul K)
    filter_upwards [hMajor, (ae_restrict_mem measurableSet_Ioo : ∀ᵐ x ∂μ, x ∈ Ioo a b)] with x hx hI
    have hc := mul_le_mul_of_nonneg_left hx (hU₀ x hI)
    change u x*residual x ≤ K*(u x*w x)
    rw [mul_left_comm]
    exact hc
  have hStrict (h₂ : 2 ≤ m) : (∫ x in Ioo a b, u x*residual x) < 0 :=
    hM.trans_lt (mul_neg_of_pos_of_neg hK (hLong h₂))
  refine ⟨?_,hStrict⟩
  by_cases h₂ : 2 ≤ m
  · exact (hStrict h₂).le
  · have hm₁ : m = 1 := by omega
    have hw₀ : (∫ x in Ioo a b, u x*w x) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [(ae_restrict_mem measurableSet_Ioo : ∀ᵐ x ∂μ, x ∈ Ioo a b)] with x hx
      exact mul_nonpos_of_nonneg_of_nonpos (hU₀ x hx)
        (by simpa only [w,hm₁] using span_one_nonpos (x-shift))
    exact hM.trans (mul_nonpos_of_nonneg_of_nonpos hK.le hw₀)
end Krzyz.Proofs.ActualRadialSpanComparison
end Replay_ActualRadialSpanComparison
noncomputable section Replay_BoundaryVariationNormal
namespace Krzyz.BoundaryVariation
open Complex Filter Set AtomMotion ContourAtomMotion BoundaryClosed BoundaryCapMap
open scoped Topology
theorem variationTrace_at_boundaryAngle {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hm : ∀ i, 0 < p.2 i) (θ : ℝ) :
    variationTrace n hn p hm ((n : ℝ) * boundaryAngle (n : ℝ) p θ) =
      (sourcePotential n (diskFunction p) (boundaryPoint (n : ℝ) p θ)).re := by
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold variationTrace
  rw [mul_div_cancel_left₀ _ hq.ne', closedInverse_on_boundary hq p hm]
theorem hasDerivAt_cosine_background (y : ℝ) :
    HasDerivAt (fun X : ℝ => (Real.exp (-X) - Real.exp X) * Real.cos y) (-2 * Real.cos y) 0 := by
  have hNeg : HasDerivAt (fun X : ℝ => Real.exp (-X)) (-1) 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).neg.exp
    change HasDerivAt (fun X : ℝ => Real.exp (-X)) (Real.exp (-(0 : ℝ)) * (-1)) 0 at h
    simpa only [neg_zero, Real.exp_zero, one_mul] using h
  have hPos : HasDerivAt Real.exp 1 0 := by simpa only [Real.exp_zero] using Real.hasDerivAt_exp 0
  apply ((hNeg.fun_sub hPos).mul_const (Real.cos y)).congr_deriv
  ring
theorem periodic_and_lineVariationPoisson_normal_matching {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hm : ∀ i, 0 < p.2 i) (i : ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    {a b θi θ : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i)) (hθ : θ ∈ Ioo a b)
    (hawayL : ∀ t ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site t)
    (hawayR : ∀ t ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site t)
    (hnegL : ∀ t ∈ Ioo a θi, (phaseDeriv n p (site t)).re < 0)
    (hnegR : ∀ t ∈ Ioo θi b, (phaseDeriv n p (site t)).re < 0)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hm hwidth hpos))
    (hsector : closure (rightCap (n : ℝ) p a b) ⊆ sector ((a + b) / 2))
    (hpole : site (p.1 i) ∈ closure (rightCap (n : ℝ) p a b))
    (hsole : ∀ j, j ≠ i → site (p.1 j) ∉ closure (rightCap (n : ℝ) p a b))
    (hregular : phaseDeriv n p (boundaryPoint (n : ℝ) p θ) ≠ 0) :
    let y := (n : ℝ) * boundaryAngle (n : ℝ) p θ
    let v := variationTrace n hn p hm y
    let z := (y : ℂ) * I
    let left := fun X : ℝ => if X = 0 then v else periodicVariationPoisson n hn p hm (z + (X : ℂ))
    let right := fun X : ℝ => if X = 0 then v else lineVariationPoisson n hn p hm a b (z + (X : ℂ))
    let D := (-StationaryPhasePolynomial.variation n p (boundaryPoint (n : ℝ) p θ)).re
    HasDerivWithinAt left (D + 2 * Real.cos y) (Iio 0) 0 ∧
      HasDerivWithinAt right D (Ioi 0) 0 ∧
      derivWithin left (Iio 0) 0 - derivWithin right (Ioi 0) 0 = 2 * Real.cos y := by
  dsimp only
  let y := (n : ℝ) * boundaryAngle (n : ℝ) p θ
  let v := variationTrace n hn p hm y
  let z := (y : ℂ) * I
  let w := boundaryPoint (n : ℝ) p θ
  let S := sourcePotential n (diskFunction p)
  let D := (-StationaryPhasePolynomial.variation n p w).re
  have hw0 : w ≠ 0 := by
    change BoundaryRadial.point (site θ) (zeroRadius (n : ℝ) p θ) ≠ 0
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hwunit : ‖w‖ < 1 := by
    change ‖BoundaryRadial.point (site θ) (zeroRadius (n : ℝ) p θ)‖ < 1
    rw [BoundaryRadial.norm_point (norm_site θ), Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (hpos θ hθ)
  have hAway (j : ι) : site (p.1 j) ≠ w := by
    intro he
    exact hwunit.ne (by rw [← he, norm_site])
  have hRaw := actual_normal_derivatives_at_inner_arc_of_shared n hn p hm hwidth hpos hθ hcrit hbij hregular
    (F := fun w => (S w).re) (D := D)
    (fun _ hW0 hWd => hasDerivAt_re_horizontal (hasDerivAt_potential_inverse hn.ne' p hMax hm
      hw0 hAway hregular hW0 hWd))
  have hz : coordinate ((a + b) / 2) n p w = z :=
    coordinate_inner_arc_eq_imaginary n hn p hm hwidth ⟨hθ.1.le, hθ.2.le⟩
  have hv : (S w).re = v := (variationTrace_at_boundaryAngle n hn p hm θ).symm
  dsimp only at hRaw
  rw [show coordinate ((a + b) / 2) n p (boundaryPoint (n : ℝ) p θ) = z from hz,
    show (S (boundaryPoint (n : ℝ) p θ)).re = v from hv] at hRaw
  obtain ⟨hL, hR⟩ := hRaw
  have hXre (X : ℝ) : (z + (X : ℂ)).re = X := by simp only [z, Complex.add_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, Complex.ofReal_re, zero_add]
  have hXim (X : ℝ) : (z + (X : ℂ)).im = y := by simp only [z, Complex.add_im, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, add_zero]
  let left := fun X : ℝ => if X = 0 then v else periodicVariationPoisson n hn p hm (z + (X : ℂ))
  let right := fun X : ℝ => if X = 0 then v else lineVariationPoisson n hn p hm a b (z + (X : ℂ))
  have hleft : HasDerivWithinAt left (D + 2 * Real.cos y) (Iio 0) 0 := by
    have hB := (hasDerivAt_cosine_background y).hasDerivWithinAt (s := Iio (0 : ℝ))
    have hDiff := (hL.fun_sub hB).congr_deriv (show D - (-2 * Real.cos y) = D + 2 * Real.cos y by ring)
    refine hDiff.congr_of_eventuallyEq ?_ ?_
    · have he : ∀ᶠ X : ℝ in 𝓝[Iio (0 : ℝ)] 0, X < 0 := self_mem_nhdsWithin
      filter_upwards [he] with X hX
      have hzX : (z + (X : ℂ)).re < 0 := by rwa [hXre]
      have hp := left_variation_eq_periodicPoisson n hn p hm hzX
      rw [hXre, hXim] at hp
      simp only [left, if_neg hX.ne]
      linarith only [hp]
    · simp only [left, if_true, neg_zero, sub_self, zero_mul, sub_zero]
  have hright : HasDerivWithinAt right D (Ioi 0) 0 := by
    refine hR.congr_of_eventuallyEq ?_ ?_
    · have he : ∀ᶠ X : ℝ in 𝓝[Ioi (0 : ℝ)] 0, 0 < X := self_mem_nhdsWithin
      filter_upwards [he] with X hX
      have hzX : z + (X : ℂ) ∈ rightHalfPlane := by
        change 0 < (z + (X : ℂ)).re
        rwa [hXre]
      simp only [right, if_neg hX.ne']
      exact (right_variation_eq_linePoisson n hn p hm i hwidth hpos ha hb hθi hsitei hawayL hawayR
        hnegL hnegR hcrit hbij hsector hpole hsole hzX).symm
    · simp only [right, if_true]
  refine ⟨hleft, hright, ?_⟩
  change derivWithin left (Iio 0) 0 - derivWithin right (Ioi 0) 0 = 2 * Real.cos y
  rw [hleft.derivWithin (uniqueDiffWithinAt_Iio 0), hright.derivWithin (uniqueDiffWithinAt_Ioi 0)]
  ring
end Krzyz.BoundaryVariation
end Replay_BoundaryVariationNormal
noncomputable section Replay_BoundaryVariationOperator
namespace Krzyz.BoundaryVariation
open Complex Filter Set MeasureTheory AtomMotion ContourAtomMotion BoundaryClosed BoundaryCapMap
open scoped Topology
theorem contDiffAt_variationTrace_open_seam {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hm : ∀ i, 0 < p.2 i)
    {a b θ : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t) (hθ : θ ∈ Ioo a b)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hm hwidth hpos))
    (hregular : phaseDeriv n p (boundaryPoint (n : ℝ) p θ) ≠ 0) :
    ContDiffAt ℝ 2 (variationTrace n hn p hm) ((n : ℝ) * boundaryAngle (n : ℝ) p θ) := by
  let y := (n : ℝ) * boundaryAngle (n : ℝ) p θ
  let z := (y : ℂ) * I
  let w := boundaryPoint (n : ℝ) p θ
  let S := sourcePotential n (diskFunction p)
  obtain ⟨W, hW, hw, hEq⟩ :=
    exists_shared_axis_inverse_at_inner_arc n hn p hm hwidth hpos hθ hcrit hbij hregular
  have hw0 : w ≠ 0 := by
    change BoundaryRadial.point (site θ) (zeroRadius (n : ℝ) p θ) ≠ 0
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hS : AnalyticAt ℂ S (W z) := by
    rw [show W z = w from hw]
    exact analyticAt_sourcePotential n (diskFunction p) hw0
  have hA : AnalyticAt ℂ (S ∘ W) z := hS.comp hW
  have hC : ContDiffAt ℝ 2 (fun t : ℝ => (S (W ((t : ℂ) * I))).re) y :=
    contDiffAt_re_analytic_along_imaginary_axis hA
  apply hC.congr_of_eventuallyEq
  filter_upwards [hEq] with t ht
  change (S (closedInverse (Nat.cast_pos.mpr hn) p hm (site (t / (n : ℝ))))).re =
    (S (W ((t : ℂ) * I))).re
  rw [ht]
theorem weldedTraceOperator_variationTrace_eq_cos {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hm : ∀ i, 0 < p.2 i) (i : ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    {a b θi θ : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i)) (hθ : θ ∈ Ioo a b)
    (hawayL : ∀ t ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site t)
    (hawayR : ∀ t ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site t)
    (hnegL : ∀ t ∈ Ioo a θi, (phaseDeriv n p (site t)).re < 0)
    (hnegR : ∀ t ∈ Ioo θi b, (phaseDeriv n p (site t)).re < 0)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hm hwidth hpos))
    (hsector : closure (rightCap (n : ℝ) p a b) ⊆ sector ((a + b) / 2))
    (hpole : site (p.1 i) ∈ closure (rightCap (n : ℝ) p a b))
    (hsole : ∀ j, j ≠ i → site (p.1 j) ∉ closure (rightCap (n : ℝ) p a b))
    (hregular : phaseDeriv n p (boundaryPoint (n : ℝ) p θ) ≠ 0) :
    let y := (n : ℝ) * boundaryAngle (n : ℝ) p θ
    weldedTraceOperator (n : ℝ) (variationTrace n hn p hm) (seamVariationTrace n hn p hm a b) y = 2 * Real.cos y := by
  dsimp only
  let q := (n : ℝ)
  let hq : 0 < q := Nat.cast_pos.mpr hn
  let L := fun t => q * boundaryAngle q p t
  let y := L θ
  let g := variationTrace n hn p hm
  let v := seamVariationTrace n hn p hm a b
  let z := (y : ℂ) * I
  let left := fun X : ℝ => if X = 0 then g y else periodicVariationPoisson n hn p hm (z + (X : ℂ))
  let right := fun X : ℝ => if X = 0 then g y else lineVariationPoisson n hn p hm a b (z + (X : ℂ))
  have hC₂ : ContDiffAt ℝ 2 g y :=
    contDiffAt_variationTrace_open_seam n hn p hm hwidth hpos hθ hcrit hbij hregular
  have hJ : derivWithin left (Iio 0) 0 - derivWithin right (Ioi 0) 0 = 2 * Real.cos y :=
    (periodic_and_lineVariationPoisson_normal_matching n hn p hm i hMax hwidth hpos ha hb hθi hsitei hθ
      hawayL hawayR hnegL hnegR hcrit hbij hsector hpole hsole hregular).2.2
  have hy : y ∈ Ioo (L a) (L b) :=
    ⟨mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hm hθ.1) hq,
      mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hm hθ.2) hq⟩
  have hEq (t : ℝ) (ht : t ∈ Icc (L a) (L b)) : v t = g t := by
    change (if t ∈ Icc (L a) (L b) then g t else 0) = g t
    exact if_pos ht
  have hyv := hEq y ⟨hy.1.le, hy.2.le⟩
  have hg := continuous_variationTrace n hn p hm
  have hgT := periodic_variationTrace n hn p hm
  have hv : Measurable v := Measurable.ite measurableSet_Icc hg.measurable measurable_const
  have hT : 2 * Real.pi * q ≠ 0 := (mul_pos Real.two_pi_pos hq).ne'
  obtain ⟨M, hM⟩ := (hgT.isBounded_of_continuous hT hg).exists_norm_le
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_range_self y))
  have hgM (t : ℝ) : ‖g t‖ ≤ M := hM _ (mem_range_self t)
  have hvM (t : ℝ) : ‖v t‖ ≤ M := by
    by_cases ht : t ∈ Icc (L a) (L b)
    · rw [hEq t ht]
      exact hgM t
    · change ‖if t ∈ Icc (L a) (L b) then g t else 0‖ ≤ M
      rwa [if_neg ht, norm_zero]
  have hvC : ContDiffAt ℝ 2 v y := by
    apply hC₂.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact hEq t ⟨ht.1.le, ht.2.le⟩
  have integrable_deficit {u : ℝ → ℝ} (huc : ContDiffAt ℝ 2 u y) (huM : ∀ t, ‖u t‖ ≤ M)
      (hu : Measurable u) : Integrable (fun s : ℝ => symmetricDeficit u y s / s ^ 2) := by
    obtain ⟨ε, B, hε, hB, hquad⟩ := exists_local_symmetric_quadratic_of_contDiffAt huc
    exact integrable_line_dividedDifference (measurable_symmetricDeficit hu y) hε hB
      (by positivity : 0 ≤ 4 * M) hquad (abs_symmetricDeficit_le huM y)
  change weldedTraceOperator q g v y = 2 * Real.cos y
  apply weldedTraceOperator_eq_of_deriv_match hq (left := left) (right := right) hg hgT hv hvM
    (by simp only [left, if_true, g]) (by simpa only [right, if_true] using hyv.symm) _ _
    (integrable_deficit hC₂ hgM hg.measurable) (integrable_deficit hvC hvM hv) hJ
  · intro X hX
    simp only [left, if_neg hX.ne, periodicVariationPoisson, g, z, q, Complex.ofReal_natCast]
  · intro X hX
    have hx : (z + (X : ℂ)).re = X := by simp [z]
    simp only [right, if_neg hX.ne', lineVariationPoisson, hx, v, z]
end Krzyz.BoundaryVariation
end Replay_BoundaryVariationOperator
noncomputable section Replay_ActualCapVariationOperator
namespace Krzyz.Proofs.ActualSourceCapChart
open Complex Set AtomMotion BoundaryClosed BoundaryTrace BoundaryCapMap BoundaryVariation
theorem variationTrace_eq_zero_of_scaledTrace_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {y : ℝ}
    (hy : scaledTrace (Nat.cast_pos.mpr hn) p hp y = 0) : variationTrace n hn p hp y = 0 := by
  let q := (n : ℝ)
  let hq : 0 < q := Nat.cast_pos.mpr hn
  obtain ⟨θ, hθ⟩ := surjective_boundaryAngle hq p hp (y / q)
  have heq : q * boundaryAngle q p θ = y := by
    rw [hθ, mul_comm q, div_mul_cancel₀ _ hq.ne']
  have hρ : zeroRadius q p θ = 0 := by
    have hz : q * zeroRadius q p θ = 0 := by
      rw [← scaledTrace_at_boundaryAngle hq p hp θ, heq]
      exact hy
    exact (mul_eq_zero.mp hz).resolve_left hq.ne'
  have hw : boundaryPoint q p θ = site θ := by
    simp only [boundaryPoint, BoundaryRadial.point, hρ, neg_zero, Real.exp_zero, ofReal_one, one_mul]
  rw [← heq, variationTrace_at_boundaryAngle, hw]
  exact sourcePotential_re_site n (diskFunction p) θ
theorem Signs.welded_variationTrace_eq_cos {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {p : Shape ι} {i : ι} {L R c : ℝ} (H : Signs n p i L R c)
    (hn : 0 < n) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i)) {y : ℝ} :
    let q := (n : ℝ)
    let B := fun t => q * boundaryAngle q p t
    let v := variationTrace n hn p hp
    y ∈ Ioo (B L) (B R) →
      weldedTraceOperator q v (seamVariationTrace n hn p hp L R) y = 2 * Real.cos y := by
  dsimp only
  intro hy
  let q := (n : ℝ)
  let hq : 0 < q := Nat.cast_pos.mpr hn
  rw [← image_scaledBoundaryAngle_Ioo hq p hp L R] at hy
  obtain ⟨θ, hθ, rfl⟩ := hy
  obtain ⟨hPos, hL, hR⟩ := H.radii hn.ne' hp
  obtain ⟨hcrit, hregular⟩ := phase_nonzero_in_cap hn.ne' p hMax hp hSite hPos
  obtain ⟨hsector, hpole, hsole⟩ := H.closed_cap_geometry hn.ne' hp hSite
  exact weldedTraceOperator_variationTrace_eq_cos n hn p hp i hMax H.width hPos hL hR
    ⟨H.left_lt, H.right_lt⟩ H.center hθ H.left_free H.right_free H.left_neg H.right_neg
    hcrit (H.bijective hn hMax hp hSite) hsector hpole hsole (hregular θ hθ)
end Krzyz.Proofs.ActualSourceCapChart
end Replay_ActualCapVariationOperator
noncomputable section Replay_BoundaryCapVariationPeriodization
namespace Krzyz.Proofs.BoundaryCapVariationPeriodization
open Set MeasureTheory Complex AtomMotion BoundaryClosed BoundaryTrace BoundaryCapMap
  BoundaryVariation BoundaryCapSupportPeriodization ActualSourceCapChart
theorem hasSum_variation_of_physical_partition {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {cut : ℝ} {L R c : ι → ℝ}
    (hSigns : ∀ i, Signs n p i (L i) (R i) (c i))
    (hInside : ∀ i, let A := fun t => (n : ℝ) * boundaryAngle (n : ℝ) p t
      Ioo (A (L i)) (A (R i)) ⊆ Ico (A cut) (A cut+2*Real.pi*(n : ℝ)))
    (hDisj : let A := fun t => (n : ℝ) * boundaryAngle (n : ℝ) p t
      Pairwise fun i j => Disjoint (Ioo (A (L i)) (A (R i))) (Ioo (A (L j)) (A (R j))))
    (hZero : let A := fun t => (n : ℝ) * boundaryAngle (n : ℝ) p t
      ∀ t ∈ Ico (A cut) (A cut+2*Real.pi*(n : ℝ)),
        (∀ i, t ∉ Ioo (A (L i)) (A (R i))) →
        scaledTrace (Nat.cast_pos.mpr hn) p hp t = 0)
    (i : ι) {θ : ℝ} (hθ : θ ∈ Ioo (L i) (R i)) :
    let q := (n : ℝ)
    let A := fun t => q * boundaryAngle q p t
    let y := A θ
    let v := variationTrace n hn p hp
    let g := shiftedCut (2*Real.pi*q) v (A ∘ L) (A ∘ R)
    HasSum (fun j : ι × ℤ => (2*Real.pi)⁻¹ * ∫ s : ℝ, symmetricDeficit (g j) y s / s^2)
      ((2*Real.pi*q^2)⁻¹ * (∫ s in Ioc (-(Real.pi*q)) (Real.pi*q),
        symmetricDeficit v y s / normSq (site (s/q)-1))) ∧
    Summable (fun j : ι × ℤ => ∫ s : ℝ, ‖symmetricDeficit (g j) y s / s^2‖) := by
  dsimp only
  let q := (n : ℝ)
  let A := fun t => q * boundaryAngle q p t
  have hq : 0 < q := Nat.cast_pos.mpr hn
  let v := variationTrace n hn p hp
  have hv := continuous_variationTrace n hn p hp
  have hvT := periodic_variationTrace n hn p hp
  have hT : 0 < 2*Real.pi*q := by positivity
  obtain ⟨M,hM⟩ := (hvT.isBounded_of_continuous hT.ne' hv).exists_norm_le
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_range_self (0 : ℝ)))
  have hV (t : ℝ) : |v t| ≤ M := hM _ (mem_range_self t)
  have hMono : StrictMono A := fun _ _ ht =>
    mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp ht) hq
  have hPos := ((hSigns i).radii hn.ne' hp).1
  obtain ⟨hCrit,hReg⟩ := phase_nonzero_in_cap hn.ne' p hMax hp hSite hPos
  have hC := contDiffAt_variationTrace_open_seam n hn p hp (hSigns i).width
    hPos hθ hCrit ((hSigns i).bijective hn hMax hp hSite) (hReg θ hθ)
  obtain ⟨r,B,hr,hB,hQuad⟩ := exists_local_symmetric_quadratic_of_contDiffAt hC
  have hy : A θ ∈ Ioo (A (L i)) (A (R i)) := ⟨hMono hθ.1,hMono hθ.2⟩
  exact hasSum_periodized_cuts hq hB hMn hv.measurable hvT hV hInside hDisj
    (fun t ht hOut => variationTrace_eq_zero_of_scaledTrace_eq_zero n hn p hp (hZero t ht hOut))
    (Or.inl ⟨(i,0),by simpa using hy⟩) hr hQuad
theorem Signs.variationTrace_zero_at_endpoints {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} (hn : 0 < n) {p : Shape ι} (hp : ∀ i, 0 < p.2 i)
    {i : ι} {L R c : ℝ} (H : Signs n p i L R c) :
    variationTrace n hn p hp ((n : ℝ) * boundaryAngle (n : ℝ) p L) = 0 ∧
    variationTrace n hn p hp ((n : ℝ) * boundaryAngle (n : ℝ) p R) = 0 := by
  obtain ⟨_,hL,hR⟩ := H.radii hn.ne' hp
  constructor
  · apply variationTrace_eq_zero_of_scaledTrace_eq_zero n hn p hp
    rw [scaledTrace_at_boundaryAngle,hL,mul_zero]
  · apply variationTrace_eq_zero_of_scaledTrace_eq_zero n hn p hp
    rw [scaledTrace_at_boundaryAngle,hR,mul_zero]
end Krzyz.Proofs.BoundaryCapVariationPeriodization
end Replay_BoundaryCapVariationPeriodization
noncomputable section Replay_BoundaryPeriodizedWeld
namespace Krzyz.Proofs.BoundaryPeriodizedWeld
open Complex Set MeasureTheory AtomMotion BoundaryCapMap
  BoundaryCapSupportPeriodization BoundaryCapVariationPeriodization
  BoundaryVariation BoundaryClosed BoundaryTrace
theorem two_lineTraceOperator_eq_forcing_sub_exterior {ι : Type*}
    {q y J : ℝ} {v : ℝ → ℝ} {g : ι → ℝ → ℝ} (j₀ : ι)
    (hPeriodized : HasSum (fun j => lineTraceOperator (g j) y)
      ((2*Real.pi*q^2)⁻¹ * (∫ s in Ioc (-(Real.pi*q)) (Real.pi*q),
        symmetricDeficit v y s / normSq (site (s/q)-1))))
    (hWelded : weldedTraceOperator q v (g j₀) y = J) :
    2*lineTraceOperator (g j₀) y =
      J - ∑' j : {j : ι // j ≠ j₀}, lineTraceOperator (g j) y := by
  classical
  have hSplit := hPeriodized.summable.sum_add_tsum_subtype_compl ({j₀} : Finset ι)
  simp only [Finset.sum_singleton] at hSplit
  rw [hPeriodized.tsum_eq] at hSplit
  let e : {j // j ∉ ({j₀} : Finset ι)} ≃ {j // j ≠ j₀} :=
    Equiv.subtypeEquivRight (fun j => by simp)
  have hTsum : (∑' j : {j // j ∉ ({j₀} : Finset ι)}, lineTraceOperator (g j) y) =
      ∑' j : {j // j ≠ j₀}, lineTraceOperator (g j) y :=
    e.tsum_eq (fun j => lineTraceOperator (g j) y)
  rw [hTsum] at hSplit
  change ((2*Real.pi*q^2)⁻¹ * (∫ s in Ioc (-(Real.pi*q)) (Real.pi*q),
    symmetricDeficit v y s / normSq (site (s/q)-1))) + lineTraceOperator (g j₀) y = J at hWelded
  linarith only [hSplit,hWelded]
theorem two_variation_line_eq_cos_sub_exterior {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {cut : ℝ} {L R c : ι → ℝ}
    (hSigns : ∀ i, ActualSourceCapChart.Signs n p i (L i) (R i) (c i))
    (hInside : ∀ i, let A := fun t => (n : ℝ) * boundaryAngle (n : ℝ) p t
      Ioo (A (L i)) (A (R i)) ⊆ Ico (A cut) (A cut+2*Real.pi*(n : ℝ)))
    (hDisj : let A := fun t => (n : ℝ) * boundaryAngle (n : ℝ) p t
      Pairwise fun i j => Disjoint (Ioo (A (L i)) (A (R i))) (Ioo (A (L j)) (A (R j))))
    (hZero : let A := fun t => (n : ℝ) * boundaryAngle (n : ℝ) p t
      ∀ t ∈ Ico (A cut) (A cut+2*Real.pi*(n : ℝ)),
        (∀ i, t ∉ Ioo (A (L i)) (A (R i))) →
        scaledTrace (Nat.cast_pos.mpr hn) p hp t = 0)
    (i : ι) {θ : ℝ} (hθ : θ ∈ Ioo (L i) (R i)) :
    let q := (n : ℝ)
    let A := fun t => q * boundaryAngle q p t
    let y := A θ
    let g := shiftedCut (2*Real.pi*q) (variationTrace n hn p hp) (A ∘ L) (A ∘ R)
    2*lineTraceOperator (seamVariationTrace n hn p hp (L i) (R i)) y =
      2*Real.cos y - ∑' j : {j : ι × ℤ // j ≠ (i,0)}, lineTraceOperator (g j) y := by
  dsimp only
  let q := (n : ℝ)
  let A := fun t => q * boundaryAngle q p t
  let v := variationTrace n hn p hp
  let g := shiftedCut (2*Real.pi*q) v (A ∘ L) (A ∘ R)
  let y := A θ
  have hq : 0 < q := Nat.cast_pos.mpr hn
  have hV (i : ι) := Signs.variationTrace_zero_at_endpoints hn hp (hSigns i)
  have hCut : g (i,0) = seamVariationTrace n hn p hp (L i) (R i) := by
    funext t
    have h := shiftedCut_eq_closed_of_endpoints_zero
      (T := 2*Real.pi*q) (u := v) (L := A ∘ L) (R := A ∘ R)
      (fun j => (hV j).1) (fun j => (hV j).2) (i,0) t
    simpa [g,A,v,seamVariationTrace] using h
  have hy : y ∈ Ioo (A (L i)) (A (R i)) :=
    ⟨mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp hθ.1) hq,
      mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp hθ.2) hq⟩
  have hWeld := (hSigns i).welded_variationTrace_eq_cos hn hMax hp hSite hy
  rw [← hCut] at hWeld
  have hPer := (hasSum_variation_of_physical_partition n hn p hMax hp hSite
    hSigns hInside hDisj hZero i hθ).1
  change 2*lineTraceOperator (seamVariationTrace n hn p hp (L i) (R i)) y =
    2*Real.cos y - ∑' j : {j : ι × ℤ // j ≠ (i,0)}, lineTraceOperator (g j) y
  rw [← hCut]
  exact two_lineTraceOperator_eq_forcing_sub_exterior (i,0) hPer hWeld
end Krzyz.Proofs.BoundaryPeriodizedWeld
end Replay_BoundaryPeriodizedWeld
noncomputable section Replay_BoundaryRadialInteraction
namespace Krzyz.Proofs.BoundaryRadialInteraction
open Complex Set Filter MeasureTheory AtomMotion BoundaryCapMap BoundaryPeriodizedWeld
  BoundaryCapSupportPeriodization BoundaryClosed BoundaryTrace
  BoundaryExteriorLineTrace
open scoped Topology
theorem lineTraceOperator_nonpos_of_nonneg_of_zero {u : ℝ → ℝ} {y : ℝ}
    (hu : ∀ t, 0 ≤ u t) (hy : u y = 0) : lineTraceOperator u y ≤ 0 := by
  unfold lineTraceOperator
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply integral_nonpos
  intro s
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg s)
  simp only [symmetricDeficit,hy,mul_zero,zero_sub]
  linarith only [hu (y+s),hu (y-s)]
theorem weldedTraceOperator_nonpos_of_nonneg_of_zero {q y : ℝ} {u w : ℝ → ℝ}
    (hu : ∀ t, 0 ≤ u t) (hw : ∀ t, 0 ≤ w t) (hy : u y = 0) (hwy : w y = 0) :
    weldedTraceOperator q u w y ≤ 0 := by
  have hp : (∫ s in Ioc (-(Real.pi*q)) (Real.pi*q),
      symmetricDeficit u y s / normSq (site (s/q)-1)) ≤ 0 := by
    apply integral_nonpos
    intro s
    apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
    simp only [symmetricDeficit,hy,mul_zero,zero_sub]
    linarith only [hu (y+s),hu (y-s)]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp)
    (lineTraceOperator_nonpos_of_nonneg_of_zero hw hwy)
theorem radial_coupling_and_positive {ι : Type*} {q y : ℝ}
    {u : ℝ → ℝ} {g : ι → ℝ → ℝ} (j₀ : ι)
    (hPer : HasSum (fun j => lineTraceOperator (g j) y)
      ((2*Real.pi*q^2)⁻¹ * (∫ s in Ioc (-(Real.pi*q)) (Real.pi*q),
        symmetricDeficit u y s / normSq (site (s/q)-1))))
    (hWeld : weldedTraceOperator q u (g j₀) y = 1)
    (hNonneg : ∀ j t, 0 ≤ g j t) (hOther : ∀ j, j ≠ j₀ → g j y = 0) :
    (2*lineTraceOperator (g j₀) y =
      1 - ∑' j : {j : ι // j ≠ j₀}, lineTraceOperator (g j) y) ∧
      0 < lineTraceOperator (g j₀) y := by
  have h := two_lineTraceOperator_eq_forcing_sub_exterior j₀ hPer hWeld
  have hsum : (∑' j : {j : ι // j ≠ j₀}, lineTraceOperator (g j) y) ≤ 0 :=
    tsum_nonpos fun j => lineTraceOperator_nonpos_of_nonneg_of_zero
      (hNonneg j) (hOther j j.property)
  exact ⟨h,by linarith only [h,hsum]⟩
theorem one_sub_weldedTraceOperator_nonneg_of_other_lift {q y : ℝ}
    {u own other : ℝ → ℝ}
    (hWeld : weldedTraceOperator q u own y = 1)
    (hOwn : 0 ≤ lineTraceOperator own y)
    (hOther : ∀ t, 0 ≤ other t) (hZero : other y = 0) :
    0 ≤ 1 - weldedTraceOperator q u other y := by
  have h := lineTraceOperator_nonpos_of_nonneg_of_zero hOther hZero
  unfold lineTraceOperator at hOwn h
  unfold weldedTraceOperator at hWeld ⊢
  linarith only [hWeld,hOwn,h]
theorem one_sub_weldedTraceOperator_nonneg_of_contact {q y : ℝ} {u w : ℝ → ℝ}
    (hu : ∀ t, 0 ≤ u t) (hw : ∀ t, 0 ≤ w t)
    (hy : u y = 0) (hwy : w y = 0) :
    0 ≤ 1 - weldedTraceOperator q u w y := by
  have h := weldedTraceOperator_nonpos_of_nonneg_of_zero (q := q) hu hw hy hwy
  linarith only [h]
end Krzyz.Proofs.BoundaryRadialInteraction
end Replay_BoundaryRadialInteraction
noncomputable section Replay_ActualRadialInteraction
namespace Krzyz.Proofs.ActualRadialInteraction
open Complex Set MeasureTheory AtomMotion BoundaryCapMap BoundaryClosed BoundaryTrace
  BoundaryCapSupportPeriodization BoundaryRadialInteraction
theorem actual_radial_interaction_of_partition {ι : Type*} [Fintype ι] [Nonempty ι]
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
        scaledTrace (Nat.cast_pos.mpr hn) p hp t = 0) :
    let q := (n : ℝ)
    let T := 2*Real.pi*q
    let A := fun t => q*boundaryAngle q p t
    let u := scaledTrace (Nat.cast_pos.mpr hn) p hp
    let g := shiftedCut T u (A ∘ L) (A ∘ R)
    (∀ (j : ι × ℤ) y, y+j.2*T ∈ Ioo (A (L j.1)) (A (R j.1)) →
      weldedTraceOperator q u (g j) y = 1 ∧ 0 < lineTraceOperator (g j) y) ∧
    (∀ i y, 0 ≤ 1 - weldedTraceOperator q u (g (i,0)) y) := by
  dsimp only
  classical
  let q := (n : ℝ)
  let T := 2*Real.pi*q
  let A := fun t => q*boundaryAngle q p t
  have hq : 0 < q := Nat.cast_pos.mpr hn
  have hT : 0 < T := by dsimp [T]; positivity
  let u := scaledTrace hq p hp
  let g := shiftedCut T u (A ∘ L) (A ∘ R)
  have huT : Function.Periodic u T := periodic_scaledTrace hq p hp
  have hu (t : ℝ) : 0 ≤ u t := logTrace_nonneg hq p hp (t/q)
  have hg (j : ι × ℤ) (t : ℝ) : 0 ≤ g j t := by
    unfold g shiftedCut
    split
    · exact hu _
    · exact le_rfl
  have hEnd (i : ι) : u (A (L i)) = 0 ∧ u (A (R i)) = 0 := by
    obtain ⟨_,hL,hR⟩ := (hSigns i).radii hn.ne' hp
    constructor
    · change scaledTrace hq p hp (q*boundaryAngle q p (L i)) = 0
      rw [scaledTrace_at_boundaryAngle,hL,mul_zero]
    · change scaledTrace hq p hp (q*boundaryAngle q p (R i)) = 0
      rw [scaledTrace_at_boundaryAngle,hR,mul_zero]
  have hCut (i : ι) : g (i,0) = fun y => if y ∈ Icc (A (L i)) (A (R i)) then u y else 0 := by
    funext y
    have h := shiftedCut_eq_closed_of_endpoints_zero (T := T) (u := u)
      (L := A ∘ L) (R := A ∘ R) (fun i => (hEnd i).1) (fun i => (hEnd i).2) (i,0) y
    simpa [g] using h
  have hOther {j : ι × ℤ} {y : ℝ}
      (hy : y+j.2*T ∈ Ioo (A (L j.1)) (A (R j.1)))
      (k : ι × ℤ) (hk : k ≠ j) : g k y = 0 := by
    apply if_neg
    intro h
    exact hk (shifted_membership_unique hT hInside hDisj h hy)
  have hBase (i : ι) (y : ℝ) (hy : y ∈ Ioo (A (L i)) (A (R i))) :
      weldedTraceOperator q u (g (i,0)) y = 1 ∧
      0 < lineTraceOperator (g (i,0)) y := by
    have hW := (hSigns i).welded_scaledTrace_eq_one hn hMax hp hSite hy
    rw [← hCut i] at hW
    have hy' := hy
    change y ∈ Ioo (q * boundaryAngle q p (L i)) (q * boundaryAngle q p (R i)) at hy'
    rw [← image_scaledBoundaryAngle_Ioo hq p hp (L i) (R i)] at hy'
    obtain ⟨θ,hθ,rfl⟩ := hy'
    have hPer := (hasSum_radial_of_physical_partition n hn p hMax hp hSite
      hSigns hInside hDisj hZero i hθ).1
    have hAt : A θ + ((0 : ℤ) : ℝ)*T ∈ Ioo (A (L i)) (A (R i)) := by simpa using hy
    exact ⟨hW,(radial_coupling_and_positive (i,0) hPer hW hg (hOther hAt)).2⟩
  have hWeldShift (i : ι) (k : ℤ) (y : ℝ) :
      weldedTraceOperator q u (g (i,k)) y =
        weldedTraceOperator q u (g (i,0)) (y+k*T) := by
    have hPeriod (s : ℝ) : symmetricDeficit u (y+k*T) s = symmetricDeficit u y s := by
      have hAdd : y+k*T+s = (y+s)+k*T := by ring
      have hSub : y+k*T-s = (y-s)+k*T := by ring
      simp only [symmetricDeficit,hAdd,hSub,huT.int_mul k y,
        huT.int_mul k (y+s),huT.int_mul k (y-s)]
    unfold weldedTraceOperator g
    simp_rw [hPeriod,symmetricDeficit_shiftedCut T u (A ∘ L) (A ∘ R) i k y]
  have hLineShift (i : ι) (k : ℤ) (y : ℝ) :
      lineTraceOperator (g (i,k)) y = lineTraceOperator (g (i,0)) (y+k*T) := by
    unfold lineTraceOperator g
    simp_rw [symmetricDeficit_shiftedCut T u (A ∘ L) (A ∘ R) i k y]
  have hLift (j : ι × ℤ) (y : ℝ)
      (hy : y+j.2*T ∈ Ioo (A (L j.1)) (A (R j.1))) :
      weldedTraceOperator q u (g j) y = 1 ∧ 0 < lineTraceOperator (g j) y := by
    obtain ⟨i,k⟩ := j
    rw [hWeldShift,hLineShift]
    exact hBase i (y+k*T) hy
  refine ⟨hLift,?_⟩
  intro i y
  obtain ⟨k,hk,_⟩ := existsUnique_add_zsmul_mem_Ico hT y (A cut)
  have hWin : y+k*T ∈ Ico (A cut) (A cut+T) := by simpa only [zsmul_eq_mul] using hk
  by_cases hCap : ∃ j, y+k*T ∈ Ioo (A (L j)) (A (R j))
  · obtain ⟨j,hj⟩ := hCap
    have h := hLift (j,k) y hj
    by_cases he : (i,0) = (j,k)
    · rw [he,h.1,sub_self]
    · exact one_sub_weldedTraceOperator_nonneg_of_other_lift h.1 h.2.le
        (hg (i,0)) (hOther hj (i,0) he)
  · have hOut (i : ι) : y+k*T ∉ Ioo (A (L i)) (A (R i)) := fun h => hCap ⟨i,h⟩
    have hy : u y = 0 := (huT.int_mul k y).symm.trans (hZero _ hWin hOut)
    have hgy : g (i,0) y = 0 := by
      change (if y+((0 : ℤ):ℝ)*T ∈ Ioo (A (L i)) (A (R i)) then u (y+((0 : ℤ):ℝ)*T) else 0) = 0
      simp [hy]
    exact one_sub_weldedTraceOperator_nonneg_of_contact hu (hg (i,0)) hy hgy
end Krzyz.Proofs.ActualRadialInteraction
end Replay_ActualRadialInteraction
noncomputable section Replay_BoundaryVariationContact
namespace Krzyz.BoundaryVariation
open Complex Filter Set MeasureTheory AtomMotion ContourAtomMotion BoundaryClosed BoundaryCapMap
open scoped Topology
theorem exists_left_inverse_at_regular_closed_source {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    {c : ℝ} {w : ℂ} (hw : w ∈ sector c) (hDom : w ∈ closedDomain (n : ℝ) p)
    (hcrit : phaseDeriv n p w ≠ 0) :
    let z₀ := coordinate c n p w
    ∃ W : ℂ → ℂ, AnalyticAt ℂ W z₀ ∧ W z₀ = w ∧
      HasDerivAt W (((n : ℂ) / w * phaseDeriv n p w)⁻¹) z₀ ∧
      ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] z₀,
        W z = closedInverse (Nat.cast_pos.mpr hn) p hp (exp (z / (n : ℂ))) := by
  dsimp only
  let q := (n : ℝ)
  let hq : 0 < q := Nat.cast_pos.mpr hn
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let F := coordinate c n p
  let E := fun z : ℂ => exp (z / (n : ℂ))
  let A := closedInverse hq p hp ∘ E
  let z₀ := F w
  let l := 𝓝[{z : ℂ | z.re < 0}] z₀
  have hw0 : w ≠ 0 := fun h => exp_ne_zero _ ((exp_rotatedLog hw).trans h)
  have haway (i : ι) : site (p.1 i) ≠ w := (closedDomain_ne_site hq p hp hDom i).symm
  have hFa := analyticAt_coordinate_off_sites n p hw haway
  have hFd := hasDerivAt_coordinate n hn p hw haway
  have hFne : deriv F w ≠ 0 := hFd.deriv.trans_ne (mul_ne_zero (div_ne_zero hnc hw0) hcrit)
  let W := hFa.hasStrictDerivAt.localInverse F _ w hFne
  have hWl : ∀ᶠ x in 𝓝 w, W (F x) = x := hFa.hasStrictDerivAt.eventually_left_inverse hFne
  have hWd := (hFa.hasStrictDerivAt.to_localInverse hFne).hasDerivAt
  have hEa : AnalyticAt ℂ E z₀ := (analyticAt_id.div_const (c := (n : ℂ))).cexp'
  have hEd : HasDerivAt E (E z₀ / (n : ℂ)) z₀ := by
    simpa only [div_eq_mul_inv, one_mul, E] using ((hasDerivAt_id' z₀).div_const (n : ℂ)).cexp
  have hEne : deriv E z₀ ≠ 0 := hEd.deriv.trans_ne (div_ne_zero (exp_ne_zero _) hnc)
  let T := hEa.hasStrictDerivAt.localInverse E _ z₀ hEne
  have hTl : ∀ᶠ z in 𝓝 z₀, T (E z) = z := hEa.hasStrictDerivAt.eventually_left_inverse hEne
  have hJ {x : ℂ} (hx : x ∈ sector c) : E (F x) = BoundaryRadial.diskMap q p x := by
    simpa only [E, F, BoundaryRadial.diskMap, q, ofReal_natCast] using exp_coordinate_div n hn p hx
  have hE₀ : E z₀ ∈ closedDisk := by
    rw [show E z₀ = BoundaryRadial.diskMap q p w from hJ hw]
    exact (bijOn_diskMap_closedDomain hq p hp).mapsTo hDom
  have hA₀ : A z₀ = w := by
    change closedInverse hq p hp (E z₀) = w
    rw [show E z₀ = BoundaryRadial.diskMap q p w from hJ hw]
    exact closedInverse_diskMap hq p hp hDom
  have hL : ∀ᶠ z in l, z.re < 0 := self_mem_nhdsWithin
  have hEinside : ∀ᶠ z in l, E z ∈ closedDisk := hL.mono fun z hz => by
    apply mem_closedDisk.mpr
    change ‖exp (z / (n : ℂ))‖ ≤ 1
    rw [norm_exp, Real.exp_le_one_iff, ← ofReal_natCast, Complex.div_ofReal_re]
    exact (div_neg_of_neg_of_pos hz hq).le
  have hEt : Tendsto E l (𝓝[closedDisk] E z₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hEa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hEinside⟩
  have hAt : Tendsto A l (𝓝 w) := by
    rw [← hA₀]
    exact (continuousOn_closedInverse hq p hp (E z₀) hE₀).tendsto.comp hEt
  have hFAt : Tendsto (F ∘ A) l (𝓝 z₀) := hFa.continuousAt.tendsto.comp hAt
  refine ⟨W, hFa.analyticAt_localInverse hFne, hWl.self_of_nhds,
    hWd.congr_deriv (congrArg Inv.inv hFd.deriv), ?_⟩
  filter_upwards [hAt.eventually hWl, hAt.eventually ((isOpen_sector c).mem_nhds hw),
    hFAt.eventually hTl, hTl.filter_mono nhdsWithin_le_nhds, hEinside] with z hzF hzS hzT hzT' hzDisk
  have he : E (F (A z)) = E z := (hJ hzS).trans (closedInverse_spec hq p hp hzDisk).2
  have he' := congrArg T he
  change T (E (F (A z))) = T (E z) at he'
  rw [show T (E (F (A z))) = F (A z) from hzT, hzT'] at he'
  change W z = A z
  simpa only [he'] using hzF
theorem leftVariationPoisson_normal_at_contact {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p)) (θ : ℝ)
    (hzero : zeroRadius (n : ℝ) p θ = 0) (hcrit : phaseDeriv n p (site θ) ≠ 0) :
    let y := (n : ℝ) * boundaryAngle (n : ℝ) p θ
    let z := (y : ℂ) * I
    let P := fun X : ℝ => if X = 0 then 0 else periodicVariationPoisson n hn p hp (z + (X : ℂ))
    HasDerivWithinAt P (2 * Real.cos y - (StationaryPhasePolynomial.variation n p (site θ)).re) (Iio 0) 0 := by
  dsimp only
  let q := (n : ℝ)
  let hq : 0 < q := Nat.cast_pos.mpr hn
  let y := q * boundaryAngle q p θ
  let z := (y : ℂ) * I
  let w := site θ
  let S := sourcePotential n (diskFunction p)
  let D := (StationaryPhasePolynomial.variation n p w).re
  have hwB : boundaryPoint q p θ = w := by
    change (Real.exp (-zeroRadius q p θ) : ℂ) * site θ = site θ
    rw [show zeroRadius q p θ = 0 from hzero, neg_zero, Real.exp_zero, ofReal_one, one_mul]
  have hwDom : w ∈ closedDomain q p := Or.inr ⟨θ, hwB⟩
  have hway (i : ι) : site (p.1 i) ≠ w := (closedDomain_ne_site hq p hp hwDom i).symm
  have hwidth : θ + Real.pi / 2 - (θ - Real.pi / 2) < 2 * Real.pi := by linarith only [Real.pi_pos]
  have hθ : θ ∈ Icc (θ - Real.pi / 2) (θ + Real.pi / 2) :=
    ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
  have hCenter : (θ - Real.pi / 2 + (θ + Real.pi / 2)) / 2 = θ := by ring
  have hw : w ∈ sector θ := by
    simpa only [w, site, ofReal_zero, zero_add, hCenter] using
      (sector_and_rotatedLog_of_angle (x := 0) hwidth hθ.1 hθ.2).1
  have hCoord : coordinate θ n p w = z := by
    have he := coordinate_inner_arc_eq_imaginary n hn p hp hwidth hθ
    rw [hwB, hCenter] at he
    exact he
  obtain ⟨W, _, hW₀, hWd, hWL⟩ := exists_left_inverse_at_regular_closed_source n hn p hp hw hwDom hcrit
  rw [hCoord] at hW₀ hWd hWL
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hDz := hasDerivAt_potential_inverse hn.ne' p hMax hp hw0 hway hcrit hW₀ hWd
  have hRaw : HasDerivAt (fun X : ℝ => (S (W (z + (X : ℂ)))).re) (-D) 0 := by
    exact (hasDerivAt_re_horizontal hDz).congr_deriv (Complex.neg_re _)
  have hbg := (hasDerivAt_cosine_background y).hasDerivWithinAt (s := Iio (0 : ℝ))
  have hDiff := (hRaw.hasDerivWithinAt (s := Iio (0 : ℝ))).fun_sub hbg
  apply (hDiff.congr_deriv (show -D - (-2 * Real.cos y) = 2 * Real.cos y - D by ring)).congr_of_eventuallyEq
  · let hX := fun X : ℝ => z + (X : ℂ)
    have hXre (X : ℝ) : (hX X).re = X := by simp [hX, z]
    have hXim (X : ℝ) : (hX X).im = y := by simp [hX, z]
    have hcont : ContinuousAt hX 0 := by dsimp only [hX]; fun_prop
    have hT : Tendsto hX (𝓝[Iio (0 : ℝ)] 0) (𝓝[{z : ℂ | z.re < 0}] z) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hh : Tendsto hX (𝓝[Iio (0 : ℝ)] 0) (𝓝 (hX 0)) :=
          hcont.tendsto.mono_left nhdsWithin_le_nhds
        simpa only [hX, ofReal_zero, add_zero] using hh
      · have hh : ∀ᶠ X : ℝ in 𝓝[Iio (0 : ℝ)] 0, X < 0 := self_mem_nhdsWithin
        exact hh.mono fun X hX' => by change (hX X).re < 0; rwa [hXre]
    have hneg : ∀ᶠ X : ℝ in 𝓝[Iio (0 : ℝ)] 0, X < 0 := self_mem_nhdsWithin
    filter_upwards [hT.eventually hWL, hneg] with X hMatch hNeg
    have hNeg' : (hX X).re < 0 := by rwa [hXre]
    have hP := left_variation_eq_periodicPoisson n hn p hp hNeg'
    rw [hXre, hXim, ← hMatch] at hP
    simp only [if_neg hNeg.ne]
    change periodicVariationPoisson n hn p hp (hX X) =
      (S (W (hX X))).re - (Real.exp (-X) - Real.exp X) * Real.cos y
    change (S (W (hX X))).re = periodicVariationPoisson n hn p hp (hX X) +
      (Real.exp (-X) - Real.exp X) * Real.cos y at hP
    linarith only [hP]
  · simp only [if_true, ofReal_zero, add_zero, hW₀, S, w, sourcePotential_re_site,
      neg_zero, sub_self, zero_mul]
theorem contactVariation_residual_eq_source {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p)) (θ : ℝ)
    (hzero : zeroRadius (n : ℝ) p θ = 0) (hcrit : phaseDeriv n p (site θ) ≠ 0)
    (hLocal : variationTrace n hn p hp =ᶠ[𝓝 ((n : ℝ) * boundaryAngle (n : ℝ) p θ)] (fun _ => 0)) :
    let y := (n : ℝ) * boundaryAngle (n : ℝ) p θ
    2 * Real.cos y - weldedTraceOperator (n : ℝ) (variationTrace n hn p hp) (fun _ => 0) y =
      (StationaryPhasePolynomial.variation n p (site θ)).re := by
  dsimp only
  let q := (n : ℝ)
  let hq : 0 < q := Nat.cast_pos.mpr hn
  let y := q * boundaryAngle q p θ
  let z := (y : ℂ) * I
  let g := variationTrace n hn p hp
  let left := fun X : ℝ => if X = 0 then 0 else periodicVariationPoisson n hn p hp (z + (X : ℂ))
  let D := (StationaryPhasePolynomial.variation n p (site θ)).re
  have hg := continuous_variationTrace n hn p hp
  have hper := periodic_variationTrace n hn p hp
  have hAt : g y = 0 := hLocal.eq_of_nhds
  have hC : ContDiffAt ℝ 2 g y := contDiffAt_const.congr_of_eventuallyEq hLocal
  obtain ⟨ε, B, hε, hB, hquad⟩ := exists_local_symmetric_quadratic_of_contDiffAt hC
  have hT : 2 * Real.pi * q ≠ 0 := (mul_pos Real.two_pi_pos hq).ne'
  obtain ⟨M, hM⟩ := (hper.isBounded_of_continuous hT hg).exists_norm_le
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_range_self y))
  have hgM (t : ℝ) : ‖g t‖ ≤ M := hM _ (mem_range_self t)
  have hInt : Integrable (fun s : ℝ => symmetricDeficit g y s / s ^ 2) :=
    integrable_line_dividedDifference (measurable_symmetricDeficit hg.measurable y) hε hB
      (by positivity : 0 ≤ 4 * M) hquad (abs_symmetricDeficit_le hgM y)
  have hLeft : HasDerivWithinAt left (2 * Real.cos y - D) (Iio 0) 0 :=
    leftVariationPoisson_normal_at_contact n hn p hp hMax θ hzero hcrit
  have hRight : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Ioi 0) 0 := hasDerivWithinAt_const _ _ _
  have hJump : derivWithin left (Iio 0) 0 - derivWithin (fun _ : ℝ => (0 : ℝ)) (Ioi 0) 0 =
      2 * Real.cos y - D := by
    rw [hLeft.derivWithin (uniqueDiffWithinAt_Iio 0), hRight.derivWithin (uniqueDiffWithinAt_Ioi 0), sub_zero]
  have hOp : weldedTraceOperator q g (fun _ => 0) y = 2 * Real.cos y - D := by
    have hLeft₀ : left 0 = g y := by
      change (if (0 : ℝ) = 0 then 0 else periodicVariationPoisson n hn p hp (z + ((0 : ℝ) : ℂ))) = g y
      rw [if_pos rfl]
      exact hAt.symm
    apply weldedTraceOperator_eq_of_deriv_match hq (left := left) (right := fun _ => 0) (M := 0)
      hg hper measurable_const (fun _ => by simp) hLeft₀ rfl _ _ hInt _ hJump
    · intro X hX
      simp only [left, if_neg hX.ne, periodicVariationPoisson, z, q, Complex.ofReal_natCast]
    · intro X _
      simp
    · simp [symmetricDeficit]
  change 2 * Real.cos y - weldedTraceOperator q g (fun _ => 0) y = D
  rw [hOp]
  ring
theorem contactVariation_residual_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p)) (θ : ℝ)
    (hzero : zeroRadius (n : ℝ) p θ = 0) (hcrit : phaseDeriv n p (site θ) ≠ 0)
    (hLocal : variationTrace n hn p hp =ᶠ[𝓝 ((n : ℝ) * boundaryAngle (n : ℝ) p θ)] (fun _ => 0)) :
    let y := (n : ℝ) * boundaryAngle (n : ℝ) p θ
    0 < 2 * Real.cos y - weldedTraceOperator (n : ℝ) (variationTrace n hn p hp) (fun _ => 0) y := by
  dsimp only
  rw [contactVariation_residual_eq_source n hn p hp hMax θ hzero hcrit hLocal]
  refine variation_re_pos_off_atoms hn p hMax hp (norm_site θ) ?_
  intro i he
  exact (zeroRadius_pos_at_atom (Nat.cast_pos.mpr hn) p hp θ i he.symm).ne' hzero
theorem zeroRadius_and_eventually_variationTrace_zero_of_positive_phase {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    (θ : ℝ) (hAway : ∀ i, site (p.1 i) ≠ site θ) (hPhase : 0 < (phaseDeriv n p (site θ)).re) :
    let y := (n : ℝ) * boundaryAngle (n : ℝ) p θ
    zeroRadius (n : ℝ) p θ = 0 ∧ variationTrace n hn p hp =ᶠ[𝓝 y] (fun _ => 0) := by
  dsimp only
  let q := (n : ℝ)
  let hq : 0 < q := Nat.cast_pos.mpr hn
  let B := fun t => q * boundaryAngle q p t
  have hsite : Continuous site := by unfold site; fun_prop
  have hEaway : ∀ᶠ t : ℝ in 𝓝 θ, ∀ j, site (p.1 j) ≠ site t := by
    apply eventually_all.mpr
    intro j
    exact (hsite.continuousAt.eventually_ne (hAway j).symm).mono fun _ ht => ht.symm
  have hD : ContinuousAt (fun t => (phaseDeriv n p (site t)).re) θ :=
    Complex.continuous_re.continuousAt.comp
      ((MixedContourPhaseZeros.analyticAt_phaseDeriv_off_atoms n p hAway).continuousAt.comp hsite.continuousAt)
  have hEpos : ∀ᶠ t : ℝ in 𝓝 θ, 0 < (phaseDeriv n p (site t)).re :=
    continuousAt_const.eventually_lt hD hPhase
  have hRadius (t : ℝ) (ht : ∀ i, site (p.1 i) ≠ site t)
      (hpos : 0 < (phaseDeriv n p (site t)).re) : zeroRadius q p t = 0 := by
    have h := (BoundaryTrace.scaledTrace_zero_iff_phaseDeriv_nonneg hn p hp t (fun i => (ht i).symm)).mpr hpos.le
    rw [BoundaryTrace.scaledTrace_at_boundaryAngle] at h
    exact (mul_eq_zero.mp h).resolve_left hq.ne'
  refine ⟨hRadius θ hAway hPhase, ?_⟩
  have hSrc : ∀ᶠ t : ℝ in 𝓝 θ, variationTrace n hn p hp (B t) = 0 := by
    filter_upwards [hEaway, hEpos] with t ht hpos
    have hρ := hRadius t ht hpos
    change variationTrace n hn p hp ((n : ℝ) * boundaryAngle (n : ℝ) p t) = 0
    rw [variationTrace_at_boundaryAngle]
    have hw : boundaryPoint q p t = site t := by
      change (Real.exp (-zeroRadius q p t) : ℂ) * site t = site t
      rw [hρ, neg_zero, Real.exp_zero, ofReal_one, one_mul]
    rw [show boundaryPoint (n : ℝ) p t = site t from hw]
    exact sourcePotential_re_site n (diskFunction p) t
  obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hSrc
  let a := θ - ε
  let b := θ + ε
  have hMono : StrictMono B := fun _ _ h => mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp h) hq
  have hNear : Ioo (B a) (B b) ∈ 𝓝 (B θ) :=
    isOpen_Ioo.mem_nhds ⟨hMono (sub_lt_self _ hε), hMono (lt_add_of_pos_right _ hε)⟩
  filter_upwards [hNear] with y hy
  rw [← BoundaryTrace.image_scaledBoundaryAngle_Ioo hq p hp a b] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  apply hBall
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  change θ - ε < t ∧ t < θ + ε at ht
  constructor <;> linarith only [ht.1, ht.2]
end Krzyz.BoundaryVariation
end Replay_BoundaryVariationContact
noncomputable section Replay_ReferenceCapTraces
open scoped Real Topology
namespace Krzyz.Proofs.ReferenceCapTraces
open Complex Set Filter AtomMotion ContourAtomMotion BoundaryClosed BoundaryCapMap
  BoundaryCoefficient BoundaryTrace BoundaryVariation ReferenceProfile
theorem reference_mass_pos : ∀ i : Fin 1, 0 < oneRootGrid.2 i := fun _ => zero_lt_one
theorem oneRootGrid_scaledTrace_natCast_one :
    scaledTrace (Nat.cast_pos.mpr Nat.one_pos) oneRootGrid reference_mass_pos =
      scaledTrace (q := 1) zero_lt_one oneRootGrid reference_mass_pos := by
  have compat (q : ℝ) (hq : 0 < q) (h : q = 1) :
      scaledTrace hq oneRootGrid reference_mass_pos =
        scaledTrace (q := 1) zero_lt_one oneRootGrid reference_mass_pos := by
    subst q
    rfl
  exact compat (1 : ℕ) (Nat.cast_pos.mpr Nat.one_pos) Nat.cast_one
theorem reference_distinct : Function.Injective (fun i : Fin 1 => site (oneRootGrid.1 i)) :=
  fun _ _ _ => Subsingleton.elim _ _
theorem reference_site_pi : site π = (-1 : ℂ) := Complex.exp_pi_mul_I
theorem reference_exponent (z : ℂ) :
    AtomMotion.exponent oneRootGrid z = (1 - z) / (1 + z) := by
  rw [AtomMotion.exponent, Fin.sum_univ_one]
  change (1 : ℂ) * ((site π + z) / (site π - z)) = _
  rw [reference_site_pi, one_mul, show (-1 : ℂ) + z = -(1 - z) by ring,
    show (-1 : ℂ) - z = -(1 + z) by ring, neg_div_neg_eq]
theorem oneRootGrid_diskFunction_eq_model : diskFunction oneRootGrid = model 1 1 1 := by
  funext z
  simp [diskFunction, reference_exponent, model]
theorem oneRootGrid_normalizedGlobalMaximizer :
    NormalizedGlobalMaximizer 1 (diskFunction oneRootGrid) := by
  have hM : ‖coeff 1 (diskFunction oneRootGrid)‖ = bound := by
    rw [oneRootGrid_diskFunction_eq_model]
    exact norm_coeff_model Nat.one_pos (by simp) (by simp)
  refine ⟨⟨admissible_diskFunction reference_mass_pos, fun f hf => ?_⟩, ?_, ?_⟩
  · rw [hM]
    exact coeff_one_le hf
  · have h0 : diskFunction oneRootGrid 0 = (Real.exp (-1) : ℂ) := by
      rw [oneRootGrid_diskFunction_eq_model]
      simp [model, Complex.ofReal_exp]
    rw [h0, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  · rw [hM, oneRootGrid_diskFunction_eq_model, coeff_model Nat.one_pos]
    simp only [one_mul, mul_one]
    have hr : (2 : ℝ) * Real.exp (-1) = bound := by
      rw [Real.exp_neg, bound, div_eq_mul_inv]
    have hExp : Complex.exp (-1) = (Real.exp (-1) : ℂ) := by
      rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_one]
    rw [hExp]
    exact_mod_cast hr
theorem site_half_pi : site (π / 2) = I := by
  simp only [site, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
theorem site_three_half_pi : site (3 * π / 2) = -I := by
  rw [show 3 * π / 2 = π + π / 2 by ring]
  unfold site
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
    ← site, site_half_pi, neg_one_mul]
theorem reference_phase_on_circle (t : ℝ) :
    phaseDeriv 1 oneRootGrid (site t) =
      ((1 - 2 / (2 + 2 * Real.cos t) : ℝ) : ℂ) := by
  have hnorm : ‖(-1 : ℂ) - site t‖ ^ 2 = 2 + 2 * Real.cos t := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp [site, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    nlinarith only [Real.sin_sq_add_cos_sq t]
  rw [phaseDeriv_site_eq_poisson, Fin.sum_univ_one]
  simp only [oneRootGrid, reference_site_pi, hnorm, mul_one, Nat.cast_one, div_one]
theorem reference_site_away {t : ℝ} (ht : t ∈ Ico 0 (2 * π)) (hne : t ≠ π) :
    ∀ j : Fin 1, site (oneRootGrid.1 j) ≠ site t := by
  intro j he
  apply hne
  exact RealPhaseGapGeometry.site_injOn_turn 0 (by simpa only [zero_add] using ht)
    ⟨Real.pi_pos.le, by linarith only [Real.pi_pos]⟩ he.symm
theorem reference_phase_neg {t : ℝ} (ht : π / 2 < t ∧ t < 3 * π / 2)
    (hne : t ≠ π) : (phaseDeriv 1 oneRootGrid (site t)).re < 0 := by
  have hc := Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith only [ht.2])
  have hne' : site t ≠ -1 := by
    intro he
    have haway := reference_site_away
      (show t ∈ Ico 0 (2 * π) from ⟨by linarith [Real.pi_pos, ht.1], by linarith [Real.pi_pos, ht.2]⟩) hne 0
    apply haway
    exact (show site π = (-1 : ℂ) from Complex.exp_pi_mul_I).trans he.symm
  have hden : 0 < 2 + 2 * Real.cos t := by
    have hnc := Real.neg_one_le_cos t
    apply lt_of_le_of_ne (by linarith only [hnc])
    intro he
    have hre : (site t).re = -1 := by
      rw [site, Complex.exp_ofReal_mul_I_re]
      linarith only [he]
    have hi : (site t).im = 0 := by
      have hsq := normSq_eq_norm_sq (site t)
      rw [norm_site, one_pow, normSq_apply, hre] at hsq
      nlinarith only [hsq]
    exact hne' (Complex.ext (by simpa using hre) (by simpa using hi))
  rw [reference_phase_on_circle, ofReal_re, sub_lt_zero]
  exact (lt_div_iff₀ hden).mpr (by linarith only [hc])
theorem oneRootGrid_signs :
    ActualSourceCapChart.Signs 1 oneRootGrid 0 (π / 2) (3 * π / 2) π := by
  have hp := Real.pi_pos
  refine ⟨by linarith, by linarith, by linarith, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact reference_site_away ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.2.ne
  · intro t ht
    exact reference_site_away ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1.ne'
  · rw [reference_phase_on_circle, Real.cos_pi_div_two]
    norm_num
  · rw [reference_phase_on_circle, show 3 * π / 2 = π + π / 2 by ring, Real.cos_add,
      Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two]
    norm_num
  · intro t ht
    exact reference_phase_neg ⟨ht.1, by linarith [ht.2]⟩ ht.2.ne
  · intro t ht
    exact reference_phase_neg ⟨by linarith [ht.1], ht.2⟩ ht.1.ne'
theorem reference_angle_on_unit_ray {t : ℝ} (hρ : zeroRadius 1 oneRootGrid t = 0) :
    boundaryAngle 1 oneRootGrid t = t + (AtomMotion.exponent oneRootGrid (site t)).im := by
  have hparam : capParam 1 oneRootGrid (t, 1) = site t := by
    simp only [capParam, hρ, mul_zero, BoundaryRadial.point, neg_zero,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  have hWidth : t - t < 2 * π := by rw [sub_self]; positivity
  have hlog := (sector_and_rotatedLog_of_angle (x := (0 : ℝ)) hWidth le_rfl le_rfl).2
  simp only [Complex.ofReal_zero, zero_add] at hlog
  change rotatedLog ((t+t)/2) (site t) = (t : ℂ)*I at hlog
  have hIm := coordinate_im_inner_arc 1 Nat.one_pos oneRootGrid hWidth
    (show t ∈ Icc t t from ⟨le_rfl, le_rfl⟩)
  rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, hparam, Krzyz.BoundaryCapMap.coordinate, hlog] at hIm
  simpa only [Nat.cast_one, one_mul, Complex.add_im, Complex.mul_I_im, Complex.ofReal_re] using hIm.symm
theorem exponent_at_I : AtomMotion.exponent oneRootGrid I = -I := by
  rw [reference_exponent]
  apply (div_eq_iff (show 1 + I ≠ 0 by
    intro h
    have hre := congrArg Complex.re h
    norm_num [Complex.add_re] at hre)).mpr
  rw [mul_add, mul_one, neg_mul, I_mul_I, neg_neg]
  ring
theorem exponent_at_neg_I : AtomMotion.exponent oneRootGrid (-I) = I := by
  rw [reference_exponent]
  apply (div_eq_iff (show 1 + (-I) ≠ 0 by
    intro h
    have hre := congrArg Complex.re h
    norm_num [Complex.add_re, Complex.neg_re] at hre)).mpr
  rw [mul_add, mul_one, mul_neg, I_mul_I, neg_neg]
  ring
theorem oneRootGrid_physical_endpoints :
    boundaryAngle 1 oneRootGrid (π / 2) = π / 2 - 1 ∧
      boundaryAngle 1 oneRootGrid (3 * π / 2) = 3 * π / 2 + 1 := by
  obtain ⟨_, hL, hR⟩ := oneRootGrid_signs.radii (by decide : (1 : ℕ) ≠ 0) reference_mass_pos
  constructor
  · norm_num only [Nat.cast_one] at hL
    rw [reference_angle_on_unit_ray hL, site_half_pi, exponent_at_I, Complex.neg_im, I_im]
    ring
  · norm_num only [Nat.cast_one] at hR
    rw [reference_angle_on_unit_ray hR, site_three_half_pi, exponent_at_neg_I, I_im]
theorem reference_radius_eq_zero_of_cos_nonneg {t : ℝ}
    (ht : t ∈ Ico 0 (2 * π)) (hc : 0 ≤ Real.cos t) : zeroRadius 1 oneRootGrid t = 0 := by
  have hne : t ≠ π := by
    intro he
    rw [he, Real.cos_pi] at hc
    norm_num at hc
  have hp := scaledTrace_pos_iff_phaseDeriv_neg Nat.one_pos oneRootGrid reference_mass_pos t
    (fun j => (reference_site_away ht hne j).symm)
  rw [scaledTrace_at_boundaryAngle] at hp
  norm_num only [Nat.cast_one, one_mul] at hp
  apply le_antisymm _ (zeroRadius_nonneg _ _ _)
  apply le_of_not_gt
  intro hpos
  have hn := hp.mp hpos
  rw [reference_phase_on_circle, ofReal_re, sub_lt_zero] at hn
  have hd : 0 < 2 + 2 * Real.cos t := by positivity
  linarith only [(lt_div_iff₀ hd).mp hn, hc]
theorem reference_radius_zero_at_zero : zeroRadius 1 oneRootGrid 0 = 0 :=
  reference_radius_eq_zero_of_cos_nonneg ⟨le_rfl, by positivity⟩ (by simp)
theorem reference_boundaryAngle_zero : boundaryAngle 1 oneRootGrid 0 = 0 := by
  rw [reference_angle_on_unit_ray reference_radius_zero_at_zero, reference_exponent]
  simp [site]
theorem oneRootGrid_radius_pos_iff {t : ℝ} (ht : t ∈ Ico 0 (2 * π)) :
    0 < zeroRadius 1 oneRootGrid t ↔ t ∈ Ioo (π / 2) (3 * π / 2) := by
  constructor
  · intro hp
    by_contra hout
    have hc : 0 ≤ Real.cos t := by
      by_cases h : t ≤ π / 2
      · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], h⟩
      · have hge : 3 * π / 2 ≤ t := le_of_not_gt fun hr => hout ⟨lt_of_not_ge h, hr⟩
        rw [← Real.cos_sub_two_pi]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [ht.2, Real.pi_pos]⟩
    rw [reference_radius_eq_zero_of_cos_nonneg ht hc] at hp
    exact (lt_irrefl 0) hp
  · simpa only [Nat.cast_one] using
      (oneRootGrid_signs.radii (by decide : (1 : ℕ) ≠ 0) reference_mass_pos).1 t
theorem oneRootGrid_welded_traces {y : ℝ} (hy : y ∈ Ioo (π / 2 - 1) (3 * π / 2 + 1)) :
    let u := scaledTrace (q := 1) zero_lt_one oneRootGrid reference_mass_pos
    let v := variationTrace 1 Nat.one_pos oneRootGrid reference_mass_pos
    let uc := fun t : ℝ => if t ∈ Icc (π / 2 - 1) (3 * π / 2 + 1) then u t else 0
    let vc := fun t : ℝ => if t ∈ Icc (π / 2 - 1) (3 * π / 2 + 1) then v t else 0
    weldedTraceOperator 1 u uc y = 1 ∧ weldedTraceOperator 1 v vc y = 2 * Real.cos y := by
  classical
  have hU := oneRootGrid_signs.welded_scaledTrace_eq_one Nat.one_pos
    oneRootGrid_normalizedGlobalMaximizer reference_mass_pos reference_distinct (y := y)
  have hV := oneRootGrid_signs.welded_variationTrace_eq_cos Nat.one_pos
    oneRootGrid_normalizedGlobalMaximizer reference_mass_pos reference_distinct (y := y)
  have ⟨hA, hB⟩ := oneRootGrid_physical_endpoints
  dsimp only at hU hV
  rw [oneRootGrid_scaledTrace_natCast_one] at hU
  norm_num only [Nat.cast_one, one_mul] at hU hV
  rw [hA, hB] at hU hV
  dsimp only
  constructor
  · exact hU hy
  · have hCut : seamVariationTrace 1 Nat.one_pos oneRootGrid reference_mass_pos
        (π/2) (3*π/2) = fun t =>
        if t ∈ Icc (π/2-1) (3*π/2+1)
          then variationTrace 1 Nat.one_pos oneRootGrid reference_mass_pos t else 0 := by
      funext t
      unfold seamVariationTrace
      norm_num only [Nat.cast_one,one_mul,hA,hB]
    rw [← hCut]
    exact hV hy
theorem oneRootGrid_trace_support :
    let u := scaledTrace (q := 1) zero_lt_one oneRootGrid reference_mass_pos
    let v := variationTrace 1 Nat.one_pos oneRootGrid reference_mass_pos
    Function.Periodic u (2 * π) ∧ Function.Periodic v (2 * π) ∧
      ∀ y ∈ Ico 0 (2 * π),
        (0 < u y ↔ y ∈ Ioo (π / 2 - 1) (3 * π / 2 + 1)) ∧
        (y ∉ Ioo (π / 2 - 1) (3 * π / 2 + 1) → u y = 0 ∧ v y = 0) := by
  dsimp only
  have hperU := periodic_scaledTrace (q := 1) zero_lt_one oneRootGrid reference_mass_pos
  have hperV := periodic_variationTrace 1 Nat.one_pos oneRootGrid reference_mass_pos
  refine ⟨by simpa only [mul_one] using hperU,
    by simpa only [Nat.cast_one, mul_one] using hperV, ?_⟩
  intro y hy
  obtain ⟨t, ht⟩ := surjective_boundaryAngle (q := 1) zero_lt_one oneRootGrid reference_mass_pos y
  have hm := strictMono_boundaryAngle (q := 1) zero_lt_one oneRootGrid reference_mass_pos
  have hTurn : boundaryAngle 1 oneRootGrid (2 * π) = 2 * π := by
    simpa only [zero_add, reference_boundaryAngle_zero] using
      boundaryAngle_add_two_pi (q := 1) zero_lt_one oneRootGrid reference_mass_pos 0
  have ht' : t ∈ Ico 0 (2 * π) := by
    constructor
    · apply le_of_not_gt
      intro h
      have hn := hm h
      rw [ht, reference_boundaryAngle_zero] at hn
      exact hn.not_ge hy.1
    · apply lt_of_not_ge
      intro h
      have hn := hm.monotone h
      rw [ht, hTurn] at hn
      exact hy.2.not_ge hn
  have ⟨hL,hR⟩ := oneRootGrid_physical_endpoints
  have hAP : t ∈ Ioo (π / 2) (3 * π / 2) ↔ y ∈ Ioo (π / 2 - 1) (3 * π / 2 + 1) := by
    constructor
    · intro hh
      exact ⟨by simpa only [hL, ht] using hm hh.1, by simpa only [hR, ht] using hm hh.2⟩
    · intro hh
      exact ⟨hm.lt_iff_lt.mp (by simpa only [hL, ht] using hh.1),
        hm.lt_iff_lt.mp (by simpa only [hR, ht] using hh.2)⟩
  have hU := scaledTrace_at_boundaryAngle (q := 1) zero_lt_one oneRootGrid reference_mass_pos t
  rw [one_mul, one_mul, ht] at hU
  have hu : 0 < scaledTrace (q := 1) zero_lt_one oneRootGrid reference_mass_pos y ↔
      y ∈ Ioo (π / 2 - 1) (3 * π / 2 + 1) := by
    rw [hU]
    exact (oneRootGrid_radius_pos_iff ht').trans hAP
  refine ⟨hu, fun h => ?_⟩
  have hzero : scaledTrace (q := 1) zero_lt_one oneRootGrid reference_mass_pos y = 0 :=
    le_antisymm (le_of_not_gt fun hpos => h (hu.mp hpos))
      (logTrace_nonneg (q := 1) zero_lt_one oneRootGrid reference_mass_pos (y / 1))
  exact ⟨hzero, ActualSourceCapChart.variationTrace_eq_zero_of_scaledTrace_eq_zero
    1 Nat.one_pos oneRootGrid reference_mass_pos (by simpa only [Nat.cast_one] using hzero)⟩
theorem oneRootGrid_radial_period_integral :
    (∫ y : ℝ in 0..2 * π, scaledTrace (q := 1) zero_lt_one oneRootGrid reference_mass_pos y) =
      2 * π := by
  simpa [oneRootGrid] using integral_scaledTrace_mean (q := 1) zero_lt_one oneRootGrid reference_mass_pos
theorem weldedTraceOperator_period_multiple
    {u v : ℝ → ℝ} (hu : Function.Periodic u (2 * π))
    (n : ℕ) (hn : 0 < n) (y : ℝ)
    (hi : MeasureTheory.Integrable (fun s : ℝ => symmetricDeficit u y s / s ^ 2)) :
    weldedTraceOperator (n : ℝ) u v y = weldedTraceOperator 1 u v y := by
  have hd : Function.Periodic (symmetricDeficit u y) (2 * π) := by
    intro s
    unfold symmetricDeficit
    rw [show y + (s + 2 * π) = (y + s) + 2 * π by ring,
      show y - (s + 2 * π) = (y - s) - 2 * π by ring, hu (y + s), hu.sub_eq (y - s)]
  have hd₁ : Function.Periodic (symmetricDeficit u y) (2 * π * 1) := by
    simpa only [mul_one] using hd
  have hdn : Function.Periodic (symmetricDeficit u y) (2 * π * (n : ℝ)) := by
    simpa only [mul_comm (2 * π)] using hd.nat_mul n
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h₁ := BoundaryPeriodizedOperator.centered_integral_eq_periodic (q := 1) zero_lt_one hd₁ hi
  have hn' := BoundaryPeriodizedOperator.centered_integral_eq_periodic hq hdn hi
  have e := hn'.symm.trans h₁
  unfold weldedTraceOperator
  apply congrArg (fun t : ℝ => t + (2 * π)⁻¹ * ∫ s : ℝ, symmetricDeficit v y s / s ^ 2)
  have hScale (r : ℝ) : (2 * π)⁻¹ * (r ^ 2)⁻¹ = (2 * π * r ^ 2)⁻¹ := by
    rw [mul_inv_rev (2 * π) (r ^ 2), mul_comm]
  simpa only [← mul_assoc, hScale] using congrArg (fun t : ℝ => (2 * π)⁻¹ * t) e
theorem oneRootGrid_source_variation (t : ℝ) :
    (StationaryPhasePolynomial.variation 1 oneRootGrid (site t)).re =
      bound * (1 + Real.cos t) := by
  have hK : (coeff 1 (diskFunction oneRootGrid)).re = bound := by
    have hM := oneRootGrid_normalizedGlobalMaximizer
    rw [hM.2.2, Complex.ofReal_re]
    rw [oneRootGrid_diskFunction_eq_model]
    exact norm_coeff_model Nat.one_pos (by simp) (by simp)
  have h0 : coeff 0 (diskFunction oneRootGrid) = (Real.exp (-1) : ℂ) := by
    rw [oneRootGrid_diskFunction_eq_model]
    simp [coeff, model, Complex.ofReal_exp]
  have hB : 2 * Real.exp (-1) = bound := by
    rw [Real.exp_neg, bound, div_eq_mul_inv]
  have hNorm : normSq (site t) = 1 := by
    rw [normSq_eq_norm_sq, norm_site, one_pow]
  have hRe : (site t).re = Real.cos t := by
    simp [site, Complex.exp_ofReal_mul_I_re]
  rw [StationaryPhasePolynomial.variation, StationaryPhasePolynomial.sharp_lowerPart_eq_sum]
  simp only [SpatialCoefficientSplit.lowerPart, Finset.sum_range_one, Nat.sub_zero,
    pow_one, h0, Complex.conj_ofReal, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    Complex.inv_re, hNorm, div_one, hRe, hK]
  linarith only [congrArg (fun r : ℝ => r * Real.cos t) hB]
theorem oneRootGrid_contact_variation_at_parameter {s : ℝ} (hs : s ∈ Icc 0 1) :
    (StationaryPhasePolynomial.variation 1 oneRootGrid (site (2 * Real.arctan s))).re =
      bound * ReferenceProfile.contact (ReferenceProfile.contactDistance s) := by
  have hdist : contactDistance s ∈ Icc 0 contactRadius := by
    exact ⟨by simpa only [contactDistance_zero] using
      strictMonoOn_contactDistance.monotoneOn ⟨le_rfl, zero_le_one⟩ hs hs.1,
      by simpa only [contactDistance_one] using
        strictMonoOn_contactDistance.monotoneOn hs ⟨zero_le_one, le_rfl⟩ hs.2⟩
  have hParam : ReferenceProfile.contactParameter (ReferenceProfile.contactDistance s) = s :=
    ReferenceProfile.strictMonoOn_contactDistance.injOn
      (ReferenceProfile.contactParameter_mem _) hs
      (ReferenceProfile.contactParameter_eq_distance hdist)
  rw [oneRootGrid_source_variation, ReferenceProfile.contact, hParam, Real.cos_two_mul,
    Real.cos_sq_arctan]
  ring
theorem oneRootGrid_exterior_variation_at_parameter {s : ℝ} (hs : s ∈ Ioc 0 1) :
    (StationaryPhasePolynomial.variation 1 oneRootGrid (site (π - 2 * Real.arctan s))).re =
      bound * ReferenceProfile.exterior (ReferenceProfile.exteriorDistance s) := by
  have hdist : capRadius ≤ exteriorDistance s := by
    simpa only [exteriorDistance_one] using
      strictAntiOn_exteriorDistance.antitoneOn hs ⟨zero_lt_one, le_rfl⟩ hs.2
  have hParam : ReferenceProfile.exteriorParameter (ReferenceProfile.exteriorDistance s) = s :=
    ReferenceProfile.strictAntiOn_exteriorDistance.injOn
      (ReferenceProfile.exteriorParameter_mem _) hs
      (ReferenceProfile.exteriorParameter_eq_distance hdist)
  rw [oneRootGrid_source_variation, ReferenceProfile.exterior, hParam, Real.cos_pi_sub,
    Real.cos_two_mul, Real.cos_sq_arctan]
  have hne : 1 + s ^ 2 ≠ 0 := by positivity
  field_simp [hne]
  ring
theorem oneRootGrid_exterior_line_reference_load {y : ℝ}
    (hy : y ∉ Icc (π / 2 - 1) (3 * π / 2 + 1)) :
    ∃ t ∈ Ioo (π / 2) π ∪ Ioo π (3 * π / 2),
      coordinate ((π / 2 + 3 * π / 2) / 2) 1 oneRootGrid (site t) = (y : ℂ)*I ∧
      lineTraceOperator (seamVariationTrace 1 Nat.one_pos oneRootGrid reference_mass_pos
        (π / 2) (3 * π / 2)) y = bound * (1 + Real.cos t) := by
  have h := oneRootGrid_signs.lineVariation_eq_source_exterior Nat.one_pos
    oneRootGrid_normalizedGlobalMaximizer reference_mass_pos reference_distinct (y := y)
  have ⟨hA,hB⟩ := oneRootGrid_physical_endpoints
  norm_num only [Nat.cast_one,one_mul,hA,hB] at h
  obtain ⟨t,ht,hCoord,hLoad,_⟩ := h hy
  exact ⟨t,ht,hCoord,hLoad.trans (oneRootGrid_source_variation t)⟩
theorem reference_exponent_im {t : ℝ} (ht : 1 + Real.cos t ≠ 0) :
    (AtomMotion.exponent oneRootGrid (site t)).im = -Real.sin t / (1 + Real.cos t) := by
  rw [reference_exponent, Complex.div_im, normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, zero_sub, zero_add,
    site, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hDen : (1 + Real.cos t)*(1 + Real.cos t) + Real.sin t*Real.sin t =
      2*(1 + Real.cos t) := by nlinarith only [Real.sin_sq_add_cos_sq t]
  rw [hDen]
  field_simp [ht]
  ring
theorem canonical_sin_double_arctan (s : ℝ) :
    Real.sin (2 * Real.arctan s) = 2*s/(1+s^2) := by
  have hSin : Real.sin (Real.arctan s) = s*Real.cos (Real.arctan s) := by
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  rw [Real.sin_two_mul,hSin, show 2 * (s * Real.cos (Real.arctan s)) *
    Real.cos (Real.arctan s) = 2*s*(Real.cos (Real.arctan s))^2 by ring,
    Real.cos_sq_arctan]
  ring
theorem canonical_cos_double_arctan (s : ℝ) :
    Real.cos (2 * Real.arctan s) = 2/(1+s^2)-1 := by
  rw [Real.cos_two_mul,Real.cos_sq_arctan]
  ring
theorem oneRootGrid_contact_angle_at_parameter {s : ℝ} (hs : s ∈ Icc 0 1) :
    boundaryAngle 1 oneRootGrid (2 * Real.arctan s) = contactDistance s := by
  let t := 2 * Real.arctan s
  have ht0 : 0 ≤ t := by dsimp [t]; positivity [Real.arctan_nonneg.mpr hs.1]
  have ht1 : t ≤ π/2 := by
    have h := Real.arctan_le_arctan_iff.mpr hs.2
    rw [Real.arctan_one] at h
    dsimp [t]
    linarith only [h]
  have hCos : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ht0, Real.pi_pos],ht1⟩
  have hr := reference_radius_eq_zero_of_cos_nonneg
    (show t ∈ Ico 0 (2*π) from ⟨ht0,by linarith only [ht1, Real.pi_pos]⟩) hCos
  have hn : 1+Real.cos t ≠ 0 := (by positivity : 0 < 1+Real.cos t).ne'
  rw [reference_angle_on_unit_ray hr,reference_exponent_im hn]
  change t + -Real.sin t/(1+Real.cos t) = t-s
  dsimp [t]
  rw [canonical_sin_double_arctan,canonical_cos_double_arctan]
  have hpos : 0 < 1+s^2 := by positivity
  field_simp [hpos.ne']
  ring
theorem oneRootGrid_exterior_angle_at_parameter {s : ℝ} (hs : s ∈ Ioc 0 1) :
    let t := π - 2 * Real.arctan s
    (coordinate ((π/2+3*π/2)/2) 1 oneRootGrid (site t)).im =
      π - exteriorDistance s := by
  dsimp only
  let δ := 2 * Real.arctan s
  let t := π-δ
  have hδ0 : 0 < δ := by
    dsimp [δ]
    exact mul_pos (by norm_num) (Real.arctan_pos.mpr hs.1)
  have hδ1 : δ ≤ π/2 := by
    have h := Real.arctan_le_arctan_iff.mpr hs.2
    rw [Real.arctan_one] at h
    dsimp [δ]
    linarith only [h]
  have ht : t ∈ Icc (π/2) (3*π/2) := by
    dsimp [t]
    constructor <;> linarith only [hδ0,hδ1,Real.pi_pos]
  have hw : 3*π/2-π/2 < 2*π := by linarith only [Real.pi_pos]
  have hlog : rotatedLog ((π/2+3*π/2)/2) (site t) = (t : ℂ)*I := by
    simpa only [site,Complex.ofReal_zero,zero_add] using
      (sector_and_rotatedLog_of_angle (x := (0 : ℝ)) hw ht.1 ht.2).2
  have hpos : 0 < 1+s^2 := by positivity
  have hn : 1+Real.cos t ≠ 0 := by
    dsimp [t,δ]
    rw [Real.cos_pi_sub,canonical_cos_double_arctan]
    field_simp [hpos.ne']
    nlinarith only [sq_pos_of_pos hs.1]
  change (coordinate ((π/2+3*π/2)/2) 1 oneRootGrid (site t)).im = _
  rw [Krzyz.BoundaryCapMap.coordinate,hlog,Nat.cast_one,one_mul,Complex.add_im,Complex.mul_I_im,
    Complex.ofReal_re,reference_exponent_im hn]
  dsimp [t,δ]
  rw [Real.sin_pi_sub,Real.cos_pi_sub,canonical_sin_double_arctan,
    canonical_cos_double_arctan,exteriorDistance]
  have hd : 1 + -(2 / (1+s^2)-1) = 2*s^2/(1+s^2) := by
    field_simp [hpos.ne']
    ring
  rw [hd]
  field_simp [hpos.ne',hs.1.ne']
  ring
theorem canonical_exterior_coordinate_im {t : ℝ}
    (ht : t ∈ Icc (π/2) (3*π/2)) (hn : 1+Real.cos t ≠ 0) :
    (coordinate ((π/2+3*π/2)/2) 1 oneRootGrid (site t)).im =
      t - Real.sin t/(1+Real.cos t) := by
  have hw : 3*π/2-π/2 < 2*π := by linarith only [Real.pi_pos]
  have hlog : rotatedLog ((π/2+3*π/2)/2) (site t) = (t : ℂ)*I := by
    simpa only [site,Complex.ofReal_zero,zero_add] using
      (sector_and_rotatedLog_of_angle (x := (0 : ℝ)) hw ht.1 ht.2).2
  rw [Krzyz.BoundaryCapMap.coordinate,hlog,Nat.cast_one,one_mul,Complex.add_im,Complex.mul_I_im,
    Complex.ofReal_re,reference_exponent_im hn]
  ring
theorem canonical_exterior_cosine_den_ne {t : ℝ}
    (ht : t ∈ Ioo (π/2) π ∪ Ioo π (3*π/2)) : 1+Real.cos t ≠ 0 := by
  have hb : t ∈ Ico 0 (2*π) ∧ t ≠ π := by
    rcases ht with h | h
    · exact ⟨⟨by linarith only [h.1,Real.pi_pos],by linarith only [h.2,Real.pi_pos]⟩,h.2.ne⟩
    · exact ⟨⟨by linarith only [h.1,Real.pi_pos],by linarith only [h.2,Real.pi_pos]⟩,h.1.ne'⟩
  intro he
  have hre : (site t).re = -1 := by
    rw [site,Complex.exp_ofReal_mul_I_re]
    linarith only [he]
  have him : (site t).im = 0 := by
    have hsq := normSq_eq_norm_sq (site t)
    rw [norm_site,one_pow,normSq_apply,hre] at hsq
    nlinarith only [hsq]
  have heq : site t = (-1 : ℂ) := Complex.ext (by simpa using hre) (by simpa using him)
  exact reference_site_away hb.1 hb.2 0
    (reference_site_pi.trans heq.symm)
theorem oneRootGrid_reflected_exterior_coordinate {t : ℝ}
    (ht : t ∈ Ioo (π/2) π ∪ Ioo π (3*π/2)) :
    let Y := fun x : ℝ => (coordinate ((π/2+3*π/2)/2) 1 oneRootGrid (site x)).im
    Y (2*π-t) = 2*π-Y t := by
  dsimp only
  have h₁ : t ∈ Icc (π/2) (3*π/2) := by
    rcases ht with h | h
    all_goals constructor <;> linarith only [h.1,h.2,Real.pi_pos]
  have h₂ : 2*π-t ∈ Icc (π/2) (3*π/2) :=
    ⟨by linarith only [h₁.2],by linarith only [h₁.1]⟩
  have hn := canonical_exterior_cosine_den_ne ht
  rw [canonical_exterior_coordinate_im h₁ hn,
    canonical_exterior_coordinate_im h₂ (by simpa only [Real.cos_two_pi_sub] using hn),
    Real.cos_two_pi_sub,Real.sin_two_pi_sub]
  ring
theorem exterior_parameter_of_left_arc {t : ℝ} (ht : t ∈ Ioo (π/2) π) :
    ∃ s ∈ Ioo (0:ℝ) 1, t = π - 2*Real.arctan s := by
  let x := (π-t)/2
  have hx0 : 0 < x := by dsimp [x]; linarith only [ht.2]
  have hx1 : x < π/4 := by dsimp [x]; linarith only [ht.1]
  have hpi : π/4 < π/2 := by linarith only [Real.pi_pos]
  refine ⟨Real.tan x,⟨Real.tan_pos_of_pos_of_lt_pi_div_two hx0 (hx1.trans hpi),?_⟩,?_⟩
  · simpa only [Real.tan_pi_div_four] using Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hx0.le hpi hx1
  · rw [Real.arctan_tan (by linarith only [hx0,Real.pi_pos]) (hx1.trans hpi)]
    dsimp [x]
    ring
theorem oneRootGrid_exterior_line_eq_profile {y : ℝ}
    (hy : y ∉ Icc (π / 2 - 1) (3 * π / 2 + 1)) :
    lineTraceOperator (seamVariationTrace 1 Nat.one_pos oneRootGrid reference_mass_pos
      (π / 2) (3 * π / 2)) y = bound * exterior |y-π| := by
  obtain ⟨t,ht,hCoord,hLoad⟩ := oneRootGrid_exterior_line_reference_load hy
  have hIm : (coordinate ((π/2+3*π/2)/2) 1 oneRootGrid (site t)).im = y := by
    simpa only [Complex.mul_I_im,Complex.ofReal_re] using congrArg Complex.im hCoord
  have profile {u s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hu : u = π-2*Real.arctan s) :
      bound*(1+Real.cos u) = bound*exterior (exteriorDistance s) := by
    rw [hu,← oneRootGrid_source_variation]
    exact oneRootGrid_exterior_variation_at_parameter ⟨hs.1,hs.2.le⟩
  have hPos (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < exteriorDistance s :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hs.1)
      (mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr hs.1.le))
  rw [hLoad]
  rcases ht with hl | hr
  · obtain ⟨s,hs,he⟩ := exterior_parameter_of_left_arc hl
    have hY := oneRootGrid_exterior_angle_at_parameter ⟨hs.1,hs.2.le⟩
    dsimp only at hY
    rw [he,hY] at hIm
    rw [← hIm,show π-exteriorDistance s-π = -exteriorDistance s by ring,
      abs_neg,abs_of_pos (hPos s hs)]
    exact profile hs he
  · have hu : 2*π-t ∈ Ioo (π/2) π :=
      ⟨by linarith only [hr.2],by linarith only [hr.1]⟩
    obtain ⟨s,hs,he⟩ := exterior_parameter_of_left_arc hu
    have hR := oneRootGrid_reflected_exterior_coordinate (Or.inr hr)
    dsimp only at hR
    have hY := oneRootGrid_exterior_angle_at_parameter ⟨hs.1,hs.2.le⟩
    dsimp only at hY
    rw [hIm,he,hY] at hR
    rw [show y-π = exteriorDistance s by linarith only [hR],
      abs_of_pos (hPos s hs),← Real.cos_two_pi_sub t]
    exact profile hs he
theorem canonical_variation_zero_on_contact :
    ∀ y ∈ Ioo (-contactRadius) contactRadius,
      variationTrace 1 Nat.one_pos oneRootGrid reference_mass_pos y = 0 := by
  intro y hy
  obtain ⟨_,hper,hSupport⟩ := oneRootGrid_trace_support
  have hC : contactRadius < 2*π := by unfold contactRadius; linarith only [Real.pi_pos]
  by_cases h : 0 ≤ y
  · exact ((hSupport y ⟨h,hy.2.trans hC⟩).2 (fun hMem => hy.2.not_ge hMem.1.le)).2
  · have hy' : y+2*π ∈ Ico 0 (2*π) :=
      ⟨by linarith only [hy.1,hC],by linarith only [lt_of_not_ge h]⟩
    rw [← hper y]
    apply ((hSupport _ hy').2 _).2
    intro hMem
    have hR := hMem.2
    dsimp [contactRadius] at hy
    linarith only [hR,hy.1]
theorem canonical_contact_radius_zero {t : ℝ} (ht : t ∈ Ioo (-(π/2)) (π/2)) :
    zeroRadius 1 oneRootGrid t = 0 := by
  have hCos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht
  by_cases h : 0 ≤ t
  · exact reference_radius_eq_zero_of_cos_nonneg
      ⟨h,by linarith only [ht.2, Real.pi_pos]⟩ hCos.le
  · rw [← periodic_zeroRadius (q := 1) zero_lt_one oneRootGrid reference_mass_pos t]
    apply reference_radius_eq_zero_of_cos_nonneg
    · exact ⟨by linarith only [ht.1, Real.pi_pos],by linarith only [lt_of_not_ge h]⟩
    · simpa only [Real.cos_add_two_pi] using hCos.le
theorem canonical_contact_crit {t : ℝ} (ht : t ∈ Ioo (-(π/2)) (π/2)) :
    phaseDeriv 1 oneRootGrid (site t) ≠ 0 := by
  have hp : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht
  have hden : 0 < 2+2*Real.cos t := by positivity
  have hlt : 2/(2+2*Real.cos t) < 1 := (div_lt_one hden).mpr (by linarith only [hp])
  rw [reference_phase_on_circle]
  exact_mod_cast (sub_pos.mpr hlt).ne'
theorem canonical_contact_reflection {t : ℝ} (ht : t ∈ Ioo (-(π/2)) (π/2)) :
    boundaryAngle 1 oneRootGrid (-t) = -boundaryAngle 1 oneRootGrid t := by
  have ht' : -t ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have hden : 1+Real.cos t ≠ 0 := (by positivity [Real.cos_pos_of_mem_Ioo ht] : 0 < 1+Real.cos t).ne'
  rw [reference_angle_on_unit_ray (canonical_contact_radius_zero ht),
    reference_angle_on_unit_ray (canonical_contact_radius_zero ht'),
    reference_exponent_im hden,
    reference_exponent_im (by simpa only [Real.cos_neg] using hden),
    Real.cos_neg,Real.sin_neg]
  ring
theorem oneRootGrid_contact_operator_eq_profile {y : ℝ}
    (hy : y ∈ Ioo (-contactRadius) contactRadius) :
    2*Real.cos y -
      weldedTraceOperator 1 (variationTrace 1 Nat.one_pos oneRootGrid reference_mass_pos)
        (fun _ => 0) y = bound * contact |y| := by
  have hD : |y| ∈ Icc 0 contactRadius :=
    ⟨abs_nonneg _,(abs_lt.mpr hy).le⟩
  let s := contactParameter |y|
  have hs : s ∈ Icc 0 1 := contactParameter_mem _
  have hds : contactDistance s = |y| := contactParameter_eq_distance hD
  have hsLt : s < 1 := by
    apply lt_of_le_of_ne hs.2
    intro he
    rw [he,contactDistance_one] at hds
    exact (abs_lt.mpr hy).ne hds.symm
  let t := 2*Real.arctan s
  have ht : t ∈ Ioo (-(π/2)) (π/2) := by
    have hp := Real.arctan_nonneg.mpr hs.1
    have hq := Real.arctan_lt_arctan_iff.mpr hsLt
    rw [Real.arctan_one] at hq
    dsimp [t]
    exact ⟨by linarith only [hp,Real.pi_pos],by linarith only [hq]⟩
  have hY : boundaryAngle 1 oneRootGrid t = |y| :=
    (oneRootGrid_contact_angle_at_parameter hs).trans hds
  let θ := if 0 ≤ y then t else -t
  have hθ : θ ∈ Ioo (-(π/2)) (π/2) := by
    unfold θ
    split
    · exact ht
    · exact ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have hΦ : boundaryAngle 1 oneRootGrid θ = y := by
    unfold θ
    split
    · rw [hY,abs_of_nonneg ‹0 ≤ y›]
    · rw [canonical_contact_reflection ht,hY,abs_of_neg (lt_of_not_ge ‹¬0 ≤ y›),neg_neg]
  have hLocal : variationTrace 1 Nat.one_pos oneRootGrid reference_mass_pos
      =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx
    exact canonical_variation_zero_on_contact x hx
  have hOp := contactVariation_residual_eq_source 1 Nat.one_pos oneRootGrid reference_mass_pos
    oneRootGrid_normalizedGlobalMaximizer θ
    (by simpa only [Nat.cast_one] using canonical_contact_radius_zero hθ)
    (canonical_contact_crit hθ)
    (by simpa only [Nat.cast_one,one_mul,hΦ] using hLocal)
  dsimp only at hOp
  rw [Nat.cast_one,one_mul,hΦ] at hOp
  rw [hOp,oneRootGrid_source_variation]
  have hc : Real.cos θ = Real.cos t := by unfold θ; split <;> simp
  rw [hc,← oneRootGrid_source_variation,oneRootGrid_contact_variation_at_parameter hs,hds]
end Krzyz.Proofs.ReferenceCapTraces
end Replay_ReferenceCapTraces
noncomputable section Replay_WeldedRadialOrdering
namespace Krzyz.Proofs.WeldedRadialOrdering
open Set Filter MeasureTheory AtomMotion BoundaryCapMap WeldedMaximumPrinciple
open scoped Topology
theorem line_integrable_of_smooth_at {u : ℝ → ℝ} {M y : ℝ} (hU : Measurable u)
    (hM : ∀ t, ‖u t‖ ≤ M) (hSmooth : ContDiffAt ℝ 2 u y) :
    Integrable (fun s => symmetricDeficit u y s/s^2) := by
  obtain ⟨d,B,hd,hB,hD⟩ := exists_local_symmetric_quadratic_of_contDiffAt hSmooth
  have hM₀ : 0 ≤ M := (norm_nonneg (u y)).trans (hM y)
  exact integrable_line_dividedDifference (measurable_symmetricDeficit hU y) hd hB
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM₀) hD (abs_symmetricDeficit_le hM y)
theorem line_integrable_of_open_cut {u : ℝ → ℝ} {a b M y : ℝ} (hU : Measurable u)
    (hM : ∀ t, ‖u t‖ ≤ M) (hy : y ∈ Ioo a b) (hSmooth : ContDiffAt ℝ 2 u y) :
    Integrable (fun s => symmetricDeficit ((Ioo a b).indicator u) y s/s^2) := by
  have hM₀ : 0 ≤ M := (norm_nonneg (u y)).trans (hM y)
  apply line_integrable_of_smooth_at (M := M) (hU.indicator measurableSet_Ioo)
  · intro t
    by_cases ht : t ∈ Ioo a b
    · rw [indicator_of_mem ht]
      exact hM t
    · rw [indicator_of_notMem ht,norm_zero]
      exact hM₀
  · apply hSmooth.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact indicator_of_mem ht u
theorem radial_le_of_contained_welded_caps {κ : Type*} {q : ℝ} (hq : 0 < q)
    {u v : ℝ → ℝ} (hU : Continuous u) (hV : Continuous v)
    (hUPer : Function.Periodic u (2*Real.pi*q)) (hVPer : Function.Periodic v (2*Real.pi*q))
    (hV₀ : ∀ x, 0 ≤ v x) (a b A B : κ → ℝ)
    (hCover : ∀ x, 0 < u x → ∃ i, x ∈ Ioo (a i) (b i))
    (hSubset : ∀ i, Ioo (a i) (b i) ⊆ Ioo (A i) (B i))
    (hSmooth : ∀ i y, y ∈ Ioo (a i) (b i) → ContDiffAt ℝ 2 u y ∧ ContDiffAt ℝ 2 v y)
    (hWeld : ∀ i y, y ∈ Ioo (a i) (b i) →
      weldedTraceOperator q u ((Ioo (a i) (b i)).indicator u) y = 1 ∧
      weldedTraceOperator q v ((Ioo (A i) (B i)).indicator v) y = 1) : ∀ x, u x ≤ v x := by
  let I := fun i => Ioo (a i) (b i)
  let J := fun i => Ioo (A i) (B i)
  let D := fun s : ℝ => Complex.normSq (site (s/q)-1)
  let μ := (volume : Measure ℝ).restrict (Ioc (-(Real.pi*q)) (Real.pi*q))
  have hT : 0 < 2*Real.pi*q := by positivity
  obtain ⟨Mu,hMu⟩ := (hUPer.isBounded_of_continuous hT.ne' hU).exists_norm_le
  obtain ⟨Mv,hMv⟩ := (hVPer.isBounded_of_continuous hT.ne' hV).exists_norm_le
  have hbU (t : ℝ) : ‖u t‖ ≤ Mu := hMu _ (mem_range_self t)
  have hbV (t : ℝ) : ‖v t‖ ≤ Mv := hMv _ (mem_range_self t)
  have hBound (i : κ) : ∃ R : ℝ, ∀ t, R < |t| → t ∉ J i := by
    let R := max |A i| |B i|
    refine ⟨R,fun t ht htJ => (not_le_of_gt ht) (abs_le.mpr ⟨?_,?_⟩)⟩
    · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans htJ.1.le)
    · exact htJ.2.le.trans ((le_abs_self _).trans (le_max_right _ _))
  refine trace_le_of_contained_intervals I J hT.ne' (hUPer.sub hVPer) (hU.sub hV)
    (c₁ := (2*Real.pi*q^2)⁻¹) (c₂ := (2*Real.pi)⁻¹)
    (by positivity) (by positivity) (μ := μ) (d := D)
    (fun _ => Complex.normSq_nonneg _) hV₀ hSubset hCover hBound ?_
  intro i y hy
  let uᵢ := (I i).indicator u
  let vᵢ := (J i).indicator v
  have hvY := hSubset i hy
  obtain ⟨hUs,hVs⟩ := hSmooth i y hy
  have hUline := line_integrable_of_smooth_at hU.measurable hbU hUs
  have hVline := line_integrable_of_smooth_at hV.measurable hbV hVs
  have hUc := line_integrable_of_open_cut hU.measurable hbU hy hUs
  have hVc := line_integrable_of_open_cut hV.measurable hbV hvY hVs
  have hUp : Integrable (fun s => symmetricDeficit u y s / D s) μ :=
    (integrableOn_periodic_chord_dividedDifference (measurable_symmetricDeficit hU.measurable y)
      hUline hq).mono_set Ioc_subset_Icc_self
  have hVp : Integrable (fun s => symmetricDeficit v y s / D s) μ :=
    (integrableOn_periodic_chord_dividedDifference (measurable_symmetricDeficit hV.measurable y)
      hVline hq).mono_set Ioc_subset_Icc_self
  have hDef (f g : ℝ → ℝ) (s : ℝ) :
      symmetricDeficit (fun t => f t-g t) y s =
        symmetricDeficit f y s-symmetricDeficit g y s := by
    unfold symmetricDeficit
    ring
  have hLine : Integrable (fun s => symmetricDeficit (fun t => uᵢ t-vᵢ t) y s/s^2) := by
    simp_rw [hDef,sub_div]
    exact hUc.sub hVc
  refine ⟨hLine,?_⟩
  change (2*Real.pi*q^2)⁻¹*(∫ s, symmetricDeficit (fun t => u t-v t) y s/D s ∂μ) +
    (2*Real.pi)⁻¹*(∫ s : ℝ, symmetricDeficit (fun t => uᵢ t-vᵢ t) y s/s^2) = 0
  simp_rw [hDef,sub_div]
  rw [integral_sub hUp hVp,integral_sub hUc hVc]
  simp only [mul_sub]
  obtain ⟨hUw,hVw⟩ := hWeld i y hy
  unfold weldedTraceOperator at hUw hVw
  change (2*Real.pi*q^2)⁻¹*(∫ s, symmetricDeficit u y s/D s ∂μ) +
    (2*Real.pi)⁻¹*(∫ s : ℝ, symmetricDeficit uᵢ y s/s^2) = 1 at hUw
  change (2*Real.pi*q^2)⁻¹*(∫ s, symmetricDeficit v y s/D s ∂μ) +
    (2*Real.pi)⁻¹*(∫ s : ℝ, symmetricDeficit vᵢ y s/s^2) = 1 at hVw
  linarith only [hUw,hVw]
end Krzyz.Proofs.WeldedRadialOrdering
end Replay_WeldedRadialOrdering
noncomputable section Replay_ReferenceRadialOrdering
namespace Krzyz.Proofs.ReferenceRadialOrdering
open Set Filter MeasureTheory AtomMotion ContourAtomMotion BoundaryCoefficient BoundaryClosed
  BoundaryTrace BoundaryCapMap ActualSourceCapChart ReferenceCapTraces WeldedRadialOrdering
open scoped Real
theorem mass_pos : ∀ i : Fin 1, 0 < oneRootGrid.2 i := fun _ => zero_lt_one
theorem sites_injective : Function.Injective (fun i : Fin 1 => site (oneRootGrid.1 i)) :=
  fun _ _ _ => Subsingleton.elim _ _
def referenceRadialTrace : ℝ → ℝ := scaledTrace (q := 1) zero_lt_one oneRootGrid mass_pos
theorem continuous_referenceRadialTrace : Continuous referenceRadialTrace :=
  continuous_scaledTrace zero_lt_one oneRootGrid mass_pos
theorem periodic_referenceRadialTrace : Function.Periodic referenceRadialTrace (2*π) :=
  oneRootGrid_trace_support.1
theorem nonneg_referenceRadialTrace (t : ℝ) : 0 ≤ referenceRadialTrace t :=
  logTrace_nonneg zero_lt_one oneRootGrid mass_pos (t/1)
theorem integral_referenceRadialTrace_multiple (n : ℕ) :
    (∫ y : ℝ in 0..2*π*(n : ℝ), referenceRadialTrace y) = 2*π*(n : ℝ) := by
  have h := periodic_referenceRadialTrace.intervalIntegral_add_zsmul_eq (n : ℤ) 0
    (fun a b => continuous_referenceRadialTrace.intervalIntegrable (μ := volume) a b)
  have hMean : (∫ y : ℝ in 0..2*π, referenceRadialTrace y) = 2*π :=
    oneRootGrid_radial_period_integral
  simp only [zero_add,hMean,zsmul_eq_mul,Int.cast_natCast] at h
  simpa only [mul_comm (n : ℝ) (2*π)] using h
theorem contDiffAt_referenceRadialTrace {y : ℝ} (hy : y ∈ Ioo (π/2-1) (3*π/2+1)) :
    ContDiffAt ℝ 2 referenceRadialTrace y := by
  have hSign := oneRootGrid_signs
  have hMax := oneRootGrid_normalizedGlobalMaximizer
  obtain ⟨hl,hr⟩ := oneRootGrid_physical_endpoints
  have hImage := image_scaledBoundaryAngle_Ioo (q := 1) zero_lt_one oneRootGrid mass_pos (π/2) (3*π/2)
  simp only [one_mul,hl,hr] at hImage
  rw [← hImage] at hy
  obtain ⟨θ,hθ,rfl⟩ := hy
  have hPos := (hSign.radii (by decide : (1 : ℕ) ≠ 0) mass_pos).1
  obtain ⟨hCrit,hRegular⟩ := phase_nonzero_in_cap (by decide : (1 : ℕ) ≠ 0)
    oneRootGrid hMax mass_pos sites_injective hPos
  have h := contDiffAt_scaledTrace_open_seam 1 Nat.one_pos oneRootGrid mass_pos hSign.width
    hPos hθ hCrit (hSign.bijective Nat.one_pos hMax mass_pos sites_injective) (hRegular θ hθ)
  rw [oneRootGrid_scaledTrace_natCast_one] at h
  simpa only [referenceRadialTrace,Nat.cast_one,one_mul] using h
theorem canonical_cut_eq_open :
    (fun t : ℝ => if t ∈ Icc (π/2-1) (3*π/2+1) then referenceRadialTrace t else 0) =
    (Ioo (π/2-1) (3*π/2+1)).indicator referenceRadialTrace := by
  have hEnd (t : ℝ) (ht : t ∈ Icc (π/2-1) (3*π/2+1)) (ho : t ∉ Ioo (π/2-1) (3*π/2+1)) :
      referenceRadialTrace t = 0 :=
    ((oneRootGrid_trace_support.2.2 t (show t ∈ Ico 0 (2*π) by
      exact ⟨by linarith only [ht.1,Real.pi_gt_three],by linarith only [ht.2,Real.pi_gt_three]⟩)).2 ho).1
  funext t
  by_cases hO : t ∈ Ioo (π/2-1) (3*π/2+1)
  · rw [if_pos (Ioo_subset_Icc_self hO),indicator_of_mem hO]
  · rw [indicator_of_notMem hO]
    by_cases hC : t ∈ Icc (π/2-1) (3*π/2+1)
    · rw [if_pos hC,hEnd t hC hO]
    · rw [if_neg hC]
theorem weldedTraceOperator_translate (q shift y : ℝ) (u v : ℝ → ℝ) :
    weldedTraceOperator q (fun t => u (t-shift)) (fun t => v (t-shift)) y =
      weldedTraceOperator q u v (y-shift) := by
  have hD (f : ℝ → ℝ) (s : ℝ) : symmetricDeficit (fun t => f (t-shift)) y s =
      symmetricDeficit f (y-shift) s := by
    change 2 * f (y-shift) - f (y+s-shift) - f (y-s-shift) =
      2 * f (y-shift) - f ((y-shift)+s) - f ((y-shift)-s)
    rw [show y+s-shift = (y-shift)+s by ring,show y-s-shift = (y-shift)-s by ring]
  simp_rw [weldedTraceOperator,hD]
theorem reference_radial_weld_on_lift (n : ℕ) (hn : 0 < n) (k : ℤ) {y : ℝ} :
    let shift := (k : ℝ)*(2*π)
    let J := Ioo (shift+(π/2-1)) (shift+(3*π/2+1))
    y ∈ J → weldedTraceOperator (n : ℝ) referenceRadialTrace
      (J.indicator referenceRadialTrace) y = 1 := by
  dsimp only
  intro hy
  let shift := (k : ℝ)*(2*π)
  let v := referenceRadialTrace
  let I := Ioo (π/2-1) (3*π/2+1)
  let J := Ioo (shift+(π/2-1)) (shift+(3*π/2+1))
  have hY : y-shift ∈ I := ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have hp := periodic_referenceRadialTrace
  have hShift (x : ℝ) : v (x-shift) = v x := by
    have h := hp.int_mul k (x-shift)
    change v ((x-shift)+shift) = v (x-shift) at h
    rw [sub_add_cancel] at h
    exact h.symm
  have hV : (fun t => v (t-shift)) = v := funext hShift
  have hCut : (fun t => I.indicator v (t-shift)) = J.indicator v := by
    funext t
    have hMem : t-shift ∈ I ↔ t ∈ J := by
      constructor <;> intro h <;>
        exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
    by_cases h : t-shift ∈ I
    · rw [indicator_of_mem h,indicator_of_mem (hMem.mp h),hShift]
    · rw [indicator_of_notMem h,indicator_of_notMem (fun ht => h (hMem.mpr ht))]
  have hW := (oneRootGrid_welded_traces hY).1
  change weldedTraceOperator 1 v
    (fun t => if t ∈ Icc (π/2-1) (3*π/2+1) then v t else 0) (y-shift) = 1 at hW
  rw [canonical_cut_eq_open] at hW
  obtain ⟨M,hM⟩ := (hp.isBounded_of_continuous Real.two_pi_pos.ne' continuous_referenceRadialTrace).exists_norm_le
  have hInt := line_integrable_of_smooth_at continuous_referenceRadialTrace.measurable
    (fun t => hM _ (mem_range_self t)) (contDiffAt_referenceRadialTrace hY)
  have hPeriod := weldedTraceOperator_period_multiple (v := I.indicator v) hp n hn (y-shift) hInt
  change weldedTraceOperator (n : ℝ) v (J.indicator v) y = 1
  calc
    _ = weldedTraceOperator (n : ℝ) (fun t => v (t-shift))
        (fun t => I.indicator v (t-shift)) y :=
      congrArg₂ (fun f g => weldedTraceOperator (n : ℝ) f g y) hV.symm hCut.symm
    _ = weldedTraceOperator (n : ℝ) v (I.indicator v) (y-shift) :=
      weldedTraceOperator_translate _ _ _ _ _
    _ = 1 := hPeriod.trans hW
end Krzyz.Proofs.ReferenceRadialOrdering
end Replay_ReferenceRadialOrdering
