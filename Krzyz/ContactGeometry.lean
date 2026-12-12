module

public import Krzyz.Rigidity

/-! # Contact geometry, Bessel estimates and reference integrals -/

@[expose] public section

set_option maxHeartbeats 1600000

noncomputable section Replay_BoundaryVariationInterior
namespace Krzyz.BoundaryVariation
open Complex Filter Set MeasureTheory AtomMotion ContourAtomMotion BoundaryClosed BoundaryCapMap
open scoped Topology
theorem lineTraceOperator_seamVariationTrace_eq_source_interior
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p)) (hm : ∀ i, 0 < p.2 i) (i : ι)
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
    lineTraceOperator (seamVariationTrace n hn p hm a b) y =
      (StationaryPhasePolynomial.variation n p (boundaryPoint (n : ℝ) p θ)).re := by
  dsimp only
  let q := (n : ℝ)
  let hq : 0 < q := Nat.cast_pos.mpr hn
  let L := fun t => q * boundaryAngle q p t
  let y := L θ
  let g := variationTrace n hn p hm
  let v := seamVariationTrace n hn p hm a b
  let z := (y : ℂ) * I
  let P := fun X : ℝ => if X = 0 then g y else lineVariationPoisson n hn p hm a b (z + (X : ℂ))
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
  have hvM (t : ℝ) : ‖v t‖ ≤ M := by
    by_cases ht : t ∈ Icc (L a) (L b)
    · rw [hEq t ht]
      exact hM _ (mem_range_self t)
    · change ‖if t ∈ Icc (L a) (L b) then g t else 0‖ ≤ M
      rwa [if_neg ht, norm_zero]
  have hC₂ : ContDiffAt ℝ 2 g y :=
    contDiffAt_variationTrace_open_seam n hn p hm hwidth hpos hθ hcrit hbij hregular
  have hvC : ContDiffAt ℝ 2 v y := by
    apply hC₂.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact hEq t ⟨ht.1.le, ht.2.le⟩
  obtain ⟨ε, B, hε, hB, hquad⟩ := exists_local_symmetric_quadratic_of_contDiffAt hvC
  have hi : Integrable (fun s : ℝ => symmetricDeficit v y s / s ^ 2) :=
    integrable_line_dividedDifference (measurable_symmetricDeficit hv y) hε hB
      (by positivity : 0 ≤ 4 * M) hquad (abs_symmetricDeficit_le hvM y)
  have hP0 : P 0 = v y := by simpa only [P, if_true] using hyv.symm
  have hP (X : ℝ) (hX : 0 < X) :
      P X = Real.pi⁻¹ * ∫ t : ℝ, X / normSq ((t : ℂ) * I - ((y : ℂ) * I + (X : ℂ))) * v t := by
    have hx : (z + (X : ℂ)).re = X := by simp [z]
    simp only [P, if_neg hX.ne', lineVariationPoisson, hx, v, z]
  have hLine := hasDerivWithinAt_linePoisson_of_dividedDifference hv hvM hP0 hP hi
  have hRight :=
    (periodic_and_lineVariationPoisson_normal_matching n hn p hm i hMax hwidth hpos ha hb hθi
      hsitei hθ hawayL hawayR hnegL hnegR hcrit hbij hsector hpole hsole hregular).2.1
  have hD1 := hLine.derivWithin (uniqueDiffWithinAt_Ioi 0)
  have hD2 := hRight.derivWithin (uniqueDiffWithinAt_Ioi 0)
  change derivWithin P (Ioi 0) 0 = _ at hD2
  rw [neg_re] at hD2
  change lineTraceOperator v y = _
  linarith only [hD1, hD2]
end Krzyz.BoundaryVariation
end Replay_BoundaryVariationInterior
noncomputable section Replay_BoundaryVariationDecay
namespace Krzyz.BoundaryVariation
open Complex Filter Set AtomMotion ContourAtomMotion BoundaryClosed BoundaryCapMap
open scoped Topology
theorem variation_right_inverse_quadratic_decay {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hm : ∀ j, 0 < p.2 j) (i : ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    {a b : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hm hwidth hpos))
    (hsector : closure (rightCap (n : ℝ) p a b) ⊆ sector ((a + b) / 2))
    (hpole : site (p.1 i) ∈ closure (rightCap (n : ℝ) p a b))
    (hsole : ∀ j, j ≠ i → site (p.1 j) ∉ closure (rightCap (n : ℝ) p a b)) :
    let e := rightCapHomeomorph n hn p hm hwidth hpos hcrit hbij
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in (Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 rightHalfPlane,
      ‖StationaryPhasePolynomial.variation n p (rightCapInverse n p e z)‖ * ‖z‖ ^ 2 ≤ C := by
  dsimp only
  let e := rightCapHomeomorph n hn p hm hwidth hpos hcrit hbij
  let G := rightCapInverse n p e
  let ξ := site (p.1 i)
  let R : ℂ := 2 * (p.2 i : ℂ) * ξ
  let F := coordinate ((a + b) / 2) n p
  let l := (Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 rightHalfPlane
  have hRight : ∀ᶠ z in l, z ∈ rightHalfPlane :=
    (show ∀ᶠ z in 𝓟 rightHalfPlane, z ∈ rightHalfPlane from mem_principal_self _).filter_mono inf_le_right
  have hG := tendsto_rightCapInverse_at_infinity n hn p hm i hwidth hpos hcrit hbij hsector hsole
  have hGa : Tendsto G l (𝓝[≠] ξ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hG, ?_⟩
    filter_upwards [hRight] with z hz
    change G z ≠ ξ
    have hIn := (rightCap_subset_disk_and_mapsTo n hn p hm hwidth hpos).1 (rightCapInverse_mem n p e hz)
    intro h
    have hnrm := mem_disk.mp hIn
    rw [show rightCapInverse n p e z = site (p.1 i) from h, norm_site] at hnrm
    exact (lt_irrefl _ hnrm)
  have hdis (j : ι) (hj : j ≠ i) : site (p.1 j) ≠ ξ := fun h => hsole j hj (h.symm ▸ hpole)
  have hR : Tendsto (fun z => ‖(ξ - G z) * F (G z)‖) l (𝓝 ‖R‖) :=
    ((tendsto_pole_mul_coordinate n p i (hsector hpole) hdis).comp hGa).norm
  have hRbound := hR.eventually (Iio_mem_nhds (lt_add_one ‖R‖))
  obtain ⟨Q, hQ, hFact⟩ := exists_quadratic_variation_at_atom n p hMax hm i
  have hQbound : ∀ᶠ w in 𝓝 ξ, ‖Q w‖ ≤ ‖Q ξ‖ + 1 :=
    (hQ.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)).mono fun _ h => h.le
  refine ⟨(‖Q ξ‖ + 1) * (‖R‖ + 1) ^ 2, by positivity, ?_⟩
  filter_upwards [hRight, hRbound, hG.eventually hFact, hG.eventually hQbound] with z hz hRb hf hQb
  have hCoord : F (G z) = z := coordinate_rightCapInverse_apply n hn p hm hwidth hpos hcrit hbij hz
  have hBound : ‖G z - ξ‖ * ‖z‖ ≤ ‖R‖ + 1 := by
    change ‖(ξ - G z) * F (G z)‖ < ‖R‖ + 1 at hRb
    rw [hCoord, norm_mul, norm_sub_rev] at hRb
    exact hRb.le
  change ‖StationaryPhasePolynomial.variation n p (G z)‖ * ‖z‖ ^ 2 ≤ _
  rw [show StationaryPhasePolynomial.variation n p (G z) = (G z - ξ) ^ 2 * Q (G z) from hf,
    norm_mul, norm_pow]
  calc
    _ = ‖Q (G z)‖ * (‖G z - ξ‖ * ‖z‖) ^ 2 := by ring
    _ ≤ _ := mul_le_mul hQb (pow_le_pow_left₀ (by positivity) hBound 2) (by positivity) (by positivity)
end Krzyz.BoundaryVariation
end Replay_BoundaryVariationDecay
noncomputable section Replay_BoundaryVariationArcsine
open Complex Filter Set
open scoped Topology
namespace Krzyz.Proofs.ActualSourceCapChart
open AtomMotion BoundaryClosed BoundaryCapMap BoundaryVariation
theorem continuous_cayley_axis :
    Continuous (fun y : ℝ => cayleyToDisk ((y : ℂ) * I)) := by
  have hc : Continuous (fun y : ℝ => (y : ℂ) * I) :=
    Complex.continuous_ofReal.mul continuous_const
  unfold cayleyToDisk
  apply (hc.sub continuous_const).div (hc.add continuous_const)
  intro y h
  change (y : ℂ) * I + 1 = 0 at h
  have hre := congrArg Complex.re h
  simp only [add_re, mul_I_re, ofReal_im, neg_zero, one_re, zero_add, zero_re] at hre
  exact one_ne_zero hre
theorem Signs.exists_variation_arcsine_data {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {p : Shape ι} {i : ι} {a b c : ℝ} (H : Signs n p i a b c)
    (hn : 0 < n) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ j, 0 < p.2 j) (hSite : Function.Injective fun j => site (p.1 j)) :
    let q := (n : ℝ)
    let hpos := (H.radii hn.ne' hp).1
    let hcrit := (phase_nonzero_in_cap hn.ne' p hMax hp hSite hpos).1
    let e := rightCapHomeomorph n hn p hp H.width hpos hcrit (H.bijective hn hMax hp hSite)
    let A := StationaryPhasePolynomial.variation n p ∘ rightCapInverse n p e
    let α := q * boundaryAngle q p a
    let β := q * boundaryAngle q p b
    α < β ∧ DifferentiableOn ℂ A rightHalfPlane ∧
      (∃ M : ℝ, 0 < M ∧ ∀ z ∈ rightHalfPlane, ‖A z‖ ≤ M) ∧
      (∃ C : ℝ, 0 < C ∧
        ∀ᶠ z in (Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 rightHalfPlane,
          ‖A z‖ * ‖z‖ ^ 2 ≤ C) ∧
      ∃ A0 : ℝ → ℂ, Continuous A0 ∧
        (∀ y : ℝ, Tendsto A (𝓝[rightHalfPlane] ((y : ℂ) * I)) (𝓝 (A0 y))) ∧
        (∀ y : ℝ, y ∉ Icc α β → (A0 y).im = 0) ∧
        (∀ y ∈ Ioo α β, (A0 y).re = lineTraceOperator (seamVariationTrace n hn p hp a b) y) ∧
        0 < (A0 α).re ∧ 0 < (A0 β).re := by
  dsimp only
  let q := (n : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr hn
  let D := rightCap q p a b
  let hpos := (H.radii hn.ne' hp).1
  have ⟨ha, hb⟩ := (H.radii hn.ne' hp).2
  let hcrit := (phase_nonzero_in_cap hn.ne' p hMax hp hSite hpos).1
  let hbij := H.bijective hn hMax hp hSite
  let e := rightCapHomeomorph n hn p hp H.width hpos hcrit hbij
  let G := rightCapInverse n p e
  let V := StationaryPhasePolynomial.variation n p
  let A := V ∘ G
  let L := fun t => q * boundaryAngle q p t
  let α := L a
  let β := L b
  have hL : StrictMono L := fun _ _ h =>
    mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp h) hq
  obtain ⟨hsector, hpole, hsole⟩ := H.closed_cap_geometry hn.ne' hp hSite
  have hV : AnalyticOnNhd ℂ V (closure D) := by
    intro w hw
    apply StationaryPhasePolynomial.analyticAt_variation
    rw [← exp_rotatedLog (hsector hw)]
    exact exp_ne_zero _
  have hG : DifferentiableOn ℂ G rightHalfPlane :=
    differentiableOn_rightCapInverse n hn p hp H.width hpos hcrit hbij
  have hGD : MapsTo G rightHalfPlane (closure D) :=
    fun _ hz => subset_closure (rightCapInverse_mem n p e hz)
  have hA : DifferentiableOn ℂ A rightHalfPlane := hV.differentiableOn.comp hG hGD
  have hD : D ⊆ disk := (rightCap_subset_disk_and_mapsTo n hn p hp H.width hpos).1
  have hcompact : IsCompact (closure D) := (Metric.isBounded_ball.subset hD).isCompact_closure
  obtain ⟨M, hM⟩ := (hcompact.image_of_continuousOn hV.continuousOn).isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM _ ⟨site (p.1 i), hpole, rfl⟩)
  have hBound : ∃ B : ℝ, 0 < B ∧ ∀ z ∈ rightHalfPlane, ‖A z‖ ≤ B :=
    ⟨M + 1, by linarith, fun z hz =>
      (hM _ ⟨G z, hGD hz, rfl⟩).trans (le_add_of_nonneg_right zero_le_one)⟩
  have hDecay := variation_right_inverse_quadratic_decay
    n hn p hp i hMax H.width hpos hcrit hbij hsector hpole hsole
  obtain ⟨B, hB, _, hAxis⟩ := exists_rightPotential_cayley_extension n hn p hp i
    H.width hpos ha hb ⟨H.left_lt, H.right_lt⟩ H.center H.left_free H.right_free
    H.left_neg H.right_neg hcrit hbij hsector hpole hsole V hV
  let A0 := fun y : ℝ => B (cayleyToDisk ((y : ℂ) * I))
  have hA0 : Continuous A0 := by
    apply hB.continuousOn.comp_continuous continuous_cayley_axis
    intro y
    change cayleyToDisk ((y : ℂ) * I) ∈ closure (Metric.ball 0 1)
    rw [closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_zero_right,
      cayleyToDisk_norm_eq_one (by simp)]
  refine ⟨hL (H.left_lt.trans H.right_lt), hA, hBound, hDecay, A0, hA0, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨w, hw, hwp, he, hlim⟩ := tendsto_rightCapInverse_at_axis n hn p hp i
      H.width hpos ha hb ⟨H.left_lt, H.right_lt⟩ H.center H.left_free H.right_free
      H.left_neg H.right_neg hcrit hbij hsector hpole hsole y
    have hv : A0 y = V w := hAxis y w hw hwp he
    rw [hv]
    exact (hV w hw).continuousAt.tendsto.comp hlim
  · intro y hy
    obtain ⟨t, ht, htF, _, _⟩ := H.lineVariation_eq_source_exterior hn hMax hp hSite hy
    have htI : t ∈ Icc a b := by
      rcases ht with ht | ht
      · exact ⟨ht.1.le, (ht.2.trans H.right_lt).le⟩
      · exact ⟨(H.left_lt.trans ht.1).le, ht.2.le⟩
    have htp : site t ≠ site (p.1 i) := by
      rcases ht with ht | ht
      · exact (H.left_free t ⟨ht.1.le, ht.2⟩ i).symm
      · exact (H.right_free t ⟨ht.1, ht.2.le⟩ i).symm
    have htD : site t ∈ closure D := by
      rw [closure_rightCap_eq_closed_rectangle hq p hp (H.left_lt.trans H.right_lt)]
      exact ⟨(t, 0), ⟨htI, ⟨le_rfl, zero_le_one⟩⟩, by
        simp only [capParam, zero_mul, BoundaryRadial.point, neg_zero, Real.exp_zero, ofReal_one, one_mul]⟩
    rw [show A0 y = V (site t) from hAxis y _ htD htp htF]
    exact variation_im_eq_zero_on_circle n p (norm_site t)
  · intro y hy
    rw [← BoundaryTrace.image_scaledBoundaryAngle_Ioo hq p hp a b] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    let w := boundaryPoint q p t
    have hwD : w ∈ closure D := by
      rw [closure_rightCap_eq_closed_rectangle hq p hp (H.left_lt.trans H.right_lt)]
      exact ⟨(t, 1), ⟨⟨ht.1.le, ht.2.le⟩, ⟨zero_le_one, le_rfl⟩⟩, by
        simp only [capParam, one_mul, w, boundaryPoint]⟩
    have hwNorm : ‖w‖ < 1 := by
      dsimp only [w]
      rw [boundaryPoint, BoundaryRadial.norm_point (norm_site t), Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr (hpos t ht)
    have hwp : w ≠ site (p.1 i) := fun he => hwNorm.ne (he ▸ norm_site (p.1 i))
    have hwF : coordinate ((a + b) / 2) n p w = ((L t : ℝ) : ℂ) * I :=
      coordinate_inner_arc_eq_imaginary n hn p hp H.width ⟨ht.1.le, ht.2.le⟩
    rw [show A0 (L t) = V w from hAxis _ _ hwD hwp hwF]
    exact (lineTraceOperator_seamVariationTrace_eq_source_interior n hn p hMax hp i
      H.width hpos ha hb ⟨H.left_lt, H.right_lt⟩ H.center ht H.left_free H.right_free
      H.left_neg H.right_neg hcrit hbij hsector hpole hsole
      ((phase_nonzero_in_cap hn.ne' p hMax hp hSite hpos).2 t ht)).symm
  · have hEndpoint (t : ℝ) (ht : t ∈ Icc a b) (hRt : zeroRadius q p t = 0)
        (hAway : ∀ j, site (p.1 j) ≠ site t) : 0 < (A0 (L t)).re := by
      have htD : site t ∈ closure D := by
        rw [closure_rightCap_eq_closed_rectangle hq p hp (H.left_lt.trans H.right_lt)]
        exact ⟨(t,0), ⟨ht, ⟨le_rfl, zero_le_one⟩⟩, by
          simp only [capParam, zero_mul, BoundaryRadial.point, neg_zero, Real.exp_zero, ofReal_one, one_mul]⟩
      have hw : boundaryPoint q p t = site t := by
        simp only [boundaryPoint, hRt, BoundaryRadial.point, neg_zero, Real.exp_zero, ofReal_one, one_mul]
      have htF := coordinate_inner_arc_eq_imaginary n hn p hp H.width ht
      rw [hw] at htF
      rw [show A0 (L t) = V (site t) from hAxis _ _ htD (hAway i).symm htF]
      exact variation_re_pos_off_atoms hn p hMax hp (norm_site t) hAway
    exact ⟨hEndpoint a ⟨le_rfl, (H.left_lt.trans H.right_lt).le⟩ ha
        (H.left_free a ⟨le_rfl, H.left_lt⟩),
      hEndpoint b ⟨(H.left_lt.trans H.right_lt).le, le_rfl⟩ hb
        (H.right_free b ⟨H.right_lt, le_rfl⟩)⟩
end Krzyz.Proofs.ActualSourceCapChart
end Replay_BoundaryVariationArcsine
noncomputable section Replay_RightHalfPlaneArcsineBounds
namespace Krzyz.RightHalfPlaneVerticalIntegral
open Complex Set Filter MeasureTheory
open scoped Topology Interval
theorem arcsineDenominator_ne_zero (a b : ℝ) (z : ℂ) : arcsineDenominator a b z ≠ 0 := by
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
theorem continuousAt_arcsineDenominator_axis {a b y : ℝ} (ha : y ≠ a) (hb : y ≠ b) :
    ContinuousAt (arcsineDenominator a b) ((y : ℂ) * I) := by
  have h (t : ℝ) (ht : y ≠ t) :
      ContinuousAt (fun z : ℂ => principalRoot (z - (t : ℂ) * I)) ((y : ℂ) * I) := by
    have h_slit : (y : ℂ) * I - (t : ℂ) * I ∈ slitPlane := by
      right
      simpa only [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re] using sub_ne_zero.mpr ht
    have h_shift : ContinuousAt (fun z : ℂ => z - (t : ℂ) * I) ((y : ℂ) * I) :=
      continuous_id.continuousAt.sub continuousAt_const
    have h_log : ContinuousAt Complex.log (((y : ℂ) * I) - (t : ℂ) * I) :=
      (Complex.differentiableAt_log h_slit).continuousAt
    have h_comp : ContinuousAt (fun z : ℂ => Complex.log (z - (t : ℂ) * I)) ((y : ℂ) * I) :=
      ContinuousAt.comp' (f := fun z : ℂ => z - (t : ℂ) * I) (x := (y : ℂ) * I) h_log h_shift
    exact (h_comp.div_const _).cexp
  exact (h a ha).mul (h b hb)
theorem norm_arcsineDenominator_of_re_pos (a b : ℝ) {z : ℂ} (hz : 0 < z.re) :
    ‖arcsineDenominator a b z‖ = Real.sqrt ‖z - (a : ℂ) * I‖ * Real.sqrt ‖z - (b : ℂ) * I‖ := by
  have h (t : ℝ) : z - (t : ℂ) * I ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.sub_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero, Complex.zero_re] at hr
    exact hz.ne' hr
  rw [arcsineDenominator, norm_mul, norm_principalRoot (h a), norm_principalRoot (h b)]
theorem sqrt_distances_le_norm_arcsineDenominator (a b y : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.sqrt |y - a| * Real.sqrt |y - b| ≤ ‖arcsineDenominator a b ((x : ℂ) + (y : ℂ) * I)‖ := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz : 0 < z.re := by simpa [z] using hx
  have h (t : ℝ) : |y - t| ≤ ‖z - (t : ℂ) * I‖ := by
    simpa [z, Complex.sub_im, Complex.add_im] using Complex.abs_im_le_norm (z - (t : ℂ) * I)
  change _ ≤ ‖arcsineDenominator a b z‖
  rw [norm_arcsineDenominator_of_re_pos a b hz]
  exact mul_le_mul (Real.sqrt_le_sqrt (h a)) (Real.sqrt_le_sqrt (h b))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
theorem half_norm_le_norm_arcsineDenominator (a b : ℝ) {z : ℂ} (hz : 0 < z.re)
    (hlarge : 2 * max |a| |b| ≤ ‖z‖) : ‖z‖ / 2 ≤ ‖arcsineDenominator a b z‖ := by
  have h (t : ℝ) (ht : |t| ≤ max |a| |b|) : ‖z‖ / 2 ≤ ‖z - (t : ℂ) * I‖ := by
    have hT := norm_add_le (z - (t : ℂ) * I) ((t : ℂ) * I)
    rw [sub_add_cancel, norm_mul (t : ℂ), Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hT
    linarith only [hT, ht, hlarge]
  rw [norm_arcsineDenominator_of_re_pos a b hz]
  calc
    ‖z‖ / 2 = Real.sqrt (‖z‖ / 2) * Real.sqrt (‖z‖ / 2) := (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (h a (le_max_left _ _)))
      (Real.sqrt_le_sqrt (h b (le_max_right _ _))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
theorem norm_arcsine_quotient_quadratic_tail (a b : ℝ) {z w : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hz : 0 < z.re) (hlarge : 2 * max |a| |b| ≤ ‖z‖) (hw : ‖w‖ ≤ C / ‖z‖) :
    ‖w / arcsineDenominator a b z‖ ≤ (2 * C) / ‖z‖ ^ 2 := by
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr (fun h => by
    rw [h, Complex.zero_re] at hz
    exact lt_irrefl 0 hz)
  rw [norm_div]
  calc
    _ ≤ (C / ‖z‖) / (‖z‖ / 2) :=
      div_le_div₀ (div_nonneg hC hnz.le) hw (half_pos hnz) (half_norm_le_norm_arcsineDenominator a b hz hlarge)
    _ = _ := by field_simp [hnz.ne']
theorem intervalIntegrable_inv_sqrt_abs (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ => (Real.sqrt |y|)⁻¹) volume a b := by
  let f := fun y : ℝ => (Real.sqrt |y|)⁻¹
  have hpos (c : ℝ) (hc : 0 ≤ c) : IntervalIntegrable f volume 0 c := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) (r := -(1 / 2 : ℝ)) (by norm_num)
    rw [intervalIntegrable_iff, uIoc_of_le hc] at h ⊢
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioc
    change y ^ (-(1 / 2 : ℝ)) = (Real.sqrt |y|)⁻¹
    rw [abs_of_nonneg hy.1.le, Real.sqrt_eq_rpow, Real.rpow_neg hy.1.le]
  have hzero (c : ℝ) : IntervalIntegrable f volume 0 c := by
    by_cases hc : 0 ≤ c
    · exact hpos c hc
    · have h := (IntervalIntegrable.iff_comp_neg (a := 0) (b := -c) (f := f)).mp (hpos (-c) (by linarith))
      simpa only [f, abs_neg, neg_zero, neg_neg] using h
  exact (hzero a).symm.trans (hzero b)
theorem integrableOn_inv_sqrt_distance_Icc {l r : ℝ} (hlr : l ≤ r) (a : ℝ) :
    IntegrableOn (fun y : ℝ => (Real.sqrt |y - a|)⁻¹) (Icc l r) := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mp
  simpa only [sub_add_cancel] using (intervalIntegrable_inv_sqrt_abs (l - a) (r - a)).comp_sub_right a
theorem inv_sqrt_distances_product_le {a b y : ℝ} (hab : a < b) :
    (Real.sqrt |y - a|)⁻¹ * (Real.sqrt |y - b|)⁻¹ ≤
      (Real.sqrt ((b - a) / 2))⁻¹ * ((Real.sqrt |y - a|)⁻¹ + (Real.sqrt |y - b|)⁻¹) := by
  let d := (b - a) / 2
  let u := fun t : ℝ => (Real.sqrt |y - t|)⁻¹
  have hd : 0 < d := half_pos (sub_pos.mpr hab)
  have hD : d ≤ |y - a| ∨ d ≤ |y - b| := by
    by_contra! h
    dsimp [d] at h
    linarith only [h.1, h.2, le_abs_self (y - a), neg_le_abs (y - b)]
  change u a * u b ≤ (Real.sqrt d)⁻¹ * (u a + u b)
  rcases hD with h | h
  · have hi : u a ≤ (Real.sqrt d)⁻¹ := inv_anti₀ (Real.sqrt_pos_of_pos hd) (Real.sqrt_le_sqrt h)
    calc
      _ ≤ (Real.sqrt d)⁻¹ * u b := mul_le_mul_of_nonneg_right hi (by dsimp [u]; positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by dsimp [u]; positivity)) (by positivity)
  · have hi : u b ≤ (Real.sqrt d)⁻¹ := inv_anti₀ (Real.sqrt_pos_of_pos hd) (Real.sqrt_le_sqrt h)
    calc
      _ ≤ u a * (Real.sqrt d)⁻¹ := mul_le_mul_of_nonneg_left hi (by dsimp [u]; positivity)
      _ = (Real.sqrt d)⁻¹ * u a := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by dsimp [u]; positivity)) (by positivity)
theorem integrableOn_div_arcsine_of_continuousOn {a b : ℝ} (hab : a < b) {H : ℝ → ℝ}
    (hH : ContinuousOn H (Icc a b)) :
    IntegrableOn (fun y => H y / Real.sqrt ((y - a) * (b - y))) (Ioo a b) := by
  let d := (b - a) / 2
  let u := fun t y : ℝ => (Real.sqrt |y - t|)⁻¹
  let f := fun y => H y / Real.sqrt ((y - a) * (b - y))
  have hAbs : ContinuousOn (fun y => |H y|) (Icc a b) := continuous_abs.comp_continuousOn hH
  obtain ⟨y₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hAbs
  let M := |H y₀|
  have hi := (((integrableOn_inv_sqrt_distance_Icc hab.le a).add
    (integrableOn_inv_sqrt_distance_Icc hab.le b)).mono_set Ioo_subset_Icc_self).const_mul (M * (Real.sqrt d)⁻¹)
  have hc : Continuous (fun y => Real.sqrt ((y - a) * (b - y))) := by fun_prop
  have hp (y : ℝ) (hy : y ∈ Ioo a b) : 0 < Real.sqrt ((y - a) * (b - y)) :=
    Real.sqrt_pos_of_pos (mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))
  have hf : ContinuousOn f (Ioo a b) := (hH.mono Ioo_subset_Icc_self).div hc.continuousOn (fun y hy => (hp y hy).ne')
  change IntegrableOn f (Ioo a b)
  apply hi.mono' (hf.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (show MeasurableSet (Ioo a b) from measurableSet_Ioo)] with y hy
  have ha : 0 < Real.sqrt |y - a| := Real.sqrt_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hy.1.ne'))
  have hb : 0 < Real.sqrt |y - b| := Real.sqrt_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hy.2.ne))
  have hBd : Real.sqrt ((y - a) * (b - y)) = Real.sqrt |y - a| * Real.sqrt |y - b| := by
    rw [Real.sqrt_mul (sub_nonneg.mpr hy.1.le), abs_of_nonneg (sub_nonneg.mpr hy.1.le),
      abs_of_nonpos (sub_nonpos.mpr hy.2.le), neg_sub]
  have hM : |H y| ≤ M := hmax (Ioo_subset_Icc_self hy)
  change ‖f y‖ ≤ (M * (Real.sqrt d)⁻¹) * (u a y + u b y)
  dsimp only [f]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hp y hy), hBd]
  calc
    _ ≤ M / (Real.sqrt |y - a| * Real.sqrt |y - b|) := div_le_div_of_nonneg_right hM (mul_nonneg ha.le hb.le)
    _ = M * (u a y * u b y) := by dsimp only [u]; field_simp [ha.ne', hb.ne']
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (inv_sqrt_distances_product_le hab) (abs_nonneg _)
theorem arcsine_quotient_integrable_majorant {a b : ℝ} (hab : a < b) {N : ℂ → ℂ}
    {M C R₀ : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (h_bound : ∀ z : ℂ, 0 < z.re → ‖N z‖ ≤ M)
    (h_tail : ∀ z : ℂ, 0 < z.re → R₀ ≤ ‖z‖ → ‖N z‖ ≤ C / ‖z‖) :
    ∃ w : ℝ → ℝ, Integrable w ∧
      ∀ x : ℝ, 0 < x → ∀ᵐ y : ℝ ∂(volume : Measure ℝ),
        ‖N ((x : ℂ) + (y : ℂ) * I) / arcsineDenominator a b ((x : ℂ) + (y : ℂ) * I)‖ ≤ w y := by
  let R := max 1 (max R₀ (2 * max |a| |b|))
  let d := (b - a) / 2
  let u := fun t y : ℝ => (Real.sqrt |y - t|)⁻¹
  let l := Icc (-R) R
  let w := fun y : ℝ => 4 * C * (1 + y ^ 2)⁻¹ + l.indicator (fun y => (M * (Real.sqrt d)⁻¹) * (u a y + u b y)) y
  have hR : 1 ≤ R := le_max_left _ _
  have hR₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRab : 2 * max |a| |b| ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hwidth : -R ≤ R := by linarith only [hR]
  have hl : MeasurableSet l := measurableSet_Icc
  have hLoc : Integrable (l.indicator (fun y => (M * (Real.sqrt d)⁻¹) * (u a y + u b y))) := by
    apply (integrable_indicator_iff hl).mpr
    exact ((integrableOn_inv_sqrt_distance_Icc hwidth a).add
      (integrableOn_inv_sqrt_distance_Icc hwidth b)).const_mul _
  refine ⟨w, (integrable_inv_one_add_sq.const_mul (4 * C)).add hLoc, ?_⟩
  intro x hx
  have hne (t : ℝ) : ∀ᵐ y : ℝ ∂(volume : Measure ℝ), y ≠ t := by
    rw [ae_iff]
    simp only [not_not, setOf_eq_eq_singleton, measure_singleton]
  filter_upwards [hne a, hne b] with y hya hyb
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  let B := arcsineDenominator a b z
  have hz : 0 < z.re := by simpa [z] using hx
  change ‖N z / B‖ ≤ w y
  rw [norm_div]
  by_cases hy : y ∈ l
  · have ha : 0 < Real.sqrt |y - a| := Real.sqrt_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hya))
    have hb : 0 < Real.sqrt |y - b| := Real.sqrt_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hyb))
    have hxprod : ‖N z‖ / ‖B‖ ≤ M / (Real.sqrt |y - a| * Real.sqrt |y - b|) :=
      div_le_div₀ hM (h_bound z hz) (mul_pos ha hb)
        (sqrt_distances_le_norm_arcsineDenominator a b y hx)
    have hInv : u a y * u b y ≤ (Real.sqrt d)⁻¹ * (u a y + u b y) := inv_sqrt_distances_product_le hab
    calc
      _ ≤ M / (Real.sqrt |y - a| * Real.sqrt |y - b|) := hxprod
      _ = M * (u a y * u b y) := by
        dsimp only [u]
        field_simp [ha.ne', hb.ne']
      _ ≤ M * ((Real.sqrt d)⁻¹ * (u a y + u b y)) := mul_le_mul_of_nonneg_left hInv hM
      _ ≤ w y := by
        rw [show w y = 4 * C * (1 + y ^ 2)⁻¹ + (M * (Real.sqrt d)⁻¹) * (u a y + u b y) by
          simp only [w, Set.indicator_of_mem hy], ← mul_assoc]
        exact le_add_of_nonneg_left (by positivity)
  · have hFar : R < |y| := by
      by_contra! h
      exact hy (show y ∈ Icc (-R) R from abs_le.mp h)
    have hnorm : |y| ≤ ‖z‖ := by simpa [z, Complex.add_im] using Complex.abs_im_le_norm z
    have hRz := hFar.le.trans hnorm
    have h1z := hR.trans hRz
    have ht := h_tail z hz (hR₀.trans hRz)
    have hs : 1 + y ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
      have hyy := pow_le_pow_left₀ (abs_nonneg y) hnorm 2
      have h11 := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) h1z 2
      rw [sq_abs] at hyy
      nlinarith only [hyy, h11]
    have hPos : 0 < (1 + y ^ 2) := by positivity
    have htailB := norm_arcsine_quotient_quadratic_tail a b hC hz (hRab.trans hRz) ht
    rw [norm_div] at htailB
    calc
      _ ≤ (2 * C) / ‖z‖ ^ 2 := htailB
      _ = (4 * C) / (2 * ‖z‖ ^ 2) := by ring
      _ ≤ (4 * C) / (1 + y ^ 2) := div_le_div_of_nonneg_left (by positivity) hPos hs
      _ = w y := by simp only [w, Set.indicator_of_notMem hy, add_zero, div_eq_mul_inv]
end Krzyz.RightHalfPlaneVerticalIntegral
end Replay_RightHalfPlaneArcsineBounds
noncomputable section Replay_RightHalfPlaneVerticalIntegral
namespace Krzyz.RightHalfPlaneVerticalIntegral
open Complex Filter MeasureTheory Set
open scoped Topology Interval
theorem integral_vertical_eq_zero_of_quadratic_decay {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.re}) {C R₀ : ℝ} (hC : 0 ≤ C)
    (hTail : ∀ z : ℂ, 0 < z.re → R₀ ≤ ‖z‖ → ‖F z‖ ≤ C / ‖z‖ ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hI : Integrable (fun y : ℝ => F ((ε : ℂ) + (y : ℂ) * I))) :
    (∫ y : ℝ, F ((ε : ℂ) + (y : ℂ) * I)) = 0 := by
  let L := fun y : ℝ => F ((ε : ℂ) + (y : ℂ) * I)
  have hInt := intervalIntegral_tendsto_integral hI
    (tendsto_neg_atTop_atBot : Tendsto (fun r : ℝ => -r) atTop atBot)
    (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop)
  have hB : ∀ᶠ r : ℝ in atTop, ‖∫ y : ℝ in -r..r, L y‖ ≤ 4 * C / r := by
    filter_upwards [eventually_ge_atTop (max ε R₀)] with r hr
    have hεr : ε ≤ r := (le_max_left ε R₀).trans hr
    have hRr : R₀ ≤ r := (le_max_right ε R₀).trans hr
    have hr₀ : 0 < r := hε.trans_le hεr
    let a := (ε : ℂ) + ((-r : ℝ) : ℂ) * I
    let b := (r : ℂ) + (r : ℂ) * I
    let ib := ∫ x : ℝ in ε..r, F ((x : ℂ) + ((-r : ℝ) : ℂ) * I)
    let it := ∫ x : ℝ in ε..r, F ((x : ℂ) + (r : ℂ) * I)
    let ir := ∫ y : ℝ in -r..r, F ((r : ℂ) + (y : ℂ) * I)
    let il := ∫ y : ℝ in -r..r, L y
    have hReA : a.re = ε := by simp [a]
    have hReB : b.re = r := by simp [b]
    have hImA : a.im = -r := by simp [a]
    have hImB : b.im = r := by simp [b]
    have hRect : (Set.uIcc a.re b.re ×ℂ Set.uIcc a.im b.im) ⊆ {z : ℂ | 0 < z.re} := by
      intro z hz
      have hzR := (Complex.mem_reProdIm.mp hz).1
      rw [hReA, hReB, Set.uIcc_of_le hεr] at hzR
      exact hε.trans_le hzR.1
    have hCauchy := integral_boundary_rect_eq_zero_of_differentiableOn F a b (hF.mono hRect)
    rw [hReA, hReB, hImA, hImB] at hCauchy
    have hEq : I • il = ib - it + I • ir := (sub_eq_zero.mp hCauchy).symm
    have hPoint (z : ℂ) (hz : 0 < z.re) (hn : r ≤ ‖z‖) : ‖F z‖ ≤ C / r ^ 2 :=
      (hTail z hz (hRr.trans hn)).trans (div_le_div_of_nonneg_left hC (sq_pos_of_pos hr₀)
        (pow_le_pow_left₀ hr₀.le hn 2))
    have hib : ‖ib‖ ≤ (C / r ^ 2) * |r - ε| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le hεr] at hx
      apply hPoint
      · simpa only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] using hε.trans hx.1
      · have h := Complex.abs_im_le_norm ((x : ℂ) + ((-r : ℝ) : ℂ) * I)
        simpa only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add, abs_neg, abs_of_pos hr₀] using h
    have hit : ‖it‖ ≤ (C / r ^ 2) * |r - ε| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le hεr] at hx
      apply hPoint
      · simpa only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] using hε.trans hx.1
      · have h := Complex.abs_im_le_norm ((x : ℂ) + (r : ℂ) * I)
        simpa only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add, abs_of_pos hr₀] using h
    have hir : ‖ir‖ ≤ (C / r ^ 2) * |r - -r| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y _
      apply hPoint
      · simpa only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] using hr₀
      · have h := Complex.abs_re_le_norm ((r : ℂ) + (y : ℂ) * I)
        simpa only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, abs_of_pos hr₀] using h
    have hNormI (z : ℂ) : ‖I • z‖ = ‖z‖ := by rw [smul_eq_mul, norm_mul, norm_I, one_mul]
    have hTotal : ‖il‖ ≤ (C / r ^ 2) * |r - ε| + (C / r ^ 2) * |r - ε| +
        (C / r ^ 2) * |r - -r| := calc
      _ = ‖ib - it + I • ir‖ := by rw [← hEq, hNormI]
      _ ≤ ‖ib - it‖ + ‖ir‖ := by simpa only [hNormI] using norm_add_le (ib - it) (I • ir)
      _ ≤ ‖ib‖ + ‖it‖ + ‖ir‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add hib hit) hir
    change ‖il‖ ≤ _
    refine hTotal.trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hεr), abs_of_nonneg (by linarith : 0 ≤ r - -r)]
    have hH : r - ε ≤ r := by linarith only [hε]
    have hNonneg : 0 ≤ C / r ^ 2 := div_nonneg hC (sq_nonneg _)
    have hM := mul_le_mul_of_nonneg_left hH hNonneg
    calc
      _ ≤ (C / r ^ 2) * r + (C / r ^ 2) * r + (C / r ^ 2) * (r - -r) :=
        add_le_add (add_le_add hM hM) le_rfl
      _ = 4 * C / r := by field_simp [hr₀.ne']; ring
  have hLim : Tendsto (fun r : ℝ => 4 * C / r) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := 4 * C)).mul (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0))
  have hZero := le_of_tendsto_of_tendsto hInt.norm hLim hB
  exact norm_le_zero_iff.mp hZero
end Krzyz.RightHalfPlaneVerticalIntegral
end Replay_RightHalfPlaneVerticalIntegral
noncomputable section Replay_RightHalfPlaneArcsineMoments
namespace Krzyz.RightHalfPlaneVerticalIntegral
open Complex Set Filter MeasureTheory
open scoped Topology Interval
theorem arcsine_moment_eq_zero_of_linear_decay {a b : ℝ} (hab : a < b) {N : ℂ → ℂ} {N₀ : ℝ → ℂ}
    (hN : DifferentiableOn ℂ N {z : ℂ | 0 < z.re})
    {M C R₀ : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (h_bound : ∀ z : ℂ, 0 < z.re → ‖N z‖ ≤ M)
    (h_tail : ∀ z : ℂ, 0 < z.re → R₀ ≤ ‖z‖ → ‖N z‖ ≤ C / ‖z‖)
    (h_axis : ∀ y : ℝ, Tendsto N (𝓝[{z : ℂ | 0 < z.re}] ((y : ℂ) * I)) (𝓝 (N₀ y)))
    (h_real : ∀ y ∉ Icc a b, (N₀ y).im = 0) :
    (∫ y : ℝ in Ioo a b, (N₀ y).re / Real.sqrt ((y - a) * (b - y))) = 0 := by
  let U : Set ℂ := {z | 0 < z.re}
  let B := arcsineDenominator a b
  let F := fun z : ℂ => N z / B z
  let v := fun x y : ℝ => (x : ℂ) + (y : ℂ) * I
  let f := fun y : ℝ => (N₀ y).re / Real.sqrt ((y - a) * (b - y))
  let H := (Ioo a b).indicator f
  let l := 𝓝[Ioi (0 : ℝ)] (0 : ℝ)
  have hDiff : DifferentiableOn ℂ F U :=
    hN.div (differentiableOn_arcsineDenominator a b) (fun z _ => arcsineDenominator_ne_zero a b z)
  have hv (x : ℝ) (hx : 0 < x) (y : ℝ) : v x y ∈ U := by simpa [v, U] using hx
  have hCont (x : ℝ) (hx : 0 < x) : Continuous (fun y : ℝ => F (v x y)) :=
    hDiff.continuousOn.comp_continuous (by dsimp only [v]; fun_prop) (fun y => hv x hx y)
  obtain ⟨w, hw, h_wBound⟩ := arcsine_quotient_integrable_majorant hab hM hC h_bound h_tail
  have hMajor (x : ℝ) (hx : 0 < x) : ∀ᵐ y : ℝ ∂(volume : Measure ℝ), ‖F (v x y)‖ ≤ w y :=
    h_wBound x hx
  have hI (x : ℝ) (hx : 0 < x) : Integrable (fun y : ℝ => F (v x y)) :=
    hw.mono' (hCont x hx).aestronglyMeasurable (hMajor x hx)
  have hFtail (z : ℂ) (hz : 0 < z.re) (hR : max R₀ (2 * max |a| |b|) ≤ ‖z‖) :
      ‖F z‖ ≤ (2 * C) / ‖z‖ ^ 2 :=
    norm_arcsine_quotient_quadratic_tail a b hC hz ((le_max_right _ _).trans hR)
      (h_tail z hz ((le_max_left _ _).trans hR))
  have hZero (x : ℝ) (hx : 0 < x) : (∫ y : ℝ, (F (v x y)).re) = 0 := by
    have hj := integral_vertical_eq_zero_of_quadratic_decay hDiff (by positivity : 0 ≤ 2 * C)
      hFtail hx (hI x hx)
    have hre : (∫ y : ℝ, (F (v x y)).re) = (∫ y : ℝ, F (v x y)).re :=
      Complex.reCLM.integral_comp_comm (hI x hx)
    rw [hre, show (∫ y : ℝ, F (v x y)) = 0 from hj, Complex.zero_re]
  have hPos : ∀ᶠ x in l, 0 < x := self_mem_nhdsWithin
  have hne (t : ℝ) : ∀ᵐ y : ℝ ∂(volume : Measure ℝ), y ≠ t := by
    rw [ae_iff]
    simp only [not_not, setOf_eq_eq_singleton, measure_singleton]
  have hT : Tendsto (fun x => ∫ y : ℝ, (F (v x y)).re) l (𝓝 (∫ y : ℝ, H y)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence w ?_ ?_ hw ?_
    · exact hPos.mono fun x hx => (Complex.continuous_re.comp (hCont x hx)).aestronglyMeasurable
    · exact hPos.mono fun x hx => (hMajor x hx).mono fun y hy => by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm (F (v x y))).trans hy
    · filter_upwards [hne a, hne b] with y hya hyb
      let z₀ := (y : ℂ) * I
      have hV₀ : v 0 y = z₀ := by simp [v, z₀]
      have hVcont : ContinuousAt (fun x => v x y) 0 := by dsimp only [v]; fun_prop
      have hV : Tendsto (fun x => v x y) l (𝓝[U] z₀) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, hPos.mono (fun x hx => hv x hx y)⟩
        rw [← hV₀]
        exact hVcont.tendsto.mono_left nhdsWithin_le_nhds
      have hNb : Tendsto (fun x => N (v x y)) l (𝓝 (N₀ y)) := (h_axis y).comp hV
      have hBb : Tendsto (fun x => B (v x y)) l (𝓝 (B z₀)) :=
        (continuousAt_arcsineDenominator_axis hya hyb).tendsto.comp (hV.mono_right nhdsWithin_le_nhds)
      have hQ : Tendsto (fun x => F (v x y)) l (𝓝 (N₀ y / B z₀)) :=
        hNb.div hBb (arcsineDenominator_ne_zero a b z₀)
      have hRealLimit : (N₀ y / B z₀).re = H y := by
        by_cases hy : y ∈ Ioo a b
        · rw [show B z₀ = ((Real.sqrt ((y - a) * (b - y)) : ℝ) : ℂ) from
            arcsineDenominator_on_axis_inside hy.1 hy.2, Complex.div_ofReal_re, show H y = f y from
              Set.indicator_of_mem hy f]
        · have hout : y < a ∨ b < y := by
            by_cases ha : y < a
            · exact Or.inl ha
            · have hleft : a < y := lt_of_le_of_ne (le_of_not_gt ha) hya.symm
              exact Or.inr (lt_of_le_of_ne (le_of_not_gt (fun h => hy ⟨hleft, h⟩)) hyb.symm)
          have hx : y ∉ Icc a b := fun h => hout.elim (fun h' => h'.not_ge h.1) (fun h' => h'.not_ge h.2)
          rw [show H y = 0 from Set.indicator_of_notMem hy f, Complex.div_re,
            show (B z₀).re = 0 from arcsineDenominator_re_on_axis_outside hab.le hout, h_real y hx,
            mul_zero, zero_mul, zero_div, add_zero]
      rw [← hRealLimit]
      exact Complex.continuous_re.continuousAt.tendsto.comp hQ
  have hTzero : Tendsto (fun x => ∫ y : ℝ, (F (v x y)).re) l (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (hPos.mono (fun x hx => (hZero x hx).symm))
  have hEq := tendsto_nhds_unique hT hTzero
  rwa [show (∫ y : ℝ, H y) = ∫ y : ℝ in Ioo a b, f y from integral_indicator measurableSet_Ioo] at hEq
theorem norm_y_shift (y : ℝ) : ‖(y : ℂ) * I‖ = |y| := by
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
theorem arcsine_moments_eq_zero_of_quadratic_decay {a b c : ℝ} (hab : a < b)
    {A : ℂ → ℂ} {A₀ : ℝ → ℂ} (hA : DifferentiableOn ℂ A {z : ℂ | 0 < z.re})
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (h_bound : ∀ z : ℂ, 0 < z.re → ‖A z‖ ≤ M)
    (h_tail : ∀ᶠ z in (Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 {z : ℂ | 0 < z.re},
      ‖A z‖ * ‖z‖ ^ 2 ≤ C)
    (h_axis : ∀ y : ℝ, Tendsto A (𝓝[{z : ℂ | 0 < z.re}] ((y : ℂ) * I)) (𝓝 (A₀ y)))
    (h_real : ∀ y ∉ Icc a b, (A₀ y).im = 0) :
    (∫ y : ℝ in Ioo a b, (A₀ y).re / Real.sqrt ((y - a) * (b - y))) = 0 ∧
    (∫ y : ℝ in Ioo a b, (y - c) * (A₀ y).re / Real.sqrt ((y - a) * (b - y))) = 0 := by
  let U : Set ℂ := {z | 0 < z.re}
  have hTailEq := Filter.eventually_comap.mp (Filter.eventually_inf_principal.mp h_tail)
  obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp hTailEq
  let R := max 1 (max r |c|)
  have hR₁ : 1 ≤ R := le_max_left _ _
  have hRr : r ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRc : |c| ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hTail (z : ℂ) (hz : 0 < z.re) (hR : R ≤ ‖z‖) : ‖A z‖ * ‖z‖ ^ 2 ≤ C :=
    hr ‖z‖ (hRr.trans hR) z rfl hz
  have h1 (z : ℂ) (hz : 0 < z.re) (hR : R ≤ ‖z‖) : ‖A z‖ ≤ C / ‖z‖ := by
    have hn₁ : 1 ≤ ‖z‖ := hR₁.trans hR
    have hnz : 0 < ‖z‖ := zero_lt_one.trans_le hn₁
    have hSq : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith only [mul_nonneg hnz.le (sub_nonneg.mpr hn₁)]
    exact ((le_div_iff₀ (sq_pos_of_pos hnz)).mpr (hTail z hz hR)).trans
      (div_le_div_of_nonneg_left hC hnz hSq)
  refine ⟨arcsine_moment_eq_zero_of_linear_decay hab hA hM hC h_bound h1 h_axis h_real, ?_⟩
  let L := fun z : ℂ => -I * (z - (c : ℂ) * I)
  let N := fun z : ℂ => L z * A z
  let N₀ := fun y : ℝ => ((y - c : ℝ) : ℂ) * A₀ y
  have hL (z : ℂ) : ‖L z‖ ≤ ‖z‖ + |c| := by
    dsimp only [L]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, ← norm_y_shift c]
    exact norm_sub_le _ _
  have hNtail (z : ℂ) (hz : 0 < z.re) (hR : R ≤ ‖z‖) : ‖N z‖ ≤ (2 * C) / ‖z‖ := by
    have hnz : 0 < ‖z‖ := zero_lt_one.trans_le (hR₁.trans hR)
    have hLnorm : ‖L z‖ ≤ 2 * ‖z‖ := by linarith only [hL z, hRc.trans hR]
    change ‖L z * A z‖ ≤ _
    rw [norm_mul, le_div_iff₀ hnz]
    calc
      _ ≤ 2 * ‖z‖ * ‖A z‖ * ‖z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLnorm (norm_nonneg _)) hnz.le
      _ = 2 * (‖A z‖ * ‖z‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hTail z hz hR) (by norm_num)
  let K := max ((R + |c|) * M) (2 * C)
  have hK : 0 ≤ K := (by positivity : 0 ≤ 2 * C).trans (le_max_right _ _)
  have hNbnd (z : ℂ) (hz : 0 < z.re) : ‖N z‖ ≤ K := by
    by_cases hR : R ≤ ‖z‖
    · exact (hNtail z hz hR).trans <|
        (div_le_self (by positivity : 0 ≤ 2 * C) (hR₁.trans hR)).trans (le_max_right _ _)
    · change ‖L z * A z‖ ≤ K
      rw [norm_mul]
      have hLn : ‖L z‖ ≤ R + |c| := (hL z).trans (add_le_add (le_of_not_ge hR) le_rfl)
      exact (mul_le_mul hLn (h_bound z hz) (norm_nonneg _) (by positivity)).trans (le_max_left _ _)
  have hLd : DifferentiableOn ℂ L U := ((differentiable_id.sub_const _).const_mul _).differentiableOn
  have hNd : DifferentiableOn ℂ N U := hLd.mul hA
  have hNaxis (y : ℝ) : Tendsto N (𝓝[U] ((y : ℂ) * I)) (𝓝 (N₀ y)) := by
    have hLy : L ((y : ℂ) * I) = ((y - c : ℝ) : ℂ) := by
      dsimp only [L]
      rw [Complex.ofReal_sub]
      calc
        _ = -(((y : ℂ) - (c : ℂ)) * I ^ 2) := by ring
        _ = _ := by rw [Complex.I_sq, mul_neg_one, neg_neg]
    have hLcont : ContinuousAt L ((y : ℂ) * I) := by dsimp only [L]; fun_prop
    have hLL := hLcont.tendsto.mono_left (nhdsWithin_le_nhds (s := U))
    rw [hLy] at hLL
    exact hLL.mul (h_axis y)
  have hNreal (y : ℝ) (hy : y ∉ Icc a b) : (N₀ y).im = 0 := by
    simp only [N₀, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h_real y hy, mul_zero, zero_mul, add_zero]
  have hw := arcsine_moment_eq_zero_of_linear_decay hab hNd hK (by positivity : 0 ≤ 2 * C)
    hNbnd hNtail hNaxis hNreal
  simpa only [N₀, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hw
end Krzyz.RightHalfPlaneVerticalIntegral
end Replay_RightHalfPlaneArcsineMoments
noncomputable section Replay_ActualCapArcsineMoments
open Filter Set MeasureTheory
namespace Krzyz.Proofs.ActualSourceCapChart
open AtomMotion BoundaryClosed BoundaryCapMap BoundaryVariation
theorem Signs.lineVariation_arcsine_moments_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {p : Shape ι} {i : ι} {a b c : ℝ} (H : Signs n p i a b c)
    (hn : 0 < n) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ j, 0 < p.2 j) (hSite : Function.Injective fun j => site (p.1 j)) :
    let q := (n : ℝ)
    let α := q * boundaryAngle q p a
    let β := q * boundaryAngle q p b
    let midpoint := (α + β) / 2
    let v := seamVariationTrace n hn p hp a b
    (∫ y : ℝ in Ioo α β, lineTraceOperator v y / Real.sqrt ((y - α) * (β - y))) = 0 ∧
      (∫ y : ℝ in Ioo α β,
        (y - midpoint) * lineTraceOperator v y / Real.sqrt ((y - α) * (β - y))) = 0 := by
  dsimp only
  let q := (n : ℝ)
  let α := q * boundaryAngle q p a
  let β := q * boundaryAngle q p b
  let midpoint := (α + β) / 2
  let v := seamVariationTrace n hn p hp a b
  obtain ⟨hab, hA, ⟨M, hM, hBound⟩, ⟨C, hC, hDecay⟩,
      A0, _, hAxis, hReal, hLoad, _, _⟩ := H.exists_variation_arcsine_data hn hMax hp hSite
  have hMoments := Krzyz.RightHalfPlaneVerticalIntegral.arcsine_moments_eq_zero_of_quadratic_decay
    (a := α) (b := β) (c := midpoint) hab hA hM.le hC.le (fun z hz => hBound z hz)
    hDecay hAxis hReal
  change (∫ y : ℝ in Ioo α β, lineTraceOperator v y / Real.sqrt ((y - α) * (β - y))) = 0 ∧
    (∫ y : ℝ in Ioo α β,
      (y - midpoint) * lineTraceOperator v y / Real.sqrt ((y - α) * (β - y))) = 0
  constructor
  · calc
      _ = ∫ y : ℝ in Ioo α β, (A0 y).re / Real.sqrt ((y - α) * (β - y)) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (show MeasurableSet (Ioo α β) from measurableSet_Ioo)]
          with y hy
        rw [hLoad y hy]
      _ = 0 := hMoments.1
  · calc
      _ = ∫ y : ℝ in Ioo α β,
          (y - midpoint) * (A0 y).re / Real.sqrt ((y - α) * (β - y)) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (show MeasurableSet (Ioo α β) from measurableSet_Ioo)]
          with y hy
        rw [hLoad y hy]
      _ = 0 := hMoments.2
end Krzyz.Proofs.ActualSourceCapChart
end Replay_ActualCapArcsineMoments
noncomputable section Replay_CapSturmComparison
namespace Krzyz.CapSturmComparison
open Filter Set MeasureTheory
open scoped Topology
theorem negative_of_stationary_within_half_pi {a b x₀ y : ℝ} {H : ℝ → ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hD : DifferentiableOn ℝ H (Ioo a b)) (hD₂ : DifferentiableOn ℝ (deriv H) (Ioo a b))
    (hODE : ∀ x ∈ Ioo a b, deriv (deriv H) x + H x ≤ 0)
    (h₀ : H x₀ < 0) (h₁ : deriv H x₀ = 0) (hNear : |y - x₀| < Real.pi / 2) : H y < 0 := by
  let l := min x₀ y
  let r := max x₀ y
  let J := Icc l r
  let P := fun x => Real.cos (x - x₀)
  let W := fun x => deriv H x * P x + H x * Real.sin (x - x₀)
  let Q := fun x => H x / P x
  have hxJ : x₀ ∈ J := ⟨min_le_left _ _, le_max_left _ _⟩
  have hyJ : y ∈ J := ⟨min_le_right _ _, le_max_right _ _⟩
  have hJ (x : ℝ) (hx : x ∈ J) : x ∈ Ioo a b := by
    exact ⟨(lt_min hx₀.1 hy.1).trans_le hx.1, hx.2.trans_lt (max_lt_iff.mpr ⟨hx₀.2, hy.2⟩)⟩
  have hLeft : x₀ - Real.pi / 2 < l := by
    exact lt_min (by linarith [Real.pi_pos]) (by linarith [(abs_lt.mp hNear).1])
  have hRight : r < x₀ + Real.pi / 2 := by
    exact max_lt_iff.mpr ⟨by linarith [Real.pi_pos], by linarith [(abs_lt.mp hNear).2]⟩
  have hP (x : ℝ) (hx : x ∈ J) : 0 < P x := by
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨by linarith [hLeft.trans_le hx.1], by linarith [hx.2.trans_lt hRight]⟩
  have hPd (x : ℝ) : HasDerivAt P (-Real.sin (x - x₀)) x := by
    simpa only [P, mul_one, id_eq] using ((hasDerivAt_id' x).sub_const x₀).cos
  have hSd (x : ℝ) : HasDerivAt (fun t => Real.sin (t - x₀)) (Real.cos (x - x₀)) x := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id' x).sub_const x₀).sin
  have hHd (x : ℝ) (hx : x ∈ J) : HasDerivAt H (deriv H x) x :=
    (hD.differentiableAt (isOpen_Ioo.mem_nhds (hJ x hx))).hasDerivAt
  have hHdd (x : ℝ) (hx : x ∈ J) : HasDerivAt (deriv H) (deriv (deriv H) x) x :=
    (hD₂.differentiableAt (isOpen_Ioo.mem_nhds (hJ x hx))).hasDerivAt
  have hWd (x : ℝ) (hx : x ∈ J) : HasDerivAt W ((deriv (deriv H) x + H x) * P x) x := by
    have hd := ((hHdd x hx).fun_mul (hPd x)).fun_add ((hHd x hx).fun_mul (hSd x))
    apply hd.congr_deriv
    change deriv (deriv H) x * P x + deriv H x * (-Real.sin (x - x₀)) +
      (deriv H x * Real.sin (x - x₀) + H x * P x) = _
    ring
  have hQd (x : ℝ) (hx : x ∈ J) : HasDerivAt Q (W x / P x ^ 2) x := by
    apply ((hHd x hx).div (hPd x) (hP x hx).ne').congr_deriv
    change (deriv H x * P x - H x * (-Real.sin (x - x₀))) / P x ^ 2 = _
    simp only [W, mul_neg, sub_neg_eq_add]
  have hWanti : AntitoneOn W J := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc l r)
      (fun x hx => (hWd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hWd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    rw [(hWd x hx').deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (hODE x (hJ x hx')) (hP x hx').le
  have hW₀ : W x₀ = 0 := by simp only [W, h₁, zero_mul, sub_self, Real.sin_zero, mul_zero, add_zero]
  have hQc : ContinuousOn Q J := fun x hx => (hQd x hx).continuousAt.continuousWithinAt
  have hQdiff : DifferentiableOn ℝ Q (interior J) :=
    fun x hx => (hQd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hQle : Q y ≤ Q x₀ := by
    rcases le_total x₀ y with hxy | hyx
    · have hAnti := antitoneOn_of_deriv_nonpos (convex_Icc l r) hQc hQdiff ?_
      · exact hAnti hxJ hyJ hxy
      · intro x hx
        have hx' : x ∈ J := interior_subset hx
        have hx₀x : x₀ ≤ x := by simpa only [l, min_eq_left hxy] using hx'.1
        have hneg := hWanti hxJ hx' hx₀x
        rw [hW₀] at hneg
        rw [(hQd x hx').deriv]
        exact div_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)
    · have hMono := monotoneOn_of_deriv_nonneg (convex_Icc l r) hQc hQdiff ?_
      · exact hMono hyJ hxJ hyx
      · intro x hx
        have hx' : x ∈ J := interior_subset hx
        have hxx₀ : x ≤ x₀ := by simpa only [r, max_eq_left hyx] using hx'.2
        have hpos := hWanti hx' hxJ hxx₀
        rw [hW₀] at hpos
        rw [(hQd x hx').deriv]
        exact div_nonneg hpos (sq_nonneg _)
  have hQ₀ : Q x₀ = H x₀ := by simp only [Q, P, sub_self, Real.cos_zero, div_one]
  rw [hQ₀] at hQle
  have hQlt : H y / P y < 0 := hQle.trans_lt h₀
  simpa only [zero_mul] using (div_lt_iff₀ (hP y hyJ)).mp hQlt
theorem pi_lt_length_of_negative {a b : ℝ} (hab : a < b) {H : ℝ → ℝ}
    (hC : ContinuousOn H (Icc a b)) (ha : 0 < H a) (hb : 0 < H b)
    (hD : DifferentiableOn ℝ H (Ioo a b)) (hD₂ : DifferentiableOn ℝ (deriv H) (Ioo a b))
    (hODE : ∀ x ∈ Ioo a b, deriv (deriv H) x + H x ≤ 0)
    (hNeg : ∃ x ∈ Ioo a b, H x < 0) : Real.pi < b - a := by
  by_contra! hLen
  obtain ⟨x, hx, hneg⟩ := hNeg
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hC
  have h₀ : H x₀ < 0 := (hmin (show x ∈ Icc a b from Ioo_subset_Icc_self hx)).trans_lt hneg
  have hx₀I : x₀ ∈ Ioo a b := by
    constructor
    · exact lt_of_le_of_ne hx₀.1 (fun he => ha.not_ge (by rw [he]; exact h₀.le))
    · exact lt_of_le_of_ne hx₀.2 (fun he => hb.not_ge (by rw [← he]; exact h₀.le))
  have h₁ : deriv H x₀ = 0 := (hmin.isLocalMin (mem_of_superset (isOpen_Ioo.mem_nhds hx₀I)
    Ioo_subset_Icc_self)).deriv_eq_zero
  have hHalf : x₀ - a ≤ Real.pi / 2 ∨ b - x₀ ≤ Real.pi / 2 := by
    by_contra! h
    linarith only [h.1, h.2, hLen]
  obtain ⟨y, hy, hy0, hyN⟩ : ∃ y ∈ Ioo a b, H y = 0 ∧ |y - x₀| < Real.pi / 2 := by
    rcases hHalf with hL | hR
    · have hCont : ContinuousOn H (Icc a x₀) := hC.mono (Icc_subset_Icc_right hx₀.2)
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx₀.1 hCont (show (0 : ℝ) ∈ Icc (H x₀) (H a) from ⟨h₀.le, ha.le⟩)
      have hay : a < y := lt_of_le_of_ne hy.1 (fun he => ha.ne' (by rw [he]; exact hy0))
      exact ⟨y, ⟨hay, hy.2.trans_lt hx₀I.2⟩, hy0, by
        rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]
        linarith only [hL, hay]⟩
    · have hCont : ContinuousOn H (Icc x₀ b) := hC.mono (Icc_subset_Icc_left hx₀.1)
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx₀.2 hCont (show (0 : ℝ) ∈ Icc (H x₀) (H b) from ⟨h₀.le, hb.le⟩)
      have hyb : y < b := lt_of_le_of_ne hy.2 (fun he => hb.ne' (by rw [← he]; exact hy0))
      exact ⟨y, ⟨hx₀I.1.trans_le hy.1, hyb⟩, hy0, by
        rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
        linarith only [hR, hyb]⟩
  exact (negative_of_stationary_within_half_pi hx₀I hy hD hD₂ hODE h₀ h₁ hyN).ne hy0
theorem exists_negative_of_zero_arcsine_moment {a b : ℝ} (hab : a < b) {H : ℝ → ℝ}
    (hC : ContinuousOn H (Icc a b)) (ha : 0 < H a)
    (hI : IntegrableOn (fun y => H y / Real.sqrt ((y - a) * (b - y))) (Ioo a b))
    (hMoment : (∫ y in Ioo a b, H y / Real.sqrt ((y - a) * (b - y))) = 0) :
    ∃ x ∈ Ioo a b, H x < 0 := by
  by_contra! hNonneg
  let f := fun y => H y / Real.sqrt ((y - a) * (b - y))
  have hS : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] f := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioo a b) from measurableSet_Ioo)] with y hy
    exact div_nonneg (hNonneg y hy) (Real.sqrt_nonneg _)
  have hNear : H ⁻¹' Ioi 0 ∈ 𝓝[Icc a b] a :=
    (hC a ⟨le_rfl, hab.le⟩).tendsto (Ioi_mem_nhds ha)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.mp hNear
  let d := min ε (b - a)
  have hd : 0 < d := lt_min hε (sub_pos.mpr hab)
  have hsub : Ioo a (a + d) ⊆ Ioo a b := by
    intro y hy
    have hdb : d ≤ b - a := min_le_right _ _
    exact ⟨hy.1, by linarith only [hy.2, hdb]⟩
  have hsub_pos : Ioo a (a + d) ⊆ Function.support f ∩ Ioo a b := by
    intro y hy
    have hyb := hsub hy
    have hyBall : y ∈ Metric.ball a ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      have hdε : d ≤ ε := min_le_left _ _
      linarith only [hy.2, hdε]
    have hHy : 0 < H y := hεsub ⟨hyBall, Ioo_subset_Icc_self hyb⟩
    have hWeight : 0 < Real.sqrt ((y - a) * (b - y)) :=
      Real.sqrt_pos_of_pos (mul_pos (sub_pos.mpr hyb.1) (sub_pos.mpr hyb.2))
    exact ⟨(div_pos hHy hWeight).ne', hyb⟩
  have hsupp : 0 < (volume : Measure ℝ) (Function.support f ∩ Ioo a b) := by
    refine lt_of_lt_of_le ?_ (measure_mono hsub_pos)
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    linarith only [hd]
  have hp : 0 < ∫ y in Ioo a b, f y := (setIntegral_pos_iff_support_of_nonneg_ae hS hI).mpr hsupp
  exact hp.ne' hMoment
theorem pi_lt_length_of_zero_arcsine_moment {a b : ℝ} (hab : a < b) {H : ℝ → ℝ}
    (hC : ContinuousOn H (Icc a b)) (ha : 0 < H a) (hb : 0 < H b)
    (hD : DifferentiableOn ℝ H (Ioo a b)) (hD₂ : DifferentiableOn ℝ (deriv H) (Ioo a b))
    (hODE : ∀ x ∈ Ioo a b, deriv (deriv H) x + H x ≤ 0)
    (hI : IntegrableOn (fun y => H y / Real.sqrt ((y - a) * (b - y))) (Ioo a b))
    (hMoment : (∫ y in Ioo a b, H y / Real.sqrt ((y - a) * (b - y))) = 0) : Real.pi < b - a :=
  pi_lt_length_of_negative hab hC ha hb hD hD₂ hODE (exists_negative_of_zero_arcsine_moment hab hC ha hI hMoment)
theorem pi_lt_length_and_end_cos_of_exterior {a b : ℝ} (hab : a < b) {R Q : ℝ → ℝ}
    (hR : ContinuousOn R (Icc a b)) (ha : 0 < R a) (hb : 0 < R b)
    (hI : IntegrableOn (fun y => R y / Real.sqrt ((y - a) * (b - y))) (Ioo a b))
    (hMoment : (∫ y in Ioo a b, R y / Real.sqrt ((y - a) * (b - y))) = 0)
    (hQ : ContinuousOn Q (Icc a b)) (hQa : 0 ≤ Q a) (hQb : 0 ≤ Q b)
    (hD : DifferentiableOn ℝ Q (Ioo a b)) (hD₂ : DifferentiableOn ℝ (deriv Q) (Ioo a b))
    (hODE : ∀ x ∈ Ioo a b, 0 ≤ deriv (deriv Q) x + Q x)
    (hWeld : ∀ y ∈ Ioo a b, R y = 2 * Real.cos y - Q y) :
    Real.pi < b - a ∧ 0 < Real.cos a ∧ 0 < Real.cos b := by
  let F := fun y : ℝ => 2 * Real.cos y - Q y
  let F' := fun y : ℝ => -(2 * Real.sin y) - deriv Q y
  have hOpen : EqOn R F (Ioo a b) := hWeld
  have hClosed : EqOn R F (Icc a b) :=
    hOpen.of_subset_closure hR ((continuous_const.mul Real.continuous_cos).continuousOn.sub hQ)
      Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
  have hFD (y : ℝ) (hy : y ∈ Ioo a b) : HasDerivAt R (F' y) y := by
    have hQd := (hD.differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt
    have hd := ((Real.hasDerivAt_cos y).const_mul (2 : ℝ)).fun_sub hQd
    have hF : HasDerivAt F (F' y) y := by simpa only [F, F', mul_neg] using hd
    exact hF.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hy) hOpen)
  have hD' : EqOn (deriv R) F' (Ioo a b) := fun y hy => (hFD y hy).deriv
  have hFD₂ (y : ℝ) (hy : y ∈ Ioo a b) :
      HasDerivAt (deriv R) (-(2 * Real.cos y) - deriv (deriv Q) y) y := by
    have hQdd := (hD₂.differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt
    have hSecond : HasDerivAt F' (-(2 * Real.cos y) - deriv (deriv Q) y) y :=
      (((Real.hasDerivAt_sin y).const_mul (2 : ℝ)).neg).fun_sub hQdd
    exact hSecond.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hy) hD')
  have hRa := hClosed (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
  have hRb := hClosed (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
  change R a = 2 * Real.cos a - Q a at hRa
  change R b = 2 * Real.cos b - Q b at hRb
  refine ⟨?_, by linarith only [ha, hRa, hQa], by linarith only [hb, hRb, hQb]⟩
  refine pi_lt_length_of_zero_arcsine_moment hab hR ha hb
    (fun y hy => (hFD y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hFD₂ y hy).differentiableAt.differentiableWithinAt) ?_ hI hMoment
  intro y hy
  rw [(hFD₂ y hy).deriv, hWeld y hy]
  linarith only [hODE y hy]
end Krzyz.CapSturmComparison
end Replay_CapSturmComparison
noncomputable section Replay_ActualCapLengthComparison
namespace Krzyz.Proofs.ActualSourceCapChart
open Set MeasureTheory
open AtomMotion BoundaryClosed BoundaryCapMap BoundaryVariation
theorem Signs.physical_width_and_end_cos_of_exterior {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {p : Shape ι} {i : ι} {a b c : ℝ} (H : Signs n p i a b c)
    (hn : 0 < n) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ j, 0 < p.2 j) (hSite : Function.Injective fun j => site (p.1 j))
    (Q : ℝ → ℝ) :
    let q := (n : ℝ)
    let α := q * boundaryAngle q p a
    let β := q * boundaryAngle q p b
    let v := seamVariationTrace n hn p hp a b
    ContinuousOn Q (Icc α β) → 0 ≤ Q α → 0 ≤ Q β →
    DifferentiableOn ℝ Q (Ioo α β) → DifferentiableOn ℝ (deriv Q) (Ioo α β) →
    (∀ x ∈ Ioo α β, 0 ≤ deriv (deriv Q) x + Q x) →
    (∀ y ∈ Ioo α β, 2 * lineTraceOperator v y = 2 * Real.cos y - Q y) →
    Real.pi < β - α ∧ 0 < Real.cos α ∧ 0 < Real.cos β := by
  dsimp only
  intro hQ hQa hQb hD hD₂ hODE hWeld
  let q := (n : ℝ)
  let α := q * boundaryAngle q p a
  let β := q * boundaryAngle q p b
  let v := seamVariationTrace n hn p hp a b
  obtain ⟨hab, _, _, _, A0, hA0, _, _, hLoad, ha, hb⟩ :=
    H.exists_variation_arcsine_data hn hMax hp hSite
  let R := fun y : ℝ => 2 * (A0 y).re
  have hRC : Continuous R := continuous_const.mul (Complex.continuous_re.comp hA0)
  have hRposA : 0 < R α := mul_pos (by norm_num) ha
  have hRposB : 0 < R β := mul_pos (by norm_num) hb
  have hInt := RightHalfPlaneVerticalIntegral.integrableOn_div_arcsine_of_continuousOn
    hab hRC.continuousOn
  have h0 := (H.lineVariation_arcsine_moments_eq_zero hn hMax hp hSite).1
  change (∫ y : ℝ in Ioo α β, lineTraceOperator v y / Real.sqrt ((y - α) * (β - y))) = 0 at h0
  have hMoment : (∫ y : ℝ in Ioo α β, R y / Real.sqrt ((y - α) * (β - y))) = 0 := by
    calc
      _ = 2 * (∫ y : ℝ in Ioo α β, lineTraceOperator v y / Real.sqrt ((y - α) * (β - y))) := by
        rw [← MeasureTheory.integral_const_mul]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (show MeasurableSet (Ioo α β) from measurableSet_Ioo)]
          with y hy
        dsimp only [R]
        rw [hLoad y hy, mul_div_assoc]
      _ = 0 := by rw [h0, mul_zero]
  refine CapSturmComparison.pi_lt_length_and_end_cos_of_exterior hab hRC.continuousOn
    hRposA hRposB hInt hMoment hQ hQa hQb hD hD₂ hODE ?_
  intro y hy
  dsimp only [R]
  rw [hLoad y hy]
  exact hWeld y hy
end Krzyz.Proofs.ActualSourceCapChart
end Replay_ActualCapLengthComparison
noncomputable section Replay_ActualDualAngular
namespace Krzyz.Proofs.ActualDualAngular
open Complex Set Filter AtomMotion ContourAtomMotion ContourReflection
  RealDualOrigin RealDualSign RealDualPoles RealDualRepresentation SameDiskMaximizer
open scoped Topology ComplexConjugate
theorem angular_deriv_dual_neg {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {w : ℂ} (hw : ‖w‖ = 1) (hOff : ∀ i, site (p.1 i) ≠ w)
    (hPhase : phaseDeriv n p w ≠ 0) :
    ((I*w/(n:ℂ)) * deriv (fun z => initialY n p z + initialR n p z) w).re < 0 := by
  classical
  let hFinite := RealPhaseZeroSet.phase_zeros_finite n p
  let Z := hFinite.toFinset
  have hZ (z : ℂ) : z ∈ Z ↔ (∀ i, site (p.1 i) ≠ z) ∧ phaseDeriv n p z = 0 :=
    Set.Finite.mem_toFinset hFinite
  let a (i : ↥Z) : ℂ := i
  let B : Set ℂ := Set.range fun i => site (p.1 i)
  let F (z : ℂ) := initialY n p z + initialR n p z
  let D (z : ℂ) := I*F z
  have hClass (i : ↥Z) : ‖a i‖ = 1 ∧ (∀ j, site (p.1 j) ≠ a i) ∧
      analyticOrderAt (phaseDeriv n p) (a i) = 1 := by
    obtain ⟨ha,hz⟩ := (hZ (a i)).mp i.property
    obtain ⟨hN,hSimple⟩ :=
      ActualPhaseCrossings.unit_and_simple_of_actual_phase_zero n hn p hMax hMass hSite ha hz
    exact ⟨hN,ha,hSimple⟩
  choose m K H hm hCoeff hH hPole using fun i : ↥Z =>
    positive_dual_pole_at_simple_phase n hn p hMax hMass hSite (hClass i).1
      (unit_reflection (hClass i).1) (hClass i).2.1 (hClass i).2.2
  have hB : B.Finite := Set.finite_range _
  have hFixed (z : ℂ) (hz : z ∈ B) : reflect z = z := by
    obtain ⟨i,rfl⟩ := hz
    exact unit_reflection (norm_site _)
  have hAux (z : ℂ) (hz : z ∈ B) :
      ∃ U : ℂ → ℂ, AnalyticAt ℂ U z ∧ D =ᶠ[𝓝[≠] z] U := by
    obtain ⟨i,rfl⟩ := hz
    obtain ⟨R,hR,hEq⟩ := initialR_extension_at_atom n hn p hMass hSite i
    refine ⟨fun z => I*(initialY n p z + R z),?_,?_⟩
    · exact analyticAt_const.mul ((analyticAt_initialY n p (Complex.exp_ne_zero _)).add hR)
    · exact hEq.mono fun _ hz => by simp [D,F,hz]
  have hAtom (z : ℂ) (hz : z ∉ B) (i : ι) : site (p.1 i) ≠ z :=
    fun he => hz ⟨i,he⟩
  have hPhaseNZ (z : ℂ) (hz : z ∉ B) (hza : ∀ i, a i ≠ z) : phaseDeriv n p z ≠ 0 := by
    intro he
    exact hza ⟨z,(hZ z).mpr ⟨hAtom z hz,he⟩⟩ rfl
  have hReg (z : ℂ) (hz0 : z ≠ 0) (hza : ∀ i, a i ≠ z) (hzB : z ∉ B) :
      AnalyticAt ℂ D z := by
    have hAng : AnalyticAt ℂ (fun z : ℂ => I*z/(n:ℂ)) z :=
      (analyticAt_const.mul analyticAt_id).div_const
    have hR : AnalyticAt ℂ (initialR n p) z :=
      (hAng.mul (StationaryPhaseFlow.analyticAt_variation n p hz0).deriv).div
        (MixedContourPhaseZeros.analyticAt_phaseDeriv_off_atoms n p (hAtom z hzB))
        (hPhaseNZ z hzB hza)
    exact analyticAt_const.mul ((analyticAt_initialY n p hz0).add hR)
  have hRef (z : ℂ) (hz0 : z ≠ 0) (_ : ∀ i, a i ≠ z) (hzB : z ∉ B) :
      conj (D (reflect z)) = -D z := by
    simp only [D,F,map_mul,conj_I,map_add,initialY_reflected,
      initialR_reflected n hn p hz0 (hAtom z hzB),neg_mul]
  obtain ⟨U,hU,hU0,hUe⟩ := dual_origin_extension n hn p hMax hMass
  obtain ⟨hRepresent,hValue⟩ := representation_of_finite_anti_reflected_poles
    a (fun i => (hClass i).1) Subtype.val_injective m K hCoeff B hB hFixed D hAux hReg hRef
    ⟨U,hU,by rw [hU0,Complex.conj_ofReal],hUe⟩ (fun i => ⟨H i,hH i,hPole i⟩)
  have hmPos : ∃ i, 0 < m i := by
    have hCoeffPos : 0 < (coeff n (diskFunction p)).re := by
      rw [hMax.2.2,Complex.ofReal_re]
      exact globalMaximizer_coeff_pos (Nat.pos_of_ne_zero hn) hMax.1
    have hValueReal := congrArg Complex.re (hValue U hU hUe)
    rw [hU0,Complex.ofReal_re,Complex.re_sum] at hValueReal
    simp only [Complex.ofReal_re] at hValueReal
    by_contra! he
    exact (not_lt_of_ge (Finset.sum_nonpos fun i _ => he i)) (hValueReal ▸ hCoeffPos)
  have hw0 : w ≠ 0 := by intro e; simp [e] at hw
  have haw (i : ↥Z) : a i ≠ w := by
    intro he
    have hwZ : w ∈ Z := by rw [← he]; exact i.property
    exact hPhase ((hZ w).mp hwZ).2
  have hwB : w ∉ B := fun ⟨i,he⟩ => hOff i he
  have hNear : F =ᶠ[𝓝 w] fun z => ∑ i, (-I)*((m i : ℂ)*RealDualSign.kernel (a i) z) := by
    have hNotPole : ∀ᶠ z in 𝓝 w, ∀ i, a i ≠ z :=
      eventually_all.mpr fun i => (eventually_ne_nhds (haw i).symm).mono fun _ he => he.symm
    filter_upwards [eventually_ne_nhds hw0,hNotPole,hB.isClosed.isOpen_compl.mem_nhds hwB]
      with z hz0 hza hzB
    rw [← Finset.mul_sum,← hRepresent z hz0 hza hzB]
    dsimp [D]
    rw [← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  exact angular_sum_neg a m hn hw (fun i => (hClass i).1) haw hm hmPos hNear
end Krzyz.Proofs.ActualDualAngular
end Replay_ActualDualAngular
noncomputable section Replay_BoundaryActualExteriorAngular
namespace Krzyz.Proofs.BoundaryActualExteriorAngular
open Complex AtomMotion ContourAtomMotion SameDiskMaximizer RealDualOrigin ActualDualAngular
theorem hasDerivAt_re_site {F : ℂ → ℂ} {θ : ℝ}
    (hF : AnalyticAt ℂ F (site θ)) :
    HasDerivAt (fun t => (F (site t)).re) ((I*site θ*deriv F (site θ)).re) θ := by
  have hReal : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) θ := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := θ))
  have hSite : HasDerivAt site (site θ*I) θ := by
    simpa only [site,one_mul] using! (hReal.mul_const I).cexp
  have h := hF.differentiableAt.hasDerivAt.scomp θ hSite
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ h).congr_deriv ?_
  change ((site θ*I)*deriv F (site θ)).re = _
  rw [mul_comm (site θ) I]
theorem actual_angular_weld_data {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {θ : ℝ} (hOff : ∀ i, site (p.1 i) ≠ site θ)
    (hPhase : phaseDeriv n p (site θ) ≠ 0) :
    let d := fun t => (n : ℝ) * (phaseDeriv n p (site t)).re
    let V := fun t => (StationaryPhasePolynomial.variation n p (site t)).re
    let Y := fun t => (initialY n p (site t)).re
    let R := fun t => (initialR n p (site t)).re
    HasDerivAt V (d θ*R θ) θ ∧
      HasDerivAt Y (d θ*V θ) θ ∧ deriv (fun t => Y t+R t) θ < 0 := by
  dsimp only
  let w := site θ
  let V := StationaryPhasePolynomial.variation n p
  let Y := initialY n p
  let R := initialR n p
  let d := phaseDeriv n p w
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hV := StationaryPhaseFlow.analyticAt_variation n p hw
  have hY := analyticAt_initialY n p hw
  have hR : AnalyticAt ℂ R w := by
    have hAngular : AnalyticAt ℂ (fun z : ℂ => I*z/(n : ℂ)) w :=
      (analyticAt_const.mul analyticAt_id).div_const
    exact (hAngular.mul hV.deriv).div
      (MixedContourPhaseZeros.analyticAt_phaseDeriv_off_atoms n p hOff) hPhase
  have hd : d.im = 0 := by
    change (phaseDeriv n p (site θ)).im = 0
    rw [BoundaryTrace.phaseDeriv_site_eq_poisson,Complex.ofReal_im]
  have hRe (z : ℂ) : (((n:ℂ)*d)*z).re = (n:ℝ)*d.re*z.re := by
    simp [Complex.mul_re,Complex.mul_im,hd]
  have hScale (z : ℂ) : I*w*z = (n : ℂ) * ((I*w/(n : ℂ))*z) := by
    field_simp [hnC]
  have hEqV : (I*w/(n:ℂ))*deriv V w = d*R w := by
    change (I*w/(n:ℂ))*deriv V w = d*(((I*w/(n:ℂ))*deriv V w)/d)
    rw [mul_comm d,div_mul_cancel₀ _ hPhase]
  have hEqY : (I*w/(n:ℂ))*deriv Y w = d*V w :=
    (StationarySpatialDefect.angular_deriv_Y hn.ne' p hw).trans
      (stationary_slice n hn.ne' p hMax hMass hw hOff)
  have hDerV : HasDerivAt (fun t => (V (site t)).re) ((n:ℝ)*d.re*(R w).re) θ :=
    (hasDerivAt_re_site hV).congr_deriv (by rw [hScale,hEqV,← mul_assoc,hRe])
  have hDerY : HasDerivAt (fun t => (Y (site t)).re) ((n:ℝ)*d.re*(V w).re) θ :=
    (hasDerivAt_re_site hY).congr_deriv (by rw [hScale,hEqY,← mul_assoc,hRe])
  refine ⟨hDerV,hDerY,?_⟩
  have hF := hasDerivAt_re_site (hY.add hR : AnalyticAt ℂ (fun z => Y z + R z) w)
  have hNeg := angular_deriv_dual_neg n hn.ne' p hMax hMass hSite
    (norm_site θ) hOff hPhase
  have hSlope : deriv (fun t => (Y (site t)).re + (R (site t)).re) θ =
      (n:ℝ)*(((I*w/(n:ℂ))*deriv (fun z => Y z+R z) w).re) := by
    have he : (fun t => (Y (site t)).re + (R (site t)).re) =
        (fun t => (Y (site t) + R (site t)).re) :=
      funext fun _ => (Complex.add_re _ _).symm
    have hD := hF.deriv
    change deriv (fun t => (Y (site t) + R (site t)).re) θ =
      (I * w * deriv (fun z => Y z + R z) w).re at hD
    rw [he,hD]
    rw [hScale (deriv (fun z => Y z+R z) w)]
    simp
  rw [hSlope]
  exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn) hNeg
end Krzyz.Proofs.BoundaryActualExteriorAngular
end Replay_BoundaryActualExteriorAngular
noncomputable section Replay_BoundaryExteriorDifferential
namespace Krzyz.Proofs.BoundaryExteriorDifferential
open Filter
open scoped Topology
theorem deriv_deriv_add_pos_of_angular_dual {φ d V Y R g : ℝ → ℝ} {θ : ℝ}
    (hφ : ∀ᶠ t in 𝓝 θ, HasDerivAt φ (d t) t)
    (hd : ∀ᶠ t in 𝓝 θ, d t < 0)
    (hV : ∀ᶠ t in 𝓝 θ, HasDerivAt V (d t * R t) t)
    (hY : HasDerivAt Y (d θ * V θ) θ)
    (hg : ∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ g (φ t))
    (hg₂ : DifferentiableAt ℝ (deriv g) (φ θ))
    (hPull : (g ∘ φ) =ᶠ[𝓝 θ] V)
    (hDual : deriv (fun t => Y t + R t) θ < 0) :
    0 < deriv (deriv g) (φ θ) + g (φ θ) := by
  have hR : (deriv g ∘ φ) =ᶠ[𝓝 θ] R := by
    filter_upwards [hφ,hd,hV,hg,hPull.eventuallyEq_nhds] with t htφ htd htV htg hEq
    have hComp := htg.hasDerivAt.comp t htφ
    have h := hComp.deriv.symm.trans (hEq.deriv_eq.trans htV.deriv)
    change deriv g (φ t) = R t
    exact mul_right_cancel₀ htd.ne (h.trans (mul_comm _ _))
  have hRd : HasDerivAt R (deriv (deriv g) (φ θ) * d θ) θ :=
    (hg₂.hasDerivAt.comp θ hφ.self_of_nhds).congr_of_eventuallyEq hR.symm
  have hSlope := (hY.add hRd).deriv
  have hDual' : d θ * V θ + deriv (deriv g) (φ θ) * d θ < 0 := by
    rw [← hSlope]
    exact hDual
  have hNeg : d θ * (deriv (deriv g) (φ θ) + g (φ θ)) < 0 := by
    have he : g (φ θ) = V θ := hPull.self_of_nhds
    rw [he,mul_add]
    linarith [hDual']
  exact lt_of_not_ge fun h =>
    (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hd.self_of_nhds.le h)) hNeg
end Krzyz.Proofs.BoundaryExteriorDifferential
end Replay_BoundaryExteriorDifferential
noncomputable section Replay_BoundaryActualExteriorDifferential
namespace Krzyz.Proofs.BoundaryActualExteriorDifferential
open Complex Set Filter AtomMotion ContourAtomMotion BoundaryClosed BoundaryCapMap
  BoundaryVariation BoundaryActualExteriorAngular BoundaryExteriorDifferential
  SameDiskMaximizer RealDualOrigin
open scoped Topology
theorem exterior_line_deriv_deriv_add_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {p : Shape ι} {i : ι} {a b c : ℝ}
    (H : ActualSourceCapChart.Signs n p i a b c)
    (hn : 0 < n) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i)) {y : ℝ}
    (hy : y ∉ Icc ((n : ℝ)*boundaryAngle (n : ℝ) p a)
      ((n : ℝ)*boundaryAngle (n : ℝ) p b)) :
    let g := lineTraceOperator (seamVariationTrace n hn p hp a b)
    0 < deriv (deriv g) y + g y := by
  dsimp only
  let q := (n : ℝ)
  let B := fun t => q*boundaryAngle q p t
  let G := coordinate ((a+b)/2) n p
  let φ := fun t => (G (site t)).im
  let d := fun t => q*(phaseDeriv n p (site t)).re
  let V := fun t => (StationaryPhasePolynomial.variation n p (site t)).re
  let Y := fun t => (initialY n p (site t)).re
  let R := fun t => (initialR n p (site t)).re
  let g := lineTraceOperator (seamVariationTrace n hn p hp a b)
  let J := Ioo a c ∪ Ioo c b
  obtain ⟨θ,hθ,hcoord,_,_⟩ :=
    H.lineVariation_eq_source_exterior hn hMax hp hSite hy
  have hφy : φ θ = y := by
    have h := congrArg Complex.im hcoord
    simpa only [φ,G,Complex.mul_I_im,Complex.ofReal_re] using h
  have hCld (t : ℝ) (ht : t ∈ J) : t ∈ Icc a b := by
    obtain hl | hr := ht
    · exact ⟨hl.1.le,(hl.2.trans H.right_lt).le⟩
    · exact ⟨(H.left_lt.trans hr.1).le,hr.2.le⟩
  have hOff (t : ℝ) (ht : t ∈ J) (j : ι) : site (p.1 j) ≠ site t := by
    obtain hl | hr := ht
    · exact H.left_free t ⟨hl.1.le,hl.2⟩ j
    · exact H.right_free t ⟨hr.1,hr.2.le⟩ j
  have hSign (t : ℝ) (ht : t ∈ J) : (phaseDeriv n p (site t)).re < 0 := by
    obtain hl | hr := ht
    · exact H.left_neg t hl
    · exact H.right_neg t hr
  have hq : 0 < q := Nat.cast_pos.mpr hn
  have hSector (t : ℝ) (ht : t ∈ J) : site t ∈ sector ((a+b)/2) := by
    simpa only [site,Complex.ofReal_zero,zero_add] using
      (sector_and_rotatedLog_of_angle (x := 0) H.width (hCld t ht).1 (hCld t ht).2).1
  have hClosure (t : ℝ) (ht : t ∈ J) : site t ∈ closure (rightCap q p a b) := by
    rw [closure_rightCap_eq_closed_rectangle hq p hp (H.left_lt.trans H.right_lt)]
    refine ⟨(t,0),⟨hCld t ht,⟨le_rfl,zero_le_one⟩⟩,?_⟩
    simp only [capParam,BoundaryRadial.point,zero_mul,neg_zero,Real.exp_zero,
      Complex.ofReal_one,one_mul]
  have hReal (t : ℝ) (ht : t ∈ J) : (G (site t)).re = 0 :=
    coordinate_outer_ray_re_zero n hn p (hSector t ht)
  have hPhys (t : ℝ) (ht : t ∈ J) : G (site t) = (φ t : ℂ)*I := by
    apply Complex.ext
    · simp only [hReal t ht,Complex.mul_I_re,Complex.ofReal_im,neg_zero]
    · simp only [φ,Complex.mul_I_im,Complex.ofReal_re]
  let E := fun z : ℂ => Complex.exp (z*I)
  have hE : AnalyticAt ℂ E (θ : ℂ) :=
    (analyticAt_id.mul analyticAt_const).cexp'
  have hφA : AnalyticAt ℝ φ θ := by
    have hCoord : AnalyticAt ℂ G (E (θ : ℂ)) :=
      analyticAt_coordinate_off_sites n p (hSector θ hθ) (hOff θ hθ)
    have hComp : AnalyticAt ℂ (fun z : ℂ => G (E z)) (θ : ℂ) := hCoord.comp hE
    exact hComp.im_ofReal
  have hVA : AnalyticAt ℝ V θ := by
    have hw0 : site θ ≠ 0 := Complex.exp_ne_zero _
    let P := StationaryPhasePolynomial.variation n p
    have hVar : AnalyticAt ℂ P (E (θ : ℂ)) :=
      StationaryPhaseFlow.analyticAt_variation n p hw0
    have hComp : AnalyticAt ℂ (fun z : ℂ => P (E z)) (θ : ℂ) := hVar.comp hE
    exact hComp.re_ofReal
  have hNear : ∀ᶠ t in 𝓝 θ, t ∈ J :=
    (isOpen_Ioo.union isOpen_Ioo).mem_nhds hθ
  have hOutside : ∀ᶠ t in 𝓝 θ, φ t ∉ Icc (B a) (B b) := by
    have hy' : φ θ ∉ Icc (B a) (B b) := by rw [hφy]; exact hy
    exact hφA.continuousAt.tendsto.eventually
      (isClosed_Icc.isOpen_compl.mem_nhds hy')
  have hPull : (g ∘ φ) =ᶠ[𝓝 θ] V := by
    filter_upwards [hNear,hOutside] with t ht htOut
    obtain ⟨u,hu,huF,huValue,_⟩ := H.lineVariation_eq_source_exterior hn hMax hp hSite htOut
    obtain ⟨hPos,hA,hB⟩ := H.radii hn.ne' hp
    have hEq : site t = site u :=
      rightCap_axis_preimage_unique n hn p hp i H.width hPos hA hB
        ⟨H.left_lt,H.right_lt⟩ H.center H.left_free H.right_free H.left_neg H.right_neg
        (hClosure t ht) (hClosure u hu) (hOff t ht i).symm (hOff u hu i).symm
        (hReal t ht) ((hPhys t ht).trans huF.symm)
    change g (φ t) = (StationaryPhasePolynomial.variation n p (site t)).re
    rw [hEq]
    exact huValue
  have hφD : ∀ᶠ t in 𝓝 θ, HasDerivAt φ (d t) t :=
    hNear.mono fun t ht => hasDerivAt_coordinate_im_outer_arc n hn p H.width
      (hCld t ht) (hOff t ht)
  have hd : ∀ᶠ t in 𝓝 θ, d t < 0 :=
    hNear.mono fun t ht => mul_neg_of_pos_of_neg hq (hSign t ht)
  have hAngular (t : ℝ) (ht : t ∈ J) :=
    actual_angular_weld_data n hn p hMax hp hSite (hOff t ht)
      (fun he => (ne_of_lt (hSign t ht)) (by rw [he,Complex.zero_re]))
  have hVD : ∀ᶠ t in 𝓝 θ, HasDerivAt V (d t*R t) t :=
    hNear.mono fun t ht => (hAngular t ht).1
  have hgA : AnalyticAt ℝ g (φ θ) :=
    (analyticAt_comp_iff_of_deriv_ne_zero hφA
      (hφD.self_of_nhds.deriv.trans_ne hd.self_of_nhds.ne)).mp (hVA.congr hPull.symm)
  have hgD : ∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ g (φ t) :=
    (hφA.continuousAt.tendsto.eventually hgA.eventually_analyticAt).mono
      fun _ ht => ht.differentiableAt
  rw [← hφy]
  exact deriv_deriv_add_pos_of_angular_dual hφD hd hVD (hAngular θ hθ).2.1 hgD
    hgA.deriv.differentiableAt hPull (hAngular θ hθ).2.2
end Krzyz.Proofs.BoundaryActualExteriorDifferential
end Replay_BoundaryActualExteriorDifferential
noncomputable section Replay_BoundaryExteriorKernel
namespace Krzyz.Proofs.BoundaryExteriorKernel
open Filter Set MeasureTheory
open scoped Topology
theorem integrable_div_shift_pow {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ)
    {x δ : ℝ} (hδ : 0 < δ) (hsep : ∀ᵐ s ∂μ, δ ≤ |x-s|) (k : ℕ) :
    Integrable (fun s => f s / (x-s)^k) μ := by
  have hm : AEStronglyMeasurable (fun s => f s / (x-s)^k) μ :=
    (hf.aemeasurable.div
      (show Measurable (fun s : ℝ => (x-s)^k) by fun_prop).aemeasurable).aestronglyMeasurable
  apply (hf.norm.div_const (δ^k)).mono' hm
  filter_upwards [hsep] with s hs
  rw [norm_div,Real.norm_eq_abs ( ((x-s)^k) ),abs_pow]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (pow_le_pow_left₀ hδ.le hs k)
theorem hasDerivAt_div_shift_pow (k : ℕ) (a s x : ℝ) (hne : x-s ≠ 0) :
    HasDerivAt (fun t : ℝ => a/(t-s)^k)
      (-(k : ℝ)*a/(x-s)^(k+1)) x := by
  have h := (hasDerivAt_zpow (-(k : ℤ)) (x-s) (Or.inl hne)).comp x
    ((hasDerivAt_id' x).sub_const s)
  have hZ : HasDerivAt (fun t : ℝ => (t-s)^(-(k : ℤ)))
      (-(k : ℝ) * (x-s)^(-(k : ℤ)-1)) x := by
    simpa [Function.comp_def] using h
  have hExp : -(k : ℤ)-1 = -((k+1 : ℕ) : ℤ) := by omega
  have he : (fun t : ℝ => a/(t-s)^k) = fun t => a * (t-s)^(-(k : ℤ)) := by
    funext t
    simp only [div_eq_mul_inv,zpow_neg,zpow_natCast]
  rw [he]
  apply (hZ.const_mul a).congr_deriv
  rw [hExp,zpow_neg,zpow_natCast,div_eq_mul_inv]
  ring
theorem hasDerivAt_integral_div_shift_pow {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) {x δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ᵐ s ∂μ, δ ≤ |x-s|) (k : ℕ) :
    HasDerivAt (fun t : ℝ => ∫ s, f s / (t-s)^k ∂μ)
      (∫ s, -(k : ℝ)*f s/(x-s)^(k+1) ∂μ) x := by
  let B := Metric.ball x (δ/2)
  let F (t s : ℝ) := f s/(t-s)^k
  let F' (t s : ℝ) := -(k : ℝ)*f s/(t-s)^(k+1)
  let bound (s : ℝ) := (k : ℝ)*‖f s‖/(δ/2)^(k+1)
  have hhalf : 0 < δ/2 := half_pos hδ
  have hnear : B ∈ 𝓝 x := Metric.ball_mem_nhds _ hhalf
  have hDist (s : ℝ) (hs : δ ≤ |x-s|) (t : ℝ) (ht : t ∈ B) : δ/2 ≤ |t-s| := by
    have ht' : |t-x| < δ/2 := by simpa [B,Metric.mem_ball,Real.dist_eq] using ht
    have htri : |x-s| ≤ |x-t| + |t-s| := abs_sub_le x t s
    rw [abs_sub_comm x t] at htri
    linarith
  have hF (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (hf.aemeasurable.div
      (show Measurable (fun s : ℝ => (t-s)^k) by fun_prop).aemeasurable).aestronglyMeasurable
  have hF' : AEStronglyMeasurable (F' x) μ :=
    ((hf.const_mul (-(k : ℝ))).aemeasurable.div
      (show Measurable (fun s : ℝ => (x-s)^(k+1)) by fun_prop).aemeasurable).aestronglyMeasurable
  have hB : Integrable bound μ := (hf.norm.const_mul _).div_const _
  have hBound : ∀ᵐ s ∂μ, ∀ t ∈ B, ‖F' t s‖ ≤ bound s := by
    filter_upwards [hsep] with s hs t ht
    have hd := hDist s hs t ht
    dsimp [F',bound]
    rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg k),abs_pow]
    exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg k) (abs_nonneg (f s)))
      (by positivity) (pow_le_pow_left₀ hhalf.le hd _)
  have hDeriv : ∀ᵐ s ∂μ, ∀ t ∈ B, HasDerivAt (fun t => F t s) (F' t s) t := by
    filter_upwards [hsep] with s hs t ht
    have hne : t-s ≠ 0 := abs_pos.mp (hhalf.trans_le (hDist s hs t ht))
    exact hasDerivAt_div_shift_pow k (f s) s t hne
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnear
    (Eventually.of_forall hF) (integrable_div_shift_pow hf hδ hsep k)
    hF' hBound hB hDeriv).2
theorem deriv_deriv_integral_inverse_square {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) {x δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ᵐ s ∂μ, δ ≤ |x-s|) :
    deriv (deriv (fun t : ℝ => ∫ s, f s/(t-s)^2 ∂μ)) x =
      ∫ s, 6*f s/(x-s)^4 ∂μ := by
  let F (t : ℝ) := ∫ s, f s/(t-s)^2 ∂μ
  let G (t : ℝ) := ∫ s, (-2 : ℝ)*f s/(t-s)^3 ∂μ
  have hEq : deriv F =ᶠ[𝓝 x] G := by
    filter_upwards [Metric.ball_mem_nhds x (half_pos hδ)] with t ht
    have ht' : |t-x| < δ/2 := by simpa [Metric.mem_ball,Real.dist_eq] using ht
    have htSep : ∀ᵐ s ∂μ, δ/2 ≤ |t-s| := by
      filter_upwards [hsep] with s hs
      have htri := abs_sub_le x t s
      rw [abs_sub_comm x t] at htri
      linarith
    exact (hasDerivAt_integral_div_shift_pow hf (half_pos hδ) htSep 2).deriv
  have hG : HasDerivAt G (∫ s, 6*f s/(x-s)^4 ∂μ) x := by
    have h : HasDerivAt G (∫ s, (-3 : ℝ)*((-2 : ℝ)*f s)/(x-s)^4 ∂μ) x :=
      hasDerivAt_integral_div_shift_pow (hf.const_mul (-2 : ℝ)) hδ hsep 3
    apply h.congr_deriv
    exact integral_congr_ae (Eventually.of_forall fun s => by ring)
  exact hEq.deriv_eq.trans hG.deriv
end Krzyz.Proofs.BoundaryExteriorKernel
end Replay_BoundaryExteriorKernel
noncomputable section Replay_BoundaryExteriorMajorant
namespace Krzyz.Proofs.BoundaryExteriorMajorant
open Filter Set MeasureTheory BoundaryExteriorKernel BoundaryPeriodizedKernel
theorem inverse_pow_le_reference {T δ C x s : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hC : 0 ≤ C)
    (j : ℤ) (hclose : |x-s| ≤ C) (hsep : δ ≤ |x+j*T-s|) (m : ℕ) :
    let K := (1+(C+T/2)/δ)/T
    1 / |x+j*T-s|^(2+m) ≤ ((K^2)/(δ^m)) * (1 / ((j : ℝ)+1/2)^2) := by
  dsimp only
  let r := |x+j*T-s|
  let A := C+T/2
  let K := (1+A/δ)/T
  have hA : 0 ≤ A := add_nonneg hC (by positivity)
  have hK : 0 < K := div_pos (add_pos_of_pos_of_nonneg one_pos (div_nonneg hA hδ.le)) hT
  have hhalf : (j : ℝ)+1/2 ≠ 0 := by
    intro h
    have h' : ((2*j+1 : ℤ) : ℝ) = 0 := by push_cast; linarith
    have : 2*j+1 = 0 := by exact_mod_cast h'
    omega
  have htri : |(j : ℝ)| * T ≤ r+C := by
    have h := abs_sub_le (x+j*T-s) 0 (x-s)
    rw [show x+j*T-s-(x-s) = j*T by ring,abs_mul,abs_of_pos hT,
      sub_zero,zero_sub,abs_neg] at h
    exact h.trans (add_le_add le_rfl hclose)
  have hshiftMul : |(j : ℝ)+1/2| * T ≤ (1+A/δ)*r := by
    calc
      _ ≤ (|(j : ℝ)|+1/2)*T := by
        apply mul_le_mul_of_nonneg_right _ hT.le
        simpa only [abs_of_nonneg (show 0 ≤ (1:ℝ)/2 by norm_num)] using abs_add_le (j : ℝ) (1/2)
      _ ≤ r+A := by dsimp [A]; linarith
      _ ≤ (1+A/δ)*r := by
        have h := mul_le_mul_of_nonneg_left hsep (div_nonneg hA hδ.le)
        rw [div_mul_cancel₀ _ hδ.ne'] at h
        linarith
  have hshift : |(j : ℝ)+1/2| ≤ K*r := by
    calc
      _ ≤ ((1+A/δ)*r)/T := (le_div_iff₀ hT).mpr hshiftMul
      _ = _ := by dsimp [K]; ring
  have hs : |(j : ℝ)+1/2|/K ≤ r := by
    apply (div_le_iff₀ hK).mpr
    simpa only [mul_comm] using hshift
  have hsq := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hK.le) hs 2
  have hp := pow_le_pow_left₀ hδ.le hsep m
  have hprod : (|(j : ℝ)+1/2|/K)^2 * δ^m ≤ r^(2+m) := by
    rw [pow_add]
    exact mul_le_mul hsq hp (by positivity) (by positivity)
  have hpositive : 0 < (|(j : ℝ)+1/2|/K)^2 * δ^m := by
    exact mul_pos (pow_pos (div_pos (abs_pos.mpr hhalf) hK) _) (pow_pos hδ _)
  have hu := one_div_le_one_div_of_le hpositive hprod
  change 1 / r^(2+m) ≤ (K^2/δ^m) * (1 / ((j : ℝ)+1/2)^2)
  refine hu.trans_eq ?_
  rw [div_pow,sq_abs]
  field_simp [hδ.ne',hhalf,hK.ne']
theorem summable_atom_period_envelope {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Summable (fun j : ι × ℤ => w j.1 * (1 / ((j.2 : ℝ)+1/2)^2)) := by
  have hs : Summable (fun j : ℤ => 1 / ((j : ℝ)+1/2)^2) := by
    have h := (inverse_square_integer (x := 1/2) (fun j hj => by
      have h' : ((2*j+1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      have : 2*j+1 = 0 := by exact_mod_cast h'
      omega)).1
    simpa only [add_comm] using h
  apply (summable_prod_of_nonneg (fun j => mul_nonneg (hw j.1) (by positivity))).mpr
  refine ⟨fun i => hs.mul_left (w i),?_⟩
  exact summable_of_hasFiniteSupport (Set.toFinite _)
theorem norm_integral_inverse_pow_le_envelope {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) {T δ C x : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hC : 0 ≤ C) (j : ℤ)
    (hclose : ∀ᵐ s ∂μ, |x-s| ≤ C) (hsep : ∀ᵐ s ∂μ, δ ≤ |x+j*T-s|) (m : ℕ) :
    let K := (1+(C+T/2)/δ)/T
    ‖∫ s, f s/(x+j*T-s)^(2+m) ∂μ‖ ≤
      (∫ s, ‖f s‖ ∂μ) * ((K^2/δ^m) * (1 / ((j : ℝ)+1/2)^2)) := by
  dsimp only
  let K := (1+(C+T/2)/δ)/T
  let A := (K^2/δ^m) * (1 / ((j : ℝ)+1/2)^2)
  let F (s : ℝ) := f s/(x+j*T-s)^(2+m)
  have hBound : ∀ᵐ s ∂μ, ‖F s‖ ≤ ‖f s‖ * A := by
    filter_upwards [hclose,hsep] with s hc hs
    change ‖f s/(x+j*T-s)^(2+m)‖ ≤ ‖f s‖ * A
    rw [norm_div,Real.norm_eq_abs ((x+j*T-s)^(2+m)),abs_pow,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (inverse_pow_le_reference hT hδ hC j hc hs m) (norm_nonneg _)
  have hDom := hf.norm.mul_const A
  have hF : Integrable F μ := hDom.mono'
    (hf.aemeasurable.div
      (show Measurable (fun s : ℝ => (x+j*T-s)^(2+m)) by fun_prop).aemeasurable).aestronglyMeasurable hBound
  change ‖∫ s, F s ∂μ‖ ≤ (∫ s, ‖f s‖ ∂μ)*A
  rw [← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hF.norm hDom hBound)
end Krzyz.Proofs.BoundaryExteriorMajorant
end Replay_BoundaryExteriorMajorant
noncomputable section Replay_BoundaryExteriorSeries
namespace Krzyz.Proofs.BoundaryExteriorSeries
open Filter Set
open scoped Topology
theorem deriv_deriv_tsum_add_pos {ι : Type*} [Nonempty ι]
    {x r : ℝ} (hr : 0 < r) {f f₁ f₂ : ι → ℝ → ℝ}
    {M₁ M₂ : ι → ℝ} (hM₁ : Summable M₁) (hM₂ : Summable M₂)
    (hSum : Summable fun i => f i x)
    (h₁ : ∀ i t, t ∈ Metric.ball x r → HasDerivAt (f i) (f₁ i t) t)
    (h₂ : ∀ i t, t ∈ Metric.ball x r → HasDerivAt (f₁ i) (f₂ i t) t)
    (hB₁ : ∀ i t, t ∈ Metric.ball x r → ‖f₁ i t‖ ≤ M₁ i)
    (hB₂ : ∀ i t, t ∈ Metric.ball x r → ‖f₂ i t‖ ≤ M₂ i)
    (hPos : ∀ i, 0 < f₂ i x + f i x) :
    let Q := fun t => ∑' i, f i t
    DifferentiableAt ℝ Q x ∧ DifferentiableAt ℝ (deriv Q) x ∧
      0 < deriv (deriv Q) x + Q x := by
  dsimp only
  have hx := Metric.mem_ball_self (x := x) hr
  have hDiff (t : ℝ) (ht : t ∈ Metric.ball x r) :
      HasDerivAt (fun t => ∑' i, f i t) (∑' i, f₁ i t) t :=
    hasDerivAt_tsum_of_isPreconnected hM₁ Metric.isOpen_ball (convex_ball _ _).isPreconnected
      h₁ hB₁ hx hSum ht
  have hEq : deriv (fun t => ∑' i, f i t) =ᶠ[𝓝 x] fun t => ∑' i, f₁ i t :=
    (show ∀ᶠ t in 𝓝 x, t ∈ Metric.ball x r from Metric.ball_mem_nhds x hr).mono
      (fun t ht => (hDiff t ht).deriv)
  have hSum₁ : Summable fun i => f₁ i x := Summable.of_norm_bounded hM₁ (fun i => hB₁ i x hx)
  have hSum₂ : Summable fun i => f₂ i x := Summable.of_norm_bounded hM₂ (fun i => hB₂ i x hx)
  have hDeriv₂ := hasDerivAt_tsum_of_isPreconnected hM₂ Metric.isOpen_ball
    (convex_ball _ _).isPreconnected h₂ hB₂ hx hSum₁ hx
  refine ⟨(hDiff x hx).differentiableAt,
    (hDeriv₂.congr_of_eventuallyEq hEq).differentiableAt,?_⟩
  rw [hEq.deriv_eq,hDeriv₂.deriv,← hSum₂.tsum_add hSum]
  let i₀ := Classical.choice (inferInstance : Nonempty ι)
  exact (hSum₂.add hSum).tsum_pos (fun i => (hPos i).le) i₀ (hPos i₀)
end Krzyz.Proofs.BoundaryExteriorSeries
end Replay_BoundaryExteriorSeries
noncomputable section Replay_BoundaryExteriorIntegralSeries
namespace Krzyz.Proofs.BoundaryExteriorSeries
open Filter Set MeasureTheory BoundaryExteriorKernel BoundaryExteriorMajorant
open scoped Topology
theorem exterior_integral_series_deriv_deriv_add_pos {ι : Type*} [Fintype ι]
    {T x r δ C : ℝ} (hT : 0 < T) (hr : 0 < r) (hδ : 0 < δ) (hC : 0 ≤ C)
    {μ : ι → Measure ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i, Integrable (f i) (μ i))
    {S : Set (ι × ℤ)} [Nonempty S]
    (hclose : ∀ j : S, ∀ y ∈ Metric.ball x r, ∀ᵐ s ∂μ j.1.1, |y-s| ≤ C)
    (hsep : ∀ j : S, ∀ y ∈ Metric.ball x r,
      ∀ᵐ s ∂μ j.1.1, δ ≤ |y+j.1.2*T-s|)
    (hPos : ∀ j : S,
      0 < (∫ s, 6*f j.1.1 s/(x+j.1.2*T-s)^4 ∂μ j.1.1) +
        (∫ s, f j.1.1 s/(x+j.1.2*T-s)^2 ∂μ j.1.1)) :
    let Q := fun y : ℝ => ∑' j : S, ∫ s, f j.1.1 s/(y+j.1.2*T-s)^2 ∂μ j.1.1
    DifferentiableAt ℝ Q x ∧ DifferentiableAt ℝ (deriv Q) x ∧
      (Summable fun j : S => ∫ s, f j.1.1 s/(x+j.1.2*T-s)^2 ∂μ j.1.1) ∧
      0 < deriv (deriv Q) x + Q x := by
  dsimp only
  let F (j : S) (y : ℝ) := ∫ s, f j.1.1 s/(y+j.1.2*T-s)^2 ∂μ j.1.1
  let F₁ (j : S) (y : ℝ) := ∫ s, (-2 : ℝ)*f j.1.1 s/(y+j.1.2*T-s)^3 ∂μ j.1.1
  let F₂ (j : S) (y : ℝ) := ∫ s, 6*f j.1.1 s/(y+j.1.2*T-s)^4 ∂μ j.1.1
  let K := (1+(C+T/2)/δ)/T
  let W (a : ℝ) (m : ℕ) (i : ι) :=
    (∫ s, ‖a*f i s‖ ∂μ i) * (K^2/δ^m)
  let M (a : ℝ) (m : ℕ) (j : S) :=
    W a m j.1.1 * (1 / ((j.1.2 : ℝ)+1/2)^2)
  have hM (a : ℝ) (m : ℕ) : Summable (M a m) := by
    have hW (i : ι) : 0 ≤ W a m i := mul_nonneg
      (integral_nonneg fun _ => norm_nonneg _) (by positivity)
    exact (summable_atom_period_envelope (W a m) hW).subtype S
  have hMajor (a : ℝ) (m : ℕ) (j : S) (y : ℝ) (hy : y ∈ Metric.ball x r) :
      ‖∫ s, a*f j.1.1 s/(y+j.1.2*T-s)^(2+m) ∂μ j.1.1‖ ≤ M a m j := by
    have h := norm_integral_inverse_pow_le_envelope ((hf j.1.1).const_mul a)
      hT hδ hC j.1.2 (hclose j y hy) (hsep j y hy) m
    simpa only [M,W,K,mul_assoc] using h
  have hSummable : Summable fun j : S => F j x := by
    apply Summable.of_norm_bounded (hM 1 0)
    intro j
    simpa only [F,one_mul,add_zero] using hMajor 1 0 j x (Metric.mem_ball_self hr)
  have hDeriv (j : S) (y : ℝ) (hy : y ∈ Metric.ball x r) :
      HasDerivAt (F j) (F₁ j y) y := by
    have h := hasDerivAt_integral_div_shift_pow (hf j.1.1) hδ (hsep j y hy) 2
    have hShift := (hasDerivAt_id' y).add_const ((j.1.2 : ℝ)*T)
    simpa [F,F₁,Function.comp_def] using! h.comp y hShift
  have hDeriv₂ (j : S) (y : ℝ) (hy : y ∈ Metric.ball x r) :
      HasDerivAt (F₁ j) (F₂ j y) y := by
    have h := hasDerivAt_integral_div_shift_pow ((hf j.1.1).const_mul (-2 : ℝ)) hδ (hsep j y hy) 3
    have hShift := (hasDerivAt_id' y).add_const ((j.1.2 : ℝ)*T)
    have h' : HasDerivAt (F₁ j)
        (∫ s, (-3 : ℝ)*((-2 : ℝ)*f j.1.1 s)/(y+j.1.2*T-s)^4 ∂μ j.1.1) y := by
      simpa [F₁,Function.comp_def] using! h.comp y hShift
    apply h'.congr_deriv
    exact integral_congr_ae (Eventually.of_forall fun s => by ring)
  obtain ⟨hQ,hQ',hStrict⟩ := deriv_deriv_tsum_add_pos hr (hM (-2) 1) (hM 6 2) hSummable hDeriv hDeriv₂
    (fun j y hy => hMajor (-2) 1 j y hy) (fun j y hy => hMajor 6 2 j y hy) hPos
  exact ⟨hQ,hQ',hSummable,hStrict⟩
end Krzyz.Proofs.BoundaryExteriorSeries
end Replay_BoundaryExteriorIntegralSeries
noncomputable section Replay_BoundaryActualExteriorSeries
namespace Krzyz.Proofs.BoundaryActualExteriorSeries
open Complex Filter Set MeasureTheory AtomMotion BoundaryClosed BoundaryCapMap
  BoundaryVariation BoundaryCapSupportPeriodization BoundaryCapVariationPeriodization
  BoundaryActualExteriorDifferential BoundaryExteriorKernel BoundaryExteriorLineTrace
  BoundaryExteriorSeries
open scoped Topology
theorem ae_separated_Icc {x a b : ℝ} (_hab : a ≤ b)
    (hx : x ∉ Icc a b) :
    ∃ δ > 0, ∀ᵐ s ∂(volume.restrict (Icc a b)), δ ≤ |x-s| := by
  by_cases h : x < a
  · refine ⟨a-x,sub_pos.mpr h,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [abs_of_nonpos (sub_nonpos.mpr (h.le.trans hs.1))]
    linarith [hs.1]
  · have hx' : b < x := lt_of_not_ge fun h' => hx ⟨le_of_not_gt h,h'⟩
    refine ⟨x-b,sub_pos.mpr hx',?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [abs_of_nonneg (sub_nonneg.mpr (hs.2.trans hx'.le))]
    linarith [hs.2]
theorem actual_exterior_series_data {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {cut : ℝ} {L R c : ι → ℝ}
    (hSigns : ∀ i, ActualSourceCapChart.Signs n p i (L i) (R i) (c i))
    (hInside : let q := (n : ℝ)
      let A := fun t => q*boundaryAngle q p t
      ∀ i, A cut < A (L i) ∧ A (R i) < A cut+2*Real.pi*q)
    (hSep : let A := fun t => (n : ℝ)*boundaryAngle (n : ℝ) p t
      ∀ i j, i ≠ j → A (R i) < A (L j) ∨ A (R j) < A (L i))
    (i : ι) {y : ℝ}
    (hy : y ∈ Icc ((n : ℝ)*boundaryAngle (n : ℝ) p (L i))
      ((n : ℝ)*boundaryAngle (n : ℝ) p (R i))) :
    let q := (n : ℝ)
    let A := fun t => q*boundaryAngle q p t
    let G := shiftedCut (2*Real.pi*q) (variationTrace n hn p hp) (A ∘ L) (A ∘ R)
    let Q := fun t => ∑' j : {j : ι × ℤ // j ≠ (i,0)}, lineTraceOperator (G j) t
    DifferentiableAt ℝ Q y ∧ DifferentiableAt ℝ (deriv Q) y ∧
      0 < Q y ∧ 0 < deriv (deriv Q) y + Q y := by
  dsimp only
  let q := (n : ℝ)
  let A := fun t => q*boundaryAngle q p t
  let T := 2*Real.pi*q
  let v := variationTrace n hn p hp
  let left := A ∘ L
  let right := A ∘ R
  let G := shiftedCut T v left right
  let S : Set (ι × ℤ) := {j | j ≠ (i,0)}
  let K (j : ι) := Icc (left j) (right j)
  let μ (j : ι) := (volume : Measure ℝ).restrict (K j)
  let w (j : ι) := seamVariationTrace n hn p hp (L j) (R j)
  let f (_ : ι) (t : ℝ) := -(Real.pi⁻¹)*v t
  have hT : 0 < T := by dsimp [T,q]; positivity
  have hq : 0 < q := Nat.cast_pos.mpr hn
  have hA : StrictMono A := fun _ _ ht =>
    mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp ht) hq
  have hOrder (j : ι) : left j < right j :=
    hA ((hSigns j).left_lt.trans (hSigns j).right_lt)
  have hIn (j : ι) : A cut < left j ∧ right j < A cut+T := hInside j
  have htIn (j : ι) {s : ℝ} (hs : s ∈ K j) : A cut < s ∧ s < A cut+T :=
    ⟨(hIn j).1.trans_le hs.1,hs.2.trans_lt (hIn j).2⟩
  letI : Nonempty S := ⟨⟨(i,1),fun h => one_ne_zero (congrArg Prod.snd h)⟩⟩
  obtain ⟨δ,hδ,huniform⟩ :=
    uniform_closed_lift_separation hT hIn hSep i
  have hId (j : S) : i ≠ j.1.1 ∨ j.1.2 ≠ 0 := by
    by_contra! h
    exact j.property (Prod.ext h.1.symm h.2)
  have hsep (j : S) (t : ℝ) (ht : t ∈ Metric.ball y (δ/2)) :
      ∀ᵐ s ∂μ j.1.1, δ/2 ≤ |t+j.1.2*T-s| := by
    have hty : |t-y| < δ/2 := by simpa [Metric.mem_ball,Real.dist_eq] using ht
    filter_upwards [ae_restrict_mem (μ := volume) (s := K j.1.1) measurableSet_Icc] with s hs
    have hFar := huniform j.1.1 j.1.2 (hId j) y hy s hs
    have htri := abs_sub_le (y+j.1.2*T-s) (t+j.1.2*T-s) 0
    rw [show y+j.1.2*T-s-(t+j.1.2*T-s) = -(t-y) by ring, abs_neg,sub_zero] at htri
    simp only [sub_zero] at htri
    linarith
  have hClose (j : S) (t : ℝ) (ht : t ∈ Metric.ball y (δ/2)) :
      ∀ᵐ s ∂μ j.1.1, |t-s| ≤ T+δ/2 := by
    have hty : |t-y| < δ/2 := by simpa [Metric.mem_ball,Real.dist_eq] using ht
    filter_upwards [ae_restrict_mem (μ := volume) (s := K j.1.1) measurableSet_Icc] with s hs
    have hys : |y-s| ≤ T := by
      have hy' := htIn i hy
      have hs' := htIn j.1.1 hs
      apply abs_le.mpr
      exact ⟨by linarith,by linarith⟩
    exact (abs_sub_le t y s).trans (by linarith)
  have hExterior (j : S) (t : ℝ) (ht : t ∈ Metric.ball y (δ/2)) :
      t+j.1.2*T ∉ K j.1.1 := by
    intro hs
    have hty : |t-y| < δ/2 := by simpa [Metric.mem_ball,Real.dist_eq] using ht
    have hFar := huniform j.1.1 j.1.2 (hId j) y hy _ hs
    rw [show y+j.1.2*T-(t+j.1.2*T) = -(t-y) by ring,abs_neg] at hFar
    linarith
  have hv := continuous_variationTrace n hn p hp
  have hvT := periodic_variationTrace n hn p hp
  obtain ⟨M,hM⟩ := (hvT.isBounded_of_continuous hT.ne' hv).exists_norm_le
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_range_self (0 : ℝ)))
  have hw (j : ι) : Measurable (w j) :=
    Measurable.ite measurableSet_Icc hv.measurable measurable_const
  have hwB (j : ι) (t : ℝ) : ‖w j t‖ ≤ M := by
    change ‖if t ∈ K j then v t else 0‖ ≤ M
    by_cases ht : t ∈ K j
    · rw [if_pos ht]
      exact hM _ (mem_range_self t)
    · simpa only [if_neg ht,norm_zero] using hM₀
  have hf (j : ι) : Integrable (f j) (μ j) := by
    have hi : IntegrableOn v (K j) :=
      IntegrableOn.of_bound measure_Icc_lt_top hv.measurable.aestronglyMeasurable M
        (Eventually.of_forall fun t => hM _ (mem_range_self t))
    exact hi.integrable.const_mul (-(Real.pi⁻¹))
  have hext (j : ι) (t : ℝ) (ht : t ∉ K j) :
      lineTraceOperator (w j) t = ∫ s, f j s/(t-s)^2 ∂μ j := by
    have hzero : ∀ᶠ z in 𝓝 t, w j z = 0 :=
      (show ∀ᶠ z in 𝓝 t, z ∈ (K j)ᶜ from isClosed_Icc.isOpen_compl.mem_nhds ht).mono fun z hz => by
        change (if z ∈ K j then v z else 0) = 0
        exact if_neg hz
    rw [lineTraceOperator_eq_neg_integral_inverse_square (hw j) (hwB j) hzero]
    have hCut : (fun s => w j s/(t-s)^2) =
        (K j).indicator (fun s => v s/(t-s)^2) := by
      funext s
      by_cases hs : s ∈ K j
      · change (if s ∈ K j then v s else 0)/(t-s)^2 = _
        rw [if_pos hs,indicator_of_mem hs]
      · change (if s ∈ K j then v s else 0)/(t-s)^2 = _
        rw [if_neg hs,indicator_of_notMem hs,zero_div]
    rw [hCut,integral_indicator measurableSet_Icc,← neg_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    dsimp [f]
    ring
  have hV (j : ι) := Signs.variationTrace_zero_at_endpoints hn hp (hSigns j)
  have hW (j : ι) : G (j,0) = w j := by
    funext t
    have h := shiftedCut_eq_closed_of_endpoints_zero (T := T) (u := v)
      (L := left) (R := right) (fun j => (hV j).1) (fun j => (hV j).2) (j,0) t
    simpa [G,w,seamVariationTrace,left,right,A,v] using h
  have hShift (j : S) (t : ℝ) :
      lineTraceOperator (G j) t = lineTraceOperator (w j.1.1) (t+j.1.2*T) := by
    obtain ⟨⟨j,k⟩,hj⟩ := j
    unfold lineTraceOperator
    have he (s : ℝ) : symmetricDeficit (G (j,k)) t s =
        symmetricDeficit (G (j,0)) (t+k*T) s :=
      symmetricDeficit_shiftedCut T v left right j k t s
    change (2*Real.pi)⁻¹ * (∫ s : ℝ, symmetricDeficit (G (j,k)) t s/s^2) =
      (2*Real.pi)⁻¹ * (∫ s : ℝ, symmetricDeficit (w j) (t+k*T) s/s^2)
    simp_rw [← hW j, ← he]
  have hPos (j : S) :
      0 < (∫ s, 6*f j.1.1 s/(y+j.1.2*T-s)^4 ∂μ j.1.1) +
        (∫ s, f j.1.1 s/(y+j.1.2*T-s)^2 ∂μ j.1.1) := by
    let x := y+j.1.2*T
    have hx := hExterior j y (Metric.mem_ball_self (half_pos hδ))
    have hEq : lineTraceOperator (w j.1.1) =ᶠ[𝓝 x]
        fun t => ∫ s, f j.1.1 s/(t-s)^2 ∂μ j.1.1 :=
      (show ∀ᶠ t in 𝓝 x, t ∈ (K j.1.1)ᶜ from isClosed_Icc.isOpen_compl.mem_nhds hx).mono
        fun t ht => hext j.1.1 t ht
    obtain ⟨η,hη,hηSep⟩ := ae_separated_Icc (hOrder j.1.1).le hx
    have hd := deriv_deriv_integral_inverse_square (hf j.1.1) hη hηSep
    have hPos' := exterior_line_deriv_deriv_add_pos (hSigns j.1.1) hn hMax hp hSite hx
    change 0 < deriv (deriv (lineTraceOperator (w j.1.1))) x +
      lineTraceOperator (w j.1.1) x at hPos'
    rw [hEq.deriv.deriv_eq,hd,hEq.self_of_nhds] at hPos'
    exact hPos'
  obtain ⟨hQ,hQ',hQSum,hQStrict⟩ := exterior_integral_series_deriv_deriv_add_pos hT (half_pos hδ)
    (half_pos hδ) (by positivity : 0 ≤ T+δ/2) hf hClose hsep hPos
  let Q := fun t => ∑' j : S, lineTraceOperator (G j) t
  have hQEq : Q =ᶠ[𝓝 y] fun t => ∑' j : S, ∫ s, f j.1.1 s/(t+j.1.2*T-s)^2 ∂μ j.1.1 := by
    filter_upwards [Metric.ball_mem_nhds y (half_pos hδ)] with t ht
    exact tsum_congr fun j => (hShift j t).trans (hext j.1.1 _ (hExterior j t ht))
  have hTerm (j : S) : 0 < lineTraceOperator (G j) y := by
    rw [hShift j y]
    obtain ⟨_,_,_,_,hPos⟩ := (hSigns j.1.1).lineVariation_eq_source_exterior
      hn hMax hp hSite (hExterior j y (Metric.mem_ball_self (half_pos hδ)))
    exact hPos
  have hSum : Summable (fun j : S => lineTraceOperator (G j) y) :=
    hQSum.congr fun j => ((hShift j y).trans
      (hext j.1.1 _ (hExterior j y (Metric.mem_ball_self (half_pos hδ))))).symm
  let j₀ : S := Classical.choice inferInstance
  have hValue : 0 < Q y := hSum.tsum_pos (fun j => (hTerm j).le) j₀ (hTerm j₀)
  change DifferentiableAt ℝ Q y ∧ DifferentiableAt ℝ (deriv Q) y ∧
    0 < Q y ∧ 0 < deriv (deriv Q) y + Q y
  refine ⟨hQ.congr_of_eventuallyEq hQEq,hQ'.congr_of_eventuallyEq hQEq.deriv,hValue,?_⟩
  rw [hQEq.deriv.deriv_eq,hQEq.self_of_nhds]
  exact hQStrict
end Krzyz.Proofs.BoundaryActualExteriorSeries
end Replay_BoundaryActualExteriorSeries
noncomputable section Replay_BesselIntegralSigns
open MeasureTheory Set
open scoped Real
namespace Krzyz.BesselIntegral
def J0 (x : ℝ) : ℝ := π⁻¹ * ∫ t : ℝ in 0..π, Real.cos (x * Real.cos t)
def J1 (x : ℝ) : ℝ := π⁻¹ * ∫ t : ℝ in 0..π, Real.cos t * Real.sin (x * Real.cos t)
def evenMoment : ℕ → ℝ
  | 0 => 1
  | m + 1 => ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * evenMoment m
theorem integral_even_cos_pow (m : ℕ) :
    (∫ t : ℝ in 0..π, Real.cos t ^ (2 * m)) = π * evenMoment m := by
  induction m with
  | zero => simp [evenMoment]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, integral_cos_pow, ih]
    simp only [Real.sin_pi, Real.sin_zero, mul_zero, sub_self, zero_div, zero_add,
      Nat.cast_mul, Nat.cast_ofNat, evenMoment]
    ring
def sineTerm (x : ℝ) (m : ℕ) : ℝ := x ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)
def sineApprox (N : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * sineTerm x m
theorem sineTerm_summable (x : ℝ) : Summable (sineTerm x) := by
  change Summable ((fun n : ℕ => x ^ n / (n.factorial : ℝ)) ∘ fun m : ℕ => 2 * m + 1)
  exact (Real.summable_pow_div_factorial x).comp_injective (fun _ _ h => by omega)
theorem sineTerm_tail_antitone {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 4) :
    Antitone (fun m : ℕ => sineTerm x (m + 1)) := by
  apply antitone_nat_of_succ_le
  intro m
  let d := 2 * (m + 1) + 1
  have hd : 3 ≤ d := by dsimp [d]; omega
  have he : 2 * (m + 1 + 1) + 1 = d + 2 := by dsimp [d]; omega
  have ha : (4 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ d + 1 by omega)
  have hb : (5 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ d + 2 by omega)
  have hf : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hsq : x ^ 2 ≤ ((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) := calc
    _ ≤ (4 : ℝ) ^ 2 := pow_le_pow_left₀ hx hx4 2
    _ ≤ (5 : ℝ) * 4 := by norm_num
    _ ≤ _ := mul_le_mul hb ha (by norm_num) (by positivity)
  unfold sineTerm
  rw [he]
  change x ^ (d + 2) / (((d + 2).factorial : ℕ) : ℝ) ≤ x ^ d / (d.factorial : ℝ)
  rw [pow_add, show (d + 2).factorial = (d + 2) * ((d + 1) * d.factorial) by
    rw [Nat.factorial_succ, Nat.factorial_succ]]
  simp only [Nat.cast_mul]
  apply (div_le_div_iff₀ (by positivity) hf).mpr
  calc
    _ ≤ (x ^ d * (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))) * (d.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (pow_nonneg hx _)) hf.le
    _ = _ := by ring
theorem sine_eq_first_sub_tail (x : ℝ) :
    Real.sin x = x - ∑' m : ℕ, (-1 : ℝ) ^ m * sineTerm x (m + 1) := by
  have hsum := (Real.hasSum_sin x).summable
  have htail :
      (fun m : ℕ => (-1 : ℝ) ^ (m + 1) * x ^ (2 * (m + 1) + 1) /
        ((2 * (m + 1) + 1).factorial : ℝ)) =
      (fun m : ℕ => -((-1 : ℝ) ^ m * sineTerm x (m + 1))) := by
    funext m
    rw [pow_succ (-1 : ℝ), mul_neg_one, neg_mul, neg_div, sineTerm, mul_div_assoc]
  rw [Real.sin_eq_tsum, hsum.tsum_eq_zero_add]
  norm_num only [pow_zero, one_mul, Nat.mul_zero, Nat.zero_add, Nat.factorial_one,
    Nat.cast_one, div_one, pow_one]
  rw [htail, tsum_neg, sub_eq_add_neg, add_comm]
theorem sineApprox_succ_first (N : ℕ) (x : ℝ) :
    sineApprox (N + 1) x = x - ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * sineTerm x (m + 1) := by
  unfold sineApprox
  rw [Finset.sum_range_succ']
  have he : ∀ m : ℕ, (-1 : ℝ) ^ (m + 1) * sineTerm x (m + 1) =
      -((-1 : ℝ) ^ m * sineTerm x (m + 1)) := by
    intro m
    rw [pow_succ, mul_neg_one, neg_mul]
  simp_rw [he]
  rw [Finset.sum_neg_distrib]
  simp [sineTerm, sub_eq_add_neg, add_comm]
theorem sineApprox_error_nonneg {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 4) (N : ℕ) :
    |Real.sin x - sineApprox (N + 1) x| ≤ sineTerm x (N + 1) := by
  have hs : Summable (fun m : ℕ => sineTerm x (m + 1)) :=
    (summable_nat_add_iff 1).mpr (sineTerm_summable x)
  have h := alternating_series_error_bound (fun m : ℕ => sineTerm x (m + 1))
    (sineTerm_tail_antitone hx hx4) hs N
  rw [sine_eq_first_sub_tail, sineApprox_succ_first]
  rw [show (x - ∑' m : ℕ, (-1 : ℝ) ^ m * sineTerm x (m + 1)) -
      (x - ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * sineTerm x (m + 1)) =
      -((∑' m : ℕ, (-1 : ℝ) ^ m * sineTerm x (m + 1)) -
        (∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * sineTerm x (m + 1))) by ring, abs_neg]
  exact h
theorem sineApprox_neg (N : ℕ) (x : ℝ) : sineApprox N (-x) = -sineApprox N x := by
  unfold sineApprox
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have he : (-x) ^ (2 * m + 1) = -(x ^ (2 * m + 1)) :=
    (show Odd (2 * m + 1) from ⟨m, by omega⟩).neg_pow x
  simp only [sineTerm, he, neg_div, mul_neg]
theorem sineApprox_error {x : ℝ} (hx4 : |x| ≤ 4) (N : ℕ) :
    |Real.sin x - sineApprox (N + 1) x| ≤ sineTerm |x| (N + 1) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at hx4 ⊢
    exact sineApprox_error_nonneg hx hx4 N
  · have hx' : 0 ≤ -x := neg_nonneg.mpr (le_of_not_ge hx)
    have h := sineApprox_error_nonneg hx' (by rwa [abs_of_neg (lt_of_not_ge hx)] at hx4) N
    rw [Real.sin_neg, sineApprox_neg, neg_sub_neg, abs_sub_comm] at h
    rwa [abs_of_neg (lt_of_not_ge hx)]
def J1Approx (N : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * sineTerm x m * evenMoment (m + 1)
theorem J1Approx_eq_integral (N : ℕ) (x : ℝ) :
    J1Approx N x =
      π⁻¹ * ∫ t : ℝ in 0..π, Real.cos t * sineApprox N (x * Real.cos t) := by
  have he (t : ℝ) :
      Real.cos t * sineApprox N (x * Real.cos t) =
        ∑ m ∈ Finset.range N, ((-1 : ℝ) ^ m * sineTerm x m) * Real.cos t ^ (2 * (m + 1)) := by
    unfold sineApprox
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    simp only [sineTerm, mul_pow, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ' (Real.cos t)]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun m _ => by
    apply Continuous.intervalIntegrable
    fun_prop), Finset.mul_sum]
  unfold J1Approx
  apply Finset.sum_congr rfl
  intro m _
  rw [intervalIntegral.integral_const_mul, integral_even_cos_pow]
  field_simp [Real.pi_ne_zero]
theorem J1Approx_error {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 4) (N : ℕ) :
    |J1 x - J1Approx (N + 1) x| ≤ sineTerm x (N + 1) := by
  rw [J1, J1Approx_eq_integral, ← mul_sub]
  have hi1 : IntervalIntegrable (fun t : ℝ => Real.cos t * Real.sin (x * Real.cos t)) volume 0 π :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ => Real.cos t * sineApprox (N + 1) (x * Real.cos t))
      volume 0 π := by
    unfold sineApprox sineTerm
    apply Continuous.intervalIntegrable
    fun_prop
  rw [← intervalIntegral.integral_sub hi1 hi2, abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  have hpt (t : ℝ) :
      ‖Real.cos t * Real.sin (x * Real.cos t) -
        Real.cos t * sineApprox (N + 1) (x * Real.cos t)‖ ≤ sineTerm x (N + 1) := by
    have ht : |x * Real.cos t| ≤ x := by
      rw [abs_mul, abs_of_nonneg hx]
      exact mul_le_of_le_one_right hx (Real.abs_cos_le_one t)
    have h := sineApprox_error (ht.trans hx4) N
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ |Real.sin (x * Real.cos t) - sineApprox (N + 1) (x * Real.cos t)| :=
        mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one t)
      _ ≤ sineTerm |x * Real.cos t| (N + 1) := h
      _ ≤ sineTerm x (N + 1) := by
        unfold sineTerm
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity)
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π)
    (f := fun t : ℝ => Real.cos t * Real.sin (x * Real.cos t) -
        Real.cos t * sineApprox (N + 1) (x * Real.cos t)) (fun t _ => hpt t)
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ π⁻¹ * (sineTerm x (N + 1) * |π - 0|) :=
      mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr Real.pi_pos.le)
    _ = _ := by
      rw [sub_zero, abs_of_pos Real.pi_pos]
      field_simp [Real.pi_ne_zero]
theorem J1_pos_at_38315 : 0 < J1 (38315 / 10000) := by
  have h := J1Approx_error (x := 38315 / 10000) (by norm_num) (by norm_num) 7
  have hr : sineTerm (38315 / 10000) 8 < J1Approx 8 (38315 / 10000) := by
    norm_num [J1Approx, sineTerm, evenMoment, Finset.sum_range_succ, Nat.factorial]
  linarith only [(abs_le.mp h).1, hr]
theorem J1_neg_at_four : J1 4 < 0 := by
  have h := J1Approx_error (x := 4) (by norm_num) le_rfl 7
  have hr : J1Approx 8 4 + sineTerm 4 8 < 0 := by
    norm_num [J1Approx, sineTerm, evenMoment, Finset.sum_range_succ, Nat.factorial]
  linarith only [(abs_le.mp h).2, hr]
theorem half_mul_le_sin {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    s / 2 ≤ Real.sin s := by
  have h := (abs_le.mp (sineApprox_error_nonneg hs (hs1.trans (by norm_num)) 0)).1
  have h₃ : s ^ 3 ≤ s := by
    have hsq : s ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hs hs1 2
    have h := mul_le_mul_of_nonneg_left hsq hs
    calc
      s ^ 3 = s * s ^ 2 := by ring
      _ ≤ s := by simpa only [mul_one] using h
  norm_num [sineApprox, sineTerm, Nat.factorial] at h
  linarith only [h, h₃, hs]
theorem J1_pos_of_le_one {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : 0 < J1 x := by
  have hpt (t : ℝ) : x / 2 * Real.cos t ^ 2 ≤ Real.cos t * Real.sin (x * Real.cos t) := by
    have ht : |x * Real.cos t| ≤ 1 := by
      rw [abs_mul, abs_of_pos hx]
      exact (mul_le_of_le_one_right hx.le (Real.abs_cos_le_one t)).trans hx1
    by_cases hc : 0 ≤ Real.cos t
    · have h := half_mul_le_sin (mul_nonneg hx.le hc) (by
        simpa only [abs_of_nonneg (mul_nonneg hx.le hc)] using ht)
      calc
        _ = Real.cos t * ((x * Real.cos t) / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h hc
    · have hc' : 0 ≤ -Real.cos t := by linarith
      have h := half_mul_le_sin (mul_nonneg hx.le hc') (by
        rw [mul_neg, ← abs_of_neg (mul_neg_of_pos_of_neg hx (lt_of_not_ge hc))]
        exact ht)
      have he := mul_le_mul_of_nonneg_left h hc'
      rwa [mul_neg, Real.sin_neg, neg_mul_neg, show
        -Real.cos t * (-(x * Real.cos t) / 2) = x / 2 * Real.cos t ^ 2 by ring] at he
  have hI := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
    ((by fun_prop : Continuous (fun t : ℝ => x / 2 * Real.cos t ^ 2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ => Real.cos t * Real.sin (x * Real.cos t))).intervalIntegrable _ _)
    (fun t _ => hpt t)
  rw [intervalIntegral.integral_const_mul, integral_even_cos_pow 1] at hI
  unfold J1
  apply mul_pos (inv_pos.mpr Real.pi_pos)
  exact (show 0 < x / 2 * (π * evenMoment 1) by
    norm_num [evenMoment]
    positivity).trans_le hI
end Krzyz.BesselIntegral
end Replay_BesselIntegralSigns
noncomputable section Replay_BesselArcsineWeights
open Filter MeasureTheory Set
open scoped Real
namespace Krzyz.BesselIntegral
theorem abs_cos_lt_one_of_mem_halfTurn {t : ℝ} (ht : t ∈ Ioo 0 π) :
    |Real.cos t| < 1 := by
  refine abs_lt.mpr ⟨?_, ?_⟩
  · simpa only [Real.cos_pi] using
      Real.strictAntiOn_cos ⟨ht.1.le, ht.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ ht.2
  · simpa only [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
theorem image_halfTurn (c : ℝ) {r : ℝ} (hr : 0 < r) :
    (fun t : ℝ => c + r * Real.cos t) '' Ioo 0 π = Ioo (c - r) (c + r) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (abs_cos_lt_one_of_mem_halfTurn ht)
    exact ⟨by linarith only [mul_lt_mul_of_pos_left h₁ hr],
      by linarith only [mul_lt_mul_of_pos_left h₂ hr]⟩
  · intro hy
    let x := (y - c) / r
    have hx₁ : -1 < x := (lt_div_iff₀ hr).mpr (by linarith only [hy.1])
    have hx₂ : x < 1 := (div_lt_iff₀ hr).mpr (by linarith only [hy.2])
    refine ⟨Real.arccos x, ⟨Real.arccos_pos.mpr hx₂, Real.arccos_lt_pi.mpr hx₁⟩, ?_⟩
    change c + r * Real.cos (Real.arccos x) = y
    rw [Real.cos_arccos hx₁.le hx₂.le]
    unfold x
    field_simp [hr.ne']
    ring
theorem integral_arcsine_centre (f : ℝ → ℝ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ y : ℝ in Ioo (c-r) (c+r), f y / Real.sqrt ((y-(c-r))*((c+r)-y))) =
      ∫ t : ℝ in 0..π, f (c + r * Real.cos t) := by
  let G := fun t : ℝ => c + r * Real.cos t
  have hd (t : ℝ) : HasDerivAt G (-(r * Real.sin t)) t := by
    simpa only [mul_neg] using (((Real.hasDerivAt_cos t).const_mul r).const_add c)
  have hi : InjOn G (Ioo 0 π) := by
    apply StrictAntiOn.injOn
    intro x hx y hy hxy
    exact add_lt_add_of_le_of_lt le_rfl
      (mul_lt_mul_of_pos_left (Real.strictAntiOn_cos ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ hxy) hr)
  have hSub := integral_image_eq_integral_abs_deriv_smul (f := G)
    measurableSet_Ioo (fun t _ => (hd t).hasDerivWithinAt) hi
    (fun y : ℝ => f y / Real.sqrt ((y-(c-r))*((c+r)-y)))
  have hImage : G '' Ioo 0 π = Ioo (c-r) (c+r) := image_halfTurn c hr
  rw [hImage] at hSub
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo, hSub]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (Ioo 0 π) from measurableSet_Ioo)] with t ht
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hpos := mul_pos hr hs
  have he : (G t - (c-r))*((c+r)-G t) = (r * Real.sin t)^2 := by
    unfold G
    linear_combination -r^2 * Real.sin_sq_add_cos_sq t
  rw [he, Real.sqrt_sq hpos.le, abs_neg, abs_of_pos hpos, smul_eq_mul]
  field_simp [hpos.ne']
  rfl
theorem halfTurn_integral_odd {f : ℝ → ℝ} (h : ∀ t, f (π-t) = -f t) :
    (∫ t : ℝ in 0..π, f t) = 0 := by
  have hEq := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) f π
  simp_rw [h] at hEq
  rw [intervalIntegral.integral_neg, sub_self, sub_zero] at hEq
  linarith only [hEq]
theorem integral_cos_arcsine_centre (c : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ y : ℝ in Ioo (c-r) (c+r), (2 * Real.cos y) / Real.sqrt ((y-(c-r))*((c+r)-y))) =
      2 * π * Real.cos c * J0 r := by
  rw [integral_arcsine_centre _ c hr]
  have hOdd : (∫ t : ℝ in 0..π, Real.sin (r * Real.cos t)) = 0 := by
    apply halfTurn_integral_odd
    intro t
    rw [Real.cos_pi_sub, mul_neg, Real.sin_neg]
  simp_rw [Real.cos_add, mul_sub, ← mul_assoc]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hOdd, mul_zero, sub_zero, J0]
  · field_simp [Real.pi_ne_zero]
  all_goals apply Continuous.intervalIntegrable; fun_prop
theorem integral_centered_cos_arcsine_centre (c : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ y : ℝ in Ioo (c-r) (c+r), ((y-c) * (2 * Real.cos y)) /
      Real.sqrt ((y-(c-r))*((c+r)-y))) =
      -(2 * π * r * Real.sin c * J1 r) := by
  rw [integral_arcsine_centre _ c hr]
  have hOdd : (∫ t : ℝ in 0..π, Real.cos t * Real.cos (r * Real.cos t)) = 0 := by
    apply halfTurn_integral_odd
    intro t
    rw [Real.cos_pi_sub, mul_neg, Real.cos_neg, neg_mul]
  have hf (t : ℝ) : (c + r * Real.cos t-c) * (2 * Real.cos (c + r * Real.cos t)) =
      (2*r*Real.cos c) * (Real.cos t * Real.cos (r * Real.cos t)) -
        (2*r*Real.sin c) * (Real.cos t * Real.sin (r * Real.cos t)) := by
    rw [Real.cos_add]
    ring
  simp_rw [hf]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hOdd, mul_zero, zero_sub, J1]
  · field_simp [Real.pi_ne_zero]
  all_goals apply Continuous.intervalIntegrable; fun_prop
end Krzyz.BesselIntegral
end Replay_BesselArcsineWeights
noncomputable section Replay_BesselCapMoments
namespace Krzyz.BesselIntegral
open Filter Set MeasureTheory
open scoped Real
theorem arcsine_integral_pos {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hC : ContinuousOn f (Icc a b)) (hP : ∀ y ∈ Ioo a b, 0 < f y) :
    0 < ∫ y : ℝ in Ioo a b, f y / Real.sqrt ((y - a) * (b - y)) := by
  let F := fun y => f y / Real.sqrt ((y - a) * (b - y))
  have hI := RightHalfPlaneVerticalIntegral.integrableOn_div_arcsine_of_continuousOn hab hC
  have hF (y : ℝ) (hy : y ∈ Ioo a b) : 0 < F y :=
    div_pos (hP y hy) (Real.sqrt_pos_of_pos (mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)))
  have hNonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] F := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioo a b) from measurableSet_Ioo)] with y hy
    exact (hF y hy).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hNonneg hI).mpr
  have hSub : Ioo a b ⊆ Function.support F ∩ Ioo a b := fun y hy => ⟨(hF y hy).ne', hy⟩
  exact (by rw [Real.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.mpr hab :
    0 < (volume : Measure ℝ) (Ioo a b)).trans_le (measure_mono hSub)
theorem bessel_signs_from_positive_exterior (c : ℝ) {r : ℝ} (hr : 0 < r) {R Q : ℝ → ℝ}
    (hQ : ContinuousOn Q (Icc (c - r) (c + r)))
    (hPos : ∀ y ∈ Ioo (c - r) (c + r), 0 < Q y)
    (hEq : ∀ y ∈ Ioo (c - r) (c + r), R y = 2 * Real.cos y - Q y)
    (h0 : (∫ y : ℝ in Ioo (c - r) (c + r), R y / Real.sqrt ((y - (c - r)) * ((c + r) - y))) = 0)
    (h1 : (∫ y : ℝ in Ioo (c - r) (c + r),
      (y - c) * R y / Real.sqrt ((y - (c - r)) * ((c + r) - y))) = 0) :
    0 < Real.cos c * J0 r ∧ |Real.sin c * J1 r| < Real.cos c * J0 r := by
  let a := c - r
  let b := c + r
  let I := Ioo a b
  let w := fun y : ℝ => Real.sqrt ((y - a) * (b - y))
  let C := fun y : ℝ => 2 * Real.cos y
  let M0 := ∫ y in I, Q y / w y
  let M1 := ∫ y in I, (y - c) * Q y / w y
  have hab : a < b := by dsimp only [a,b]; linarith only [hr]
  have hC : Continuous C := continuous_const.mul Real.continuous_cos
  have hWeighted (g : ℝ → ℝ) (hG : Continuous g)
      (hM : (∫ y in I, (g y * R y) / w y) = 0) :
      (∫ y in I, (g y * Q y) / w y) = ∫ y in I, (g y * C y) / w y := by
    have hiQ : IntegrableOn (fun y => (g y * Q y) / w y) I :=
      RightHalfPlaneVerticalIntegral.integrableOn_div_arcsine_of_continuousOn hab (hG.continuousOn.mul hQ)
    have hiC : IntegrableOn (fun y => (g y * C y) / w y) I :=
      RightHalfPlaneVerticalIntegral.integrableOn_div_arcsine_of_continuousOn hab (hG.mul hC).continuousOn
    have hh : (∫ y in I, (g y * C y) / w y) - (∫ y in I, (g y * Q y) / w y) = 0 := by
      rw [← integral_sub hiC hiQ, ← hM]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)] with y hy
      change (g y * C y) / w y - (g y * Q y) / w y = (g y * R y) / w y
      rw [show R y = C y - Q y from hEq y hy, mul_sub, sub_div]
    exact (sub_eq_zero.mp hh).symm
  have hM0 : M0 = 2 * π * Real.cos c * J0 r := by
    have hh := hWeighted (fun _ => 1) continuous_const (by simpa only [one_mul] using h0)
    simp only [one_mul] at hh
    exact hh.trans (integral_cos_arcsine_centre c hr)
  have hM1 : M1 = -(2 * π * r * Real.sin c * J1 r) :=
    (hWeighted (fun y => y - c) (continuous_id.sub continuous_const) h1).trans
      (integral_centered_cos_arcsine_centre c hr)
  have hM0pos : 0 < M0 := arcsine_integral_pos hab hQ hPos
  have hWeightPos (y : ℝ) (hy : y ∈ I) : 0 < r + (y - c) ∧ 0 < r - (y - c) := by
    change c - r < y ∧ y < c + r at hy
    exact ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
  have hPlus : 0 < ∫ y in I, (r + (y - c)) * Q y / w y :=
    arcsine_integral_pos hab ((continuous_const.add (continuous_id.sub continuous_const)).continuousOn.mul hQ)
      (fun y hy => mul_pos (hWeightPos y hy).1 (hPos y hy))
  have hMinus : 0 < ∫ y in I, (r - (y - c)) * Q y / w y :=
    arcsine_integral_pos hab ((continuous_const.sub (continuous_id.sub continuous_const)).continuousOn.mul hQ)
      (fun y hy => mul_pos (hWeightPos y hy).2 (hPos y hy))
  have hIQ : IntegrableOn (fun y => Q y / w y) I :=
    RightHalfPlaneVerticalIntegral.integrableOn_div_arcsine_of_continuousOn hab hQ
  have hIy : IntegrableOn (fun y => (y - c) * Q y / w y) I :=
    RightHalfPlaneVerticalIntegral.integrableOn_div_arcsine_of_continuousOn hab
      ((continuous_id.sub continuous_const).continuousOn.mul hQ)
  have hPlus' : 0 < r * M0 + M1 := by
    convert hPlus using 1
    change r * (∫ y in I, Q y / w y) + (∫ y in I, (y - c) * Q y / w y) = _
    rw [← integral_const_mul, ← integral_add (hIQ.const_mul r) hIy]
    apply integral_congr_ae
    filter_upwards with y
    change r * (Q y / w y) + (y - c) * Q y / w y = (r + (y - c)) * Q y / w y
    ring
  have hMinus' : 0 < r * M0 - M1 := by
    convert hMinus using 1
    change r * (∫ y in I, Q y / w y) - (∫ y in I, (y - c) * Q y / w y) = _
    rw [← integral_const_mul, ← integral_sub (hIQ.const_mul r) hIy]
    apply integral_congr_ae
    filter_upwards with y
    change r * (Q y / w y) - (y - c) * Q y / w y = (r - (y - c)) * Q y / w y
    ring
  have hAbs : |M1| < r * M0 := abs_lt.mpr ⟨by linarith only [hPlus'], by linarith only [hMinus']⟩
  have hScale : 0 < 2 * π * r := mul_pos Real.two_pi_pos hr
  constructor
  · rw [hM0, mul_assoc] at hM0pos
    exact (mul_pos_iff_of_pos_left Real.two_pi_pos).mp hM0pos
  · rw [hM1, abs_neg, mul_assoc (2 * π * r), abs_mul, abs_of_pos hScale, hM0] at hAbs
    have hProd : r * (2 * π * Real.cos c * J0 r) = (2 * π * r) * (Real.cos c * J0 r) := by ring
    rw [hProd] at hAbs
    exact (mul_lt_mul_iff_right₀ hScale).mp hAbs
end Krzyz.BesselIntegral
end Replay_BesselCapMoments
noncomputable section Replay_BesselIntegralDerivatives
open Filter MeasureTheory Set
open scoped Real Topology
namespace Krzyz.BesselIntegral
theorem hasDerivAt_halfTurn_integral {F F' : ℝ → ℝ → ℝ} (x : ℝ)
    (hf : ∀ x, Continuous (F x)) (hf' : ∀ x, Continuous (F' x))
    (hbd : ∀ x t, ‖F' x t‖ ≤ 1) (hd : ∀ x t, HasDerivAt (fun y => F y t) (F' x t) x) :
    HasDerivAt (fun y => π⁻¹ * ∫ t : ℝ in 0..π, F y t)
      (π⁻¹ * ∫ t : ℝ in 0..π, F' x t) x := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 π)
  haveI : IsFiniteMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hIn : Integrable (F x) μ :=
    ((hf x).intervalIntegrable 0 π).1
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (x₀ := x) (s := univ) (bound := fun _ : ℝ => (1 : ℝ))
    univ_mem (Eventually.of_forall fun y => (hf y).aestronglyMeasurable)
    hIn (hf' x).aestronglyMeasurable
    (ae_of_all _ fun t y _ => hbd y t) (integrable_const _)
    (ae_of_all _ fun t y _ => hd y t)).2
  simpa only [intervalIntegral.integral_of_le Real.pi_pos.le, μ] using hh.const_mul (π⁻¹)
theorem hasDerivAt_J0 (x : ℝ) : HasDerivAt J0 (-J1 x) x := by
  have h := hasDerivAt_halfTurn_integral
    (F := fun y t => Real.cos (y * Real.cos t))
    (F' := fun y t => -(Real.cos t * Real.sin (y * Real.cos t))) x
    (fun _ => by fun_prop) (fun _ => by fun_prop)
    (fun y t => by
      rw [norm_neg, Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (Real.abs_cos_le_one t) (abs_nonneg _) (Real.abs_sin_le_one _))
    (fun y t => by
      exact ((hasDerivAt_mul_const (x := y) (Real.cos t)).cos).congr_deriv (by ring))
  change HasDerivAt (fun y => π⁻¹ * ∫ t : ℝ in 0..π, Real.cos (y * Real.cos t)) (-J1 x) x
  simpa only [J1, intervalIntegral.integral_neg, mul_neg] using h
theorem hasDerivAt_J1_integral (x : ℝ) :
    HasDerivAt J1 (π⁻¹ * ∫ t : ℝ in 0..π, Real.cos t ^ 2 * Real.cos (x * Real.cos t)) x := by
  exact hasDerivAt_halfTurn_integral
    (F := fun y t => Real.cos t * Real.sin (y * Real.cos t))
    (F' := fun y t => Real.cos t ^ 2 * Real.cos (y * Real.cos t)) x
    (fun _ => by fun_prop) (fun _ => by fun_prop)
    (fun y t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      apply mul_le_one₀ _ (abs_nonneg _) (Real.abs_cos_le_one _)
      rw [← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one t) 2)
    (fun y t => by
      have h := ((hasDerivAt_mul_const (x := y) (Real.cos t)).sin).const_mul (Real.cos t)
      exact h.congr_deriv (by ring))
theorem integral_cos_mul_sin_eq (x : ℝ) :
    (∫ t : ℝ in 0..π, Real.cos t * Real.sin (x * Real.cos t)) =
      x * ((∫ t : ℝ in 0..π, Real.cos (x * Real.cos t)) -
        ∫ t : ℝ in 0..π, Real.cos t ^ 2 * Real.cos (x * Real.cos t)) := by
  let f := fun t : ℝ => Real.sin t * Real.sin (x * Real.cos t)
  have hd (t : ℝ) : HasDerivAt f
      (Real.cos t * Real.sin (x * Real.cos t) -
        x * (Real.cos (x * Real.cos t) - Real.cos t ^ 2 * Real.cos (x * Real.cos t))) t := by
    have h := (Real.hasDerivAt_sin t).fun_mul
      (((Real.hasDerivAt_cos t).const_mul x).sin)
    apply h.congr_deriv
    linear_combination -x * Real.cos (x * Real.cos t) * Real.sin_sq_add_cos_sq t
  have hc₁ : Continuous (fun t : ℝ => Real.cos t * Real.sin (x * Real.cos t)) := by fun_prop
  have hc₂ : Continuous (fun t : ℝ => Real.cos (x * Real.cos t)) := by fun_prop
  have hc₃ : Continuous (fun t : ℝ => Real.cos t ^ 2 * Real.cos (x * Real.cos t)) := by fun_prop
  have hi₁ := hc₁.intervalIntegrable (μ := (volume : Measure ℝ)) 0 π
  have hi₂ := hc₂.intervalIntegrable (μ := (volume : Measure ℝ)) 0 π
  have hi₃ := hc₃.intervalIntegrable (μ := (volume : Measure ℝ)) 0 π
  have hc₄ : Continuous (fun t : ℝ => x * (Real.cos (x * Real.cos t) -
      Real.cos t ^ 2 * Real.cos (x * Real.cos t))) := (hc₂.sub hc₃).const_mul x
  have hi₄ := hc₄.intervalIntegrable (μ := (volume : Measure ℝ)) 0 π
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) ((hc₁.sub hc₄).intervalIntegrable 0 π)
  simp only [f, Real.sin_pi, Real.sin_zero, zero_mul, sub_zero] at he
  rw [intervalIntegral.integral_sub hi₁ hi₄,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi₂ hi₃] at he
  exact sub_eq_zero.mp he
theorem hasDerivAt_J1 {x : ℝ} (hx : x ≠ 0) : HasDerivAt J1 (J0 x - J1 x / x) x := by
  have he := integral_cos_mul_sin_eq x
  apply (hasDerivAt_J1_integral x).congr_deriv
  rw [J0, J1, he]
  field_simp [hx]
  rw [sub_sub_cancel]
  apply intervalIntegral.integral_congr
  intro t _
  change Real.cos t ^ 2 * Real.cos (Real.cos t * x) = Real.cos t ^ 2 * Real.cos (x * Real.cos t)
  rw [mul_comm (Real.cos t) x]
def oscillator (x : ℝ) : ℝ := Real.sqrt x * J1 x
def oscillatorVelocity (x : ℝ) : ℝ := Real.sqrt x * J0 x - J1 x / (2 * Real.sqrt x)
theorem hasDerivAt_oscillator {x : ℝ} (hx : 0 < x) :
    HasDerivAt oscillator (oscillatorVelocity x) x := by
  have hs := Real.hasDerivAt_sqrt hx.ne'
  have h := hs.mul (hasDerivAt_J1 hx.ne')
  apply h.congr_deriv
  unfold oscillatorVelocity
  generalize hS : Real.sqrt x = r
  have hr : 0 < r := hS ▸ Real.sqrt_pos.2 hx
  have hr2 : r ^ 2 = x := by rw [← hS, Real.sq_sqrt hx.le]
  rw [← hr2]
  field_simp [hr.ne']
  ring
theorem hasDerivAt_oscillatorVelocity {x : ℝ} (hx : 0 < x) :
    HasDerivAt oscillatorVelocity (-(1 - 3 / (4 * x ^ 2)) * oscillator x) x := by
  have hR := Real.hasDerivAt_sqrt hx.ne'
  have hD := (hasDerivAt_J1 hx.ne').div (hR.const_mul 2)
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 hx).ne')
  have h := (hR.mul (hasDerivAt_J0 x)).sub hD
  apply h.congr_deriv
  unfold oscillator
  generalize hS : Real.sqrt x = r
  have hr : 0 < r := hS ▸ Real.sqrt_pos.2 hx
  have hr2 : r ^ 2 = x := by rw [← hS, Real.sq_sqrt hx.le]
  rw [← hr2]
  field_simp [hr.ne']
  ring
end Krzyz.BesselIntegral
end Replay_BesselIntegralDerivatives
noncomputable section Replay_BesselContactCollar
open Set
open scoped Real
namespace Krzyz.BesselIntegral
def negativeRatio (x : ℝ) : ℝ := -J0 x / J1 x
theorem hasDerivAt_negativeRatio {x : ℝ} (hx : 0 < x) (h1 : J1 x ≠ 0) :
    HasDerivAt negativeRatio (1 + negativeRatio x ^ 2 + negativeRatio x / x) x := by
  unfold negativeRatio
  apply ((hasDerivAt_J0 x).neg.div (hasDerivAt_J1 hx.ne') h1).congr_deriv
  simp only [Pi.neg_apply]
  field_simp [h1, hx.ne']
  ring
theorem hasDerivAt_contactEnvelope (m : ℕ) {x : ℝ} (hx : 0 < x) (h1 : J1 x ≠ 0) :
    HasDerivAt (fun t => (m : ℝ) * π - t + Real.arctan (negativeRatio t))
      (negativeRatio x / (x * (1 + negativeRatio x ^ 2))) x := by
  have hR := (Real.hasDerivAt_arctan (negativeRatio x)).comp x
    (hasDerivAt_negativeRatio hx h1)
  have hLinear : HasDerivAt (fun t : ℝ => (m : ℝ) * π - t) (-1) x :=
    (hasDerivAt_id' x).const_sub _
  apply (hLinear.fun_add hR).congr_deriv
  have hQ : 0 < 1 + negativeRatio x ^ 2 := by positivity
  field_simp [hQ.ne', hx.ne']
  ring
theorem contactEnvelope_le_at_right_edge (m : ℕ) {r j : ℝ} (hr : 0 < r) (hrj : r < j)
    (hBranch : ∀ x ∈ Ico r j, J1 x ≠ 0 ∧ 0 ≤ negativeRatio x) :
    (m : ℝ) * π - r + Real.arctan (negativeRatio r) ≤ ((m : ℝ) + 1 / 2) * π - j := by
  let F := fun x : ℝ => (m : ℝ) * π - x + Real.arctan (negativeRatio x)
  have hF (x : ℝ) (hx : x ∈ Ico r j) :
      HasDerivAt F (negativeRatio x / (x * (1 + negativeRatio x ^ 2))) x :=
    hasDerivAt_contactEnvelope m (hr.trans_le hx.1) (hBranch x hx).1
  have hMono : MonotoneOn F (Ico r j) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico r j)
    · exact fun x hx => (hF x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hF x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hm := interior_subset hx
      rw [(hF x hm).deriv]
      exact div_nonneg (hBranch x hm).2
        (mul_nonneg (hr.trans_le hm.1).le (by positivity))
  change F r ≤ ((m : ℝ) + 1/2) * π - j
  by_contra! h
  let d := (m : ℝ) * π + π / 2 - F r
  have hd : d < j := by dsimp only [d]; linarith only [h]
  have hmax : max r d < j := max_lt hrj hd
  let s := (max r d + j) / 2
  have hms : max r d < s := by dsimp only [s]; linarith
  have hsj : s < j := by dsimp only [s]; linarith
  have hrs : r ≤ s := (le_max_left r d).trans hms.le
  have hds : d < s := (le_max_right r d).trans_lt hms
  have hFR : F r ≤ F s := hMono ⟨le_rfl,hrj⟩ ⟨hrs,hsj⟩ hrs
  have hFs : F s < (m : ℝ) * π - s + π / 2 := by
    dsimp only [F]
    exact add_lt_add_of_le_of_lt le_rfl (Real.arctan_lt_pi_div_two _)
  dsimp only [d] at hds
  linarith only [hFR,hFs,hds]
theorem abs_lt_arctan_of_abs_sin_lt {δ q : ℝ} (hδ : |δ| < π / 2)
    (hArc : |Real.sin δ| < Real.cos δ * q) : |δ| < Real.arctan q := by
  have hc : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hδ)
  have hcAbs : Real.cos |δ| = Real.cos δ := by
    by_cases h : 0 ≤ δ
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), Real.cos_neg]
  have hTan : Real.tan |δ| < q := by
    rw [Real.tan_eq_sin_div_cos, hcAbs,
      ← Real.abs_sin_eq_sin_abs_of_abs_le_pi
        (hδ.le.trans (half_le_self Real.pi_pos.le))]
    exact (div_lt_iff₀ hc).mpr (hArc.trans_eq (mul_comm _ _))
  have h := Real.arctan_strictMono hTan
  rw [Real.arctan_tan ((neg_lt_zero.mpr (half_pos Real.pi_pos)).trans_le (abs_nonneg δ)) hδ] at h
  exact h
theorem max_inward_endpoint_offset_lt (m : ℕ) {r j δ : ℝ}
    (hr : 0 < r) (hδ : |δ| < π / 2)
    (hBranch : ∀ x ∈ Ico r j, J1 x ≠ 0 ∧ 0 ≤ negativeRatio x)
    (hArc : r < j → |Real.sin δ| < Real.cos δ * negativeRatio r) :
    max ((m : ℝ) * π - r + δ) ((m : ℝ) * π - r - δ) <
      ((m : ℝ) + 1 / 2) * π - j := by
  have hAbs : (m : ℝ) * π - r + |δ| < ((m : ℝ) + 1 / 2) * π - j := by
    by_cases h : r < j
    · exact (add_lt_add_of_le_of_lt le_rfl (abs_lt_arctan_of_abs_sin_lt hδ (hArc h))).trans_le
        (contactEnvelope_le_at_right_edge m hr h hBranch)
    · linarith only [le_of_not_gt h, hδ]
  apply max_lt
  · exact (add_le_add le_rfl (le_abs_self δ)).trans_lt hAbs
  · rw [sub_eq_add_neg]
    have hneg : -δ ≤ |δ| := by simpa only [abs_neg] using le_abs_self (-δ)
    exact (add_le_add le_rfl hneg).trans_lt hAbs
theorem max_inward_endpoint_offset_lt_of_arcsine (m : ℕ) {r j c δ : ℝ}
    (hr : 0 < r) (hMid : c = (m : ℝ) * π + δ) (hδ : |δ| < π / 2)
    (hCos : 0 < Real.cos c * J0 r)
    (hSin : |Real.sin c * J1 r| < Real.cos c * J0 r)
    (hBranch : ∀ x ∈ Ico r j, J1 x ≠ 0 ∧ 0 ≤ negativeRatio x) :
    max ((m : ℝ) * π - r + δ) ((m : ℝ) * π - r - δ) <
      ((m : ℝ) + 1 / 2) * π - j := by
  apply max_inward_endpoint_offset_lt m hr hδ hBranch
  intro hrj
  obtain ⟨h1,hRatio⟩ := hBranch r ⟨le_rfl,hrj⟩
  have hcδ : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hδ)
  have hC : |Real.cos c| = Real.cos δ := by
    rw [hMid, Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    simp [abs_mul, abs_pow, abs_of_pos hcδ]
  have hS : |Real.sin c| = |Real.sin δ| := by
    rw [hMid, Real.sin_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    simp [abs_mul, abs_pow]
  have hJ1 : 0 < |J1 r| := abs_pos.mpr h1
  have hJ0 : |J0 r| = negativeRatio r * |J1 r| := by
    have he : negativeRatio r = |J0 r| / |J1 r| := by
      rw [← abs_of_nonneg hRatio, negativeRatio, abs_div, abs_neg]
    exact (div_eq_iff hJ1.ne').mp he.symm
  have hCosEq : Real.cos c * J0 r = |Real.cos c| * |J0 r| := by
    rw [← abs_mul, abs_of_pos hCos]
  rw [abs_mul, hS, hCosEq, hC, hJ0, ← mul_assoc] at hSin
  exact (mul_lt_mul_iff_left₀ hJ1).mp hSin
theorem contact_collar_lt_881_of_root_lower (m : ℕ) {j : ℝ}
    (hj : 38315 / 10000 + ((m : ℝ) - 1) * π < j) :
    ((m : ℝ) + 1 / 2) * π - j < 881 / 1000 := by
  have hπ := Real.pi_lt_d4
  nlinarith only [hj, hπ]
end Krzyz.BesselIntegral
end Replay_BesselContactCollar
noncomputable section Replay_BesselPruefer
namespace Krzyz.BesselPruefer
open Set MeasureTheory Filter
open scoped Topology
def energy (u : ℝ → ℝ) (x : ℝ) : ℝ := (deriv u x) ^ 2 + (u x) ^ 2
def rate (μ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := 1 - (μ / x ^ 2) * (u x) ^ 2 / energy u x
theorem energy_deriv {μ : ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ (deriv u) x)
    (hode : deriv (deriv u) x = -(1 - μ / x ^ 2) * u x) :
    HasDerivAt (energy u) (2 * (μ / x ^ 2) * u x * deriv u x) x := by
  have hu' := hu.hasDerivAt
  have hv' := hv.hasDerivAt.congr_deriv hode
  have hf := (hv'.fun_mul hv').fun_add (hu'.fun_mul hu')
  have hF : HasDerivAt (energy u)
      ((-(1 - μ / x ^ 2) * u x * deriv u x + deriv u x * (-(1 - μ / x ^ 2) * u x)) +
        (deriv u x * u x + u x * deriv u x)) x := by
    change HasDerivAt (fun t => (deriv u t) ^ 2 + (u t) ^ 2) _ x
    simpa only [pow_two] using hf
  apply hF.congr_deriv
  ring
theorem energy_pos {μ : ℝ} (hμ : 0 ≤ μ) {u : ℝ → ℝ}
    (hu : ∀ x : ℝ, 1 ≤ x → DifferentiableAt ℝ u x)
    (hv : ∀ x : ℝ, 1 ≤ x → DifferentiableAt ℝ (deriv u) x)
    (hode : ∀ x : ℝ, 1 ≤ x → deriv (deriv u) x = -(1 - μ / x ^ 2) * u x)
    (h₁ : u 1 ≠ 0) {x : ℝ} (hx : 1 ≤ x) : 0 < energy u x := by
  let F := fun x : ℝ => Real.exp (μ * x) * energy u x
  have hFd (t : ℝ) (ht : 1 ≤ t) :
      HasDerivAt F (Real.exp (μ * t) * (μ * energy u t + 2 * (μ / t ^ 2) * u t * deriv u t)) t := by
    have hE := energy_deriv (hu t ht) (hv t ht) (hode t ht)
    have hExp := ((hasDerivAt_id' t).const_mul μ).exp
    apply (hExp.fun_mul hE).congr_deriv
    simp only [mul_one]
    ring
  have hFM : MonotoneOn F (Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t ht => (hFd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hFd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : 1 ≤ t := interior_subset ht
    rw [(hFd t ht').deriv]
    apply mul_nonneg (Real.exp_pos _).le
    have hsq : 1 ≤ t ^ 2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one ht' 2
    have hp₀ : 0 ≤ μ / t ^ 2 := div_nonneg hμ (sq_nonneg _)
    have hp₁ : μ / t ^ 2 ≤ μ := div_le_self hμ hsq
    have hE₀ : 0 ≤ energy u t := by unfold energy; positivity
    have hE₁ : 0 ≤ energy u t + 2 * u t * deriv u t := by
      unfold energy
      nlinarith only [sq_nonneg (u t + deriv u t)]
    calc
      0 ≤ (μ - μ / t ^ 2) * energy u t + μ / t ^ 2 * (energy u t + 2 * u t * deriv u t) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hp₁) hE₀) (mul_nonneg hp₀ hE₁)
      _ = _ := by ring
  have hE₁ : 0 < energy u 1 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₁)
  have hMem : (1 : ℝ) ∈ Ici (1 : ℝ) := mem_Ici.mpr le_rfl
  have hPos := (mul_pos (Real.exp_pos _) hE₁).trans_le (hFM hMem hx hx)
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (μ * x))).mp hPos
theorem rate_bounds {μ : ℝ} (hμ : 0 ≤ μ) {u : ℝ → ℝ} {x : ℝ}
    (hE : 0 < energy u x) : 1 - μ / x ^ 2 ≤ rate μ u x ∧ rate μ u x ≤ 1 := by
  have hq : 0 ≤ μ / x ^ 2 := div_nonneg hμ (sq_nonneg _)
  have hU : (u x) ^ 2 ≤ energy u x := by unfold energy; exact le_add_of_nonneg_left (sq_nonneg _)
  have hprod : (μ / x ^ 2) * (u x) ^ 2 / energy u x ≤ μ / x ^ 2 :=
    (div_le_iff₀ hE).mpr (mul_le_mul_of_nonneg_left hU hq)
  unfold rate
  exact ⟨sub_le_sub_left hprod 1, sub_le_self _ (by positivity)⟩
theorem exists_phase_rate {μ : ℝ} (hμ : 0 ≤ μ) (hμ₁ : μ < 1) {u : ℝ → ℝ}
    (hu : ∀ x : ℝ, 1 ≤ x → DifferentiableAt ℝ u x)
    (hv : ∀ x : ℝ, 1 ≤ x → DifferentiableAt ℝ (deriv u) x)
    (hode : ∀ x : ℝ, 1 ≤ x → deriv (deriv u) x = -(1 - μ / x ^ 2) * u x)
    (h₁ : u 1 ≠ 0) :
    ∃ θ : ℝ → ℝ, θ 1 = 0 ∧
      (∀ x : ℝ, 1 ≤ x → HasDerivAt θ (rate μ u x) x) ∧ StrictMonoOn θ (Ici 1) ∧
      ∀ x y : ℝ, 1 ≤ x → x ≤ y →
        (y - x) - μ * (x⁻¹ - y⁻¹) ≤ θ y - θ x ∧ θ y - θ x ≤ y - x := by
  have hE (x : ℝ) (hx : 1 ≤ x) := energy_pos hμ hu hv hode h₁ hx
  have hRcont (x : ℝ) (hx : 1 ≤ x) : ContinuousAt (rate μ u) x := by
    have hx₀ : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
    have hU := (hu x hx).continuousAt
    have hV := (hv x hx).continuousAt
    have hPart : ContinuousAt (fun t : ℝ => μ / t ^ 2) x :=
      continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx₀)
    have hEcont : ContinuousAt (energy u) x := (hV.pow 2).add (hU.pow 2)
    exact continuousAt_const.sub ((hPart.mul (hU.pow 2)).div hEcont (hE x hx).ne')
  let r := fun x => rate μ u (max 1 x)
  have hRate : ContinuousOn (rate μ u) (Ici 1) := fun x hx => (hRcont x hx).continuousWithinAt
  have hRc : Continuous r :=
    hRate.comp_continuous (continuous_const.max continuous_id) (fun _ => mem_Ici.mpr (le_max_left _ _))
  let θ := fun x : ℝ => ∫ t in 1..x, r t
  have hθ₀ : θ 1 = 0 := by simp only [θ, intervalIntegral.integral_same]
  have hθ (x : ℝ) (hx : 1 ≤ x) : HasDerivAt θ (rate μ u x) x := by
    have hd := intervalIntegral.integral_hasDerivAt_right (hRc.intervalIntegrable 1 x)
      (hRc.measurable.stronglyMeasurable.stronglyMeasurableAtFilter) hRc.continuousAt
    simpa only [θ, r, max_eq_right hx] using hd
  have hθc : ContinuousOn θ (Ici 1) := fun x hx => (hθ x hx).continuousAt.continuousWithinAt
  have hθMono : StrictMonoOn θ (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) hθc ?_
    intro x hx
    have hx' : 1 ≤ x := interior_subset hx
    rw [(hθ x hx').deriv]
    have hSq : 1 ≤ x ^ 2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hx' 2
    have hq : μ / x ^ 2 ≤ μ := div_le_self hμ hSq
    exact (show 0 < 1 - μ / x ^ 2 by linarith only [hq, hμ₁]).trans_le (rate_bounds hμ (hE x hx')).1
  let g := fun x => θ x - x
  let k := fun x => θ x - x - μ * x⁻¹
  have hg (x : ℝ) (hx : 1 ≤ x) : HasDerivAt g (rate μ u x - 1) x :=
    (hθ x hx).fun_sub (hasDerivAt_id' x)
  have hk (x : ℝ) (hx : 1 ≤ x) : HasDerivAt k (rate μ u x - 1 + μ / x ^ 2) x := by
    have hx₀ := (zero_lt_one.trans_le hx).ne'
    apply ((hg x hx).fun_sub (((hasDerivAt_id' x).inv hx₀).const_mul μ)).congr_deriv
    ring
  have hGAnti : AntitoneOn g (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' : 1 ≤ x := interior_subset hx
    rw [(hg x hx').deriv]
    exact sub_nonpos.mpr (rate_bounds hμ (hE x hx')).2
  have hKMono : MonotoneOn k (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (hk x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hk x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' : 1 ≤ x := interior_subset hx
    rw [(hk x hx').deriv]
    linarith only [(rate_bounds hμ (hE x hx')).1]
  refine ⟨θ, hθ₀, hθ, hθMono, ?_⟩
  intro x y hx hxy
  have hgxy := hGAnti hx (hx.trans hxy) hxy
  have hkxy := hKMono hx (hx.trans hxy) hxy
  dsimp only [g] at hgxy
  dsimp only [k] at hkxy
  constructor
  · linarith only [hkxy]
  · linarith only [hgxy]
open Complex
def state (u : ℝ → ℝ) (x : ℝ) : ℂ :=
  (((deriv u x : ℝ) : ℂ) + (u x : ℂ) * I) / (Real.sqrt (energy u x) : ℂ)
theorem oscillator_algebra (u v h : ℝ) (hn : v ^ 2 + u ^ 2 ≠ 0) :
    (((-(1 - h) * u : ℝ) : ℂ) + (v : ℂ) * I) =
      ((((h * u * v / (v ^ 2 + u ^ 2) : ℝ) : ℂ)) +
        (((1 - h * u ^ 2 / (v ^ 2 + u ^ 2) : ℝ) : ℂ)) * I) * ((v : ℂ) + (u : ℂ) * I) := by
  have hRe (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).re = a := by simp
  have hIm (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).im = b := by simp
  apply Complex.ext
  · simp only [mul_re, hRe, hIm]
    field_simp [hn]
    ring
  · simp only [mul_im, hRe, hIm]
    field_simp [hn]
    ring
theorem state_hasDerivAt {μ : ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ (deriv u) x)
    (hode : deriv (deriv u) x = -(1 - μ / x ^ 2) * u x) (hE : 0 < energy u x) :
    HasDerivAt (state u) ((rate μ u x : ℂ) * I * state u x) x := by
  let Z := fun t : ℝ => ((deriv u t : ℝ) : ℂ) + (u t : ℂ) * I
  let R := fun t : ℝ => Real.sqrt (energy u t)
  let p := rate μ u x
  let g := (μ / x ^ 2) * u x * deriv u x / energy u x
  have hRd : HasDerivAt R (g * R x) x := by
    have hh := (energy_deriv hu hv hode).sqrt hE.ne'
    apply hh.congr_deriv
    have hs : R x ^ 2 = energy u x := Real.sq_sqrt hE.le
    change 2 * (μ / x ^ 2) * u x * deriv u x / (2 * R x) =
      (μ / x ^ 2) * u x * deriv u x / energy u x * R x
    rw [← hs]
    field_simp [show R x ≠ 0 from (Real.sqrt_pos_of_pos hE).ne']
  have hZd : HasDerivAt Z (((g : ℂ) + (p : ℂ) * I) * Z x) x := by
    have hZ := ((hv.hasDerivAt.congr_deriv hode).ofReal_comp).fun_add
      (hu.hasDerivAt.ofReal_comp.mul_const I)
    exact hZ.congr_deriv (oscillator_algebra (u x) (deriv u x) (μ / x ^ 2) hE.ne')
  have hRn : (R x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hE).ne'
  apply (hZd.div hRd.ofReal_comp hRn).congr_deriv
  change (((g : ℂ) + (p : ℂ) * I) * Z x * (R x : ℂ) - Z x * ((g * R x : ℝ) : ℂ)) /
      (R x : ℂ) ^ 2 = (p : ℂ) * I * (Z x / (R x : ℂ))
  rw [Complex.ofReal_mul]
  field_simp [hRn]
  ring
theorem state_eq_rotation_of_phase {μ : ℝ} (hμ : 0 ≤ μ) {u θ : ℝ → ℝ}
    (hu : ∀ x : ℝ, 1 ≤ x → DifferentiableAt ℝ u x)
    (hv : ∀ x : ℝ, 1 ≤ x → DifferentiableAt ℝ (deriv u) x)
    (hode : ∀ x : ℝ, 1 ≤ x → deriv (deriv u) x = -(1 - μ / x ^ 2) * u x)
    (h₁ : u 1 ≠ 0) (hθ₀ : θ 1 = 0)
    (hθ : ∀ x : ℝ, 1 ≤ x → HasDerivAt θ (rate μ u x) x) {x : ℝ} (hx : 1 ≤ x) :
    state u x = state u 1 * Complex.exp ((θ x : ℂ) * I) := by
  let F := fun x : ℝ => state u x * Complex.exp (-(θ x : ℂ) * I)
  have hFd (t : ℝ) (ht : 1 ≤ t) : HasDerivAt F (0 : ℂ) t := by
    have hS := state_hasDerivAt (hu t ht) (hv t ht) (hode t ht) (energy_pos hμ hu hv hode h₁ ht)
    have hExp := (((hθ t ht).ofReal_comp).neg.mul_const I).cexp
    apply (hS.fun_mul hExp).congr_deriv
    ring
  have hFdiff : DifferentiableOn ℝ F (Ici 1) := fun t ht => (hFd t ht).differentiableAt.differentiableWithinAt
  have hp (t : ℝ) (ht : t ∈ Ici (1 : ℝ)) : fderivWithin ℝ F (Ici 1) t = 0 := by
    have he := (hFd t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ _ ht)
    simpa using he
  have hOne : (1 : ℝ) ∈ Ici (1 : ℝ) := mem_Ici.mpr le_rfl
  have hConst := (convex_Ici (1 : ℝ)).is_const_of_fderivWithin_eq_zero hFdiff hp hx hOne
  have hF₁ : F 1 = state u 1 := by simp only [F, hθ₀, ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
  calc
    state u x = F x * Complex.exp ((θ x : ℂ) * I) := by
      rw [show F x = state u x * Complex.exp (-(θ x : ℂ) * I) from rfl, mul_assoc, ← Complex.exp_add,
        neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = _ := by rw [hConst, hF₁]
end Krzyz.BesselPruefer
end Replay_BesselPruefer
noncomputable section Replay_BesselPrueferRoots
namespace Krzyz.BesselPruefer
open Set
theorem state_im (u : ℝ → ℝ) (x : ℝ) :
    (state u x).im = u x / Real.sqrt (energy u x) := by
  simp [state]
theorem state_re (u : ℝ → ℝ) (x : ℝ) :
    (state u x).re = deriv u x / Real.sqrt (energy u x) := by
  simp [state]
theorem state_re_ne_zero_at_root {u : ℝ → ℝ} {r : ℝ}
    (hE : 0 < energy u r) (hr : u r = 0) : (state u r).re ≠ 0 := by
  have hd : deriv u r ≠ 0 := by
    intro he
    simp [energy, hr, he] at hE
  rw [state_re]
  exact div_ne_zero hd (Real.sqrt_pos_of_pos hE).ne'
theorem displacement_div_sqrt_energy_eq_sin_from_root {u θ : ℝ → ℝ} {r x : ℝ}
    (hr : 1 ≤ r) (hr₀ : u r = 0) (hx : 1 ≤ x)
    (hS : ∀ t : ℝ, 1 ≤ t → state u t = state u 1 * Complex.exp ((θ t : ℂ) * Complex.I)) :
    u x / Real.sqrt (energy u x) = (state u r).re * Real.sin (θ x - θ r) := by
  have hArg : (θ r : ℂ) * Complex.I + ((θ x - θ r : ℝ) : ℂ) * Complex.I =
      (θ x : ℂ) * Complex.I := by
    push_cast
    ring
  have hRot : state u x = state u r * Complex.exp (((θ x - θ r : ℝ) : ℂ) * Complex.I) := by
    rw [hS x hx, hS r hr, mul_assoc, ← Complex.exp_add, hArg]
  have hIm₀ : (state u r).im = 0 := by rw [state_im, hr₀, zero_div]
  have hExpIm : (Complex.exp (((θ x - θ r : ℝ) : ℂ) * Complex.I)).im = Real.sin (θ x - θ r) := by
    simp [Complex.exp_im]
  calc
    u x / Real.sqrt (energy u x) = (state u x).im := (state_im u x).symm
    _ = _ := by simp only [hRot, Complex.mul_im, hIm₀, hExpIm, zero_mul, add_zero]
theorem root_iff_sin_phase_sub_eq_zero {u θ : ℝ → ℝ} {r x : ℝ}
    (hr : 1 ≤ r) (hr₀ : u r = 0) (hx : 1 ≤ x)
    (hE : ∀ t : ℝ, 1 ≤ t → 0 < energy u t)
    (hS : ∀ t : ℝ, 1 ≤ t → state u t = state u 1 * Complex.exp ((θ t : ℂ) * Complex.I)) :
    u x = 0 ↔ Real.sin (θ x - θ r) = 0 := by
  have hxE := (Real.sqrt_pos_of_pos (hE x hx)).ne'
  have hrRe := state_re_ne_zero_at_root (hE r hr) hr₀
  have hD : u x / Real.sqrt (energy u x) = 0 ↔ u x = 0 := by
    simp only [div_eq_zero_iff, hxE, or_false]
  rw [← hD, displacement_div_sqrt_energy_eq_sin_from_root hr hr₀ hx hS]
  exact mul_eq_zero_iff_left hrRe
theorem pi_le_sub_of_roots {u θ : ℝ → ℝ} {r x : ℝ}
    (hr : 1 ≤ r) (hrx : r < x) (hr₀ : u r = 0) (hx₀ : u x = 0)
    (hE : ∀ t : ℝ, 1 ≤ t → 0 < energy u t)
    (hS : ∀ t : ℝ, 1 ≤ t → state u t = state u 1 * Complex.exp ((θ t : ℂ) * Complex.I))
    (hMono : StrictMonoOn θ (Ici 1)) (hStep : θ x - θ r ≤ x - r) : Real.pi ≤ x - r := by
  have hx := hr.trans hrx.le
  have hPos : 0 < θ x - θ r := sub_pos.mpr (hMono hr hx hrx)
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp ((root_iff_sin_phase_sub_eq_zero hr hr₀ hx hE hS).mp hx₀)
  have hkPos : 0 < (k : ℝ) := pos_of_mul_pos_left (hk.symm ▸ hPos) Real.pi_pos.le
  have hkInt : 0 < k := by exact_mod_cast hkPos
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  calc
    Real.pi = 1 * Real.pi := (one_mul _).symm
    _ ≤ (k : ℝ) * Real.pi := mul_le_mul_of_nonneg_right hkOne Real.pi_pos.le
    _ = θ x - θ r := hk
    _ ≤ x - r := hStep
theorem exists_indexed_roots_from {μ : ℝ} (hμ : 0 ≤ μ) {u θ : ℝ → ℝ} {r : ℝ}
    (hr : 1 ≤ r) (hr₀ : u r = 0)
    (hE : ∀ t : ℝ, 1 ≤ t → 0 < energy u t)
    (hS : ∀ t : ℝ, 1 ≤ t → state u t = state u 1 * Complex.exp ((θ t : ℂ) * Complex.I))
    (hC : ContinuousOn θ (Ici 1)) (hMono : StrictMonoOn θ (Ici 1))
    (hStep : ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      (y - x) - μ * (x⁻¹ - y⁻¹) ≤ θ y - θ x ∧ θ y - θ x ≤ y - x) :
    ∃ root : ℕ → ℝ, root 0 = r ∧ StrictMono root ∧
      (∀ k : ℕ, θ (root k) - θ r = k * Real.pi) ∧
      (∀ k : ℕ, u (root k) = 0 ∧ r + k * Real.pi ≤ root k ∧
        root k ≤ r + k * Real.pi + μ / r) ∧
      ∀ x : ℝ, r ≤ x → (u x = 0 ↔ ∃ k : ℕ, root k = x) := by
  have hrp := zero_lt_one.trans_le hr
  have hLevel (k : ℕ) : ∃ x : ℝ, r ≤ x ∧ θ x - θ r = k * Real.pi := by
    let t := (k : ℝ) * Real.pi
    let b := r + t + μ / r
    have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le
    have hrb : r ≤ b := by dsimp only [b]; linarith only [ht, div_nonneg hμ hrp.le]
    have hbP : 0 < b := hrp.trans_le hrb
    have hbL := (hStep r b hr hrb).1
    have htθ : t ≤ θ b - θ r := by
      calc
        t ≤ t + μ * b⁻¹ := le_add_of_nonneg_right (mul_nonneg hμ (inv_nonneg.mpr hbP.le))
        _ = (b - r) - μ * (r⁻¹ - b⁻¹) := by
          dsimp only [b]
          rw [div_eq_mul_inv]
          ring
        _ ≤ θ b - θ r := hbL
    have hCt : ContinuousOn (fun x => θ x - θ r) (Icc r b) :=
      (hC.mono fun _ hx => hr.trans hx.1).sub continuousOn_const
    have htarget : t ∈ Icc (θ r - θ r) (θ b - θ r) := ⟨by simpa only [sub_self] using ht, htθ⟩
    obtain ⟨x, hx, hxval⟩ := intermediate_value_Icc hrb hCt htarget
    exact ⟨x, hx.1, hxval⟩
  let root := fun k => Classical.choose (hLevel k)
  have hSpec (k : ℕ) : r ≤ root k ∧ θ (root k) - θ r = k * Real.pi := Classical.choose_spec (hLevel k)
  have hRootMem (k : ℕ) : root k ∈ Ici 1 := hr.trans (hSpec k).1
  have hRoot0 : root 0 = r := by
    apply hMono.injOn (hRootMem 0) hr
    exact sub_eq_zero.mp (by simpa only [Nat.cast_zero, zero_mul] using (hSpec 0).2)
  have hRootMono : StrictMono root := by
    intro k l hkl
    have hmul : (k : ℝ) * Real.pi < (l : ℝ) * Real.pi :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hkl) Real.pi_pos
    have hθlt : θ (root k) < θ (root l) := by linarith only [(hSpec k).2, (hSpec l).2, hmul]
    exact hMono.lt_iff_lt (hRootMem k) (hRootMem l) |>.mp hθlt
  have hRootZero (k : ℕ) : u (root k) = 0 := by
    apply (root_iff_sin_phase_sub_eq_zero hr hr₀ (hRootMem k) hE hS).mpr
    rw [(hSpec k).2, Real.sin_nat_mul_pi]
  refine ⟨root, hRoot0, hRootMono, fun k => (hSpec k).2, ?_, ?_⟩
  · intro k
    have hstep := hStep r (root k) hr (hSpec k).1
    have hPos : 0 < root k := zero_lt_one.trans_le (hRootMem k)
    have hterm : 0 ≤ μ * (root k)⁻¹ := mul_nonneg hμ (inv_nonneg.mpr hPos.le)
    rw [(hSpec k).2] at hstep
    refine ⟨hRootZero k, by linarith only [hstep.2], ?_⟩
    rw [div_eq_mul_inv]
    linarith only [hstep.1, hterm, mul_sub μ r⁻¹ ((root k)⁻¹)]
  · intro x hx
    refine ⟨?_, fun ⟨k, hk⟩ => hk ▸ hRootZero k⟩
    intro hZero
    have hSin := (root_iff_sin_phase_sub_eq_zero hr hr₀ (hr.trans hx) hE hS).mp hZero
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hSin
    have hNonneg : 0 ≤ θ x - θ r := sub_nonneg.mpr (hMono.monotoneOn hr (hr.trans hx) hx)
    have hkNonneg : 0 ≤ (k : ℝ) := nonneg_of_mul_nonneg_left (hk.symm ▸ hNonneg) Real.pi_pos
    have hkInt : 0 ≤ k := by exact_mod_cast hkNonneg
    have hCast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hkInt)
    refine ⟨k.toNat, hMono.injOn (hRootMem _) (hr.trans hx) ?_⟩
    linarith only [(hSpec k.toNat).2, hk, congrArg (· * Real.pi) hCast]
end Krzyz.BesselPruefer
end Replay_BesselPrueferRoots
noncomputable section Replay_BesselContactRoots
namespace Krzyz.BesselIntegral
open Filter Set
open scoped Topology
theorem hasDerivAt_deriv_oscillator {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv oscillator) (-(1 - (3 / 4 : ℝ) / x ^ 2) * oscillator x) x := by
  have hV := hasDerivAt_oscillatorVelocity hx
  have hEq : deriv oscillator =ᶠ[𝓝 x] oscillatorVelocity := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hasDerivAt_oscillator hy).deriv
  have hCoefficient : (3 / 4 : ℝ) / x ^ 2 = 3 / (4 * x ^ 2) := by rw [div_div]
  simpa only [hCoefficient] using hV.congr_of_eventuallyEq hEq
theorem oscillator_eq_zero_iff {x : ℝ} (hx : 0 < x) : oscillator x = 0 ↔ J1 x = 0 := by
  unfold oscillator
  exact mul_eq_zero_iff_left (Real.sqrt_pos_of_pos hx).ne'
theorem exists_contact_roots :
    ∃ j : ℕ → ℝ, StrictMono j ∧ (∀ k, J1 (j k) = 0) ∧
      (∀ k : ℕ, 38315 / 10000 + k * Real.pi < j k) ∧
      (∀ k : ℕ, j k < ((k : ℝ) + 3 / 2) * Real.pi) ∧
      (∀ x : ℝ, 0 < x → (J1 x = 0 ↔ ∃ k : ℕ, j k = x)) ∧
      (∀ k : ℕ, ∀ x : ℝ, ((k : ℝ) + 1 / 2) * Real.pi < x → x < j k →
        0 < (-1 : ℝ) ^ k * J1 x) := by
  have hμ : 0 ≤ (3 / 4 : ℝ) := by norm_num
  have hμ₁ : (3 / 4 : ℝ) < 1 := by norm_num
  have hu (x : ℝ) (hx : 1 ≤ x) : DifferentiableAt ℝ oscillator x :=
    (hasDerivAt_oscillator (zero_lt_one.trans_le hx)).differentiableAt
  have hv (x : ℝ) (hx : 1 ≤ x) : DifferentiableAt ℝ (deriv oscillator) x :=
    (hasDerivAt_deriv_oscillator (zero_lt_one.trans_le hx)).differentiableAt
  have hODE (x : ℝ) (hx : 1 ≤ x) :
      deriv (deriv oscillator) x = -(1 - (3 / 4 : ℝ) / x ^ 2) * oscillator x :=
    (hasDerivAt_deriv_oscillator (zero_lt_one.trans_le hx)).deriv
  have h₁ : oscillator 1 ≠ 0 :=
    (mul_pos (Real.sqrt_pos_of_pos zero_lt_one) (J1_pos_of_le_one zero_lt_one le_rfl)).ne'
  obtain ⟨θ, hθ₀, hθ, hMono, hStep⟩ := BesselPruefer.exists_phase_rate hμ hμ₁ hu hv hODE h₁
  have hE (x : ℝ) (hx : 1 ≤ x) := BesselPruefer.energy_pos hμ hu hv hODE h₁ hx
  have hS (x : ℝ) (hx : 1 ≤ x) :=
    BesselPruefer.state_eq_rotation_of_phase hμ hu hv hODE h₁ hθ₀ hθ hx
  let L : ℝ := 38315 / 10000
  have hL₁ : 1 ≤ L := by norm_num [L]
  have hL4 : L ≤ 4 := by norm_num [L]
  have hPosL : 0 < oscillator L := mul_pos (Real.sqrt_pos_of_pos (zero_lt_one.trans_le hL₁)) J1_pos_at_38315
  have hNeg4 : oscillator 4 < 0 := mul_neg_of_pos_of_neg (Real.sqrt_pos_of_pos (by norm_num)) J1_neg_at_four
  have hC : ContinuousOn oscillator (Icc L 4) := fun x hx =>
    (hu x (hL₁.trans hx.1)).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hr₀⟩ := intermediate_value_Icc' hL4 hC
    (show (0 : ℝ) ∈ Icc (oscillator 4) (oscillator L) from ⟨hNeg4.le, hPosL.le⟩)
  have hrL : L < r := lt_of_le_of_ne hr.1 (fun he => hPosL.ne' (he.symm ▸ hr₀))
  have hr4 : r < 4 := lt_of_le_of_ne hr.2 (fun he => hNeg4.ne (he ▸ hr₀))
  have hr1 : 1 ≤ r := hL₁.trans hr.1
  have hrp := zero_lt_one.trans_le hr1
  have hθc : ContinuousOn θ (Ici 1) := fun x hx => (hθ x hx).continuousAt.continuousWithinAt
  obtain ⟨j, hj₀, hjMono, hjPhase, hjSpec, hjAll⟩ :=
    BesselPruefer.exists_indexed_roots_from hμ hr1 hr₀ hE hS hθc hMono hStep
  have hjMem (k : ℕ) : 1 ≤ j k := hr1.trans (by rw [← hj₀]; exact hjMono.monotone (Nat.zero_le _))
  have hjLo (k : ℕ) : L + k * Real.pi < j k := by linarith only [hrL, (hjSpec k).2.1]
  have hDiv : (3 / 4 : ℝ) / r < 1 / 4 := by
    apply (div_lt_iff₀ hrp).mpr
    dsimp only [L] at hrL
    linarith only [hrL]
  have hjHi (k : ℕ) : j k < ((k : ℝ) + 3 / 2) * Real.pi := by
    linarith only [(hjSpec k).2.2, hr4, hDiv, Real.pi_gt_three]
  have hRootJ (k : ℕ) : J1 (j k) = 0 :=
    (oscillator_eq_zero_iff (zero_lt_one.trans_le (hjMem k))).mp (hjSpec k).1
  have hBeforeNoRoot (x : ℝ) (hx : 1 ≤ x) (hxr : x < r) : oscillator x ≠ 0 := by
    intro h₀
    have hsep := BesselPruefer.pi_le_sub_of_roots hx hxr h₀ hr₀ hE hS hMono (hStep x r hx hxr.le).2
    linarith only [Real.pi_gt_three, hx, hr4, hsep]
  have hFour1 : 1 ≤ (4 : ℝ) := by norm_num
  have hFourStep := (hStep r 4 hr1 hr4.le).2
  have hFourAbove : 0 < θ 4 - θ r := sub_pos.mpr (hMono hr1 hFour1 hr4)
  have hFourBelow : θ 4 - θ r < Real.pi := by linarith only [hFourStep, hr1, Real.pi_gt_three]
  have hsNeg : (BesselPruefer.state oscillator r).re < 0 := by
    have hh := div_neg_of_neg_of_pos hNeg4 (Real.sqrt_pos_of_pos (hE 4 hFour1))
    rw [BesselPruefer.displacement_div_sqrt_energy_eq_sin_from_root hr1 hr₀ hFour1 hS] at hh
    apply (mul_lt_mul_iff_left₀ (Real.sin_pos_of_pos_of_lt_pi hFourAbove hFourBelow)).mp
    simpa only [zero_mul] using hh
  refine ⟨j, hjMono, hRootJ, hjLo, hjHi, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, fun ⟨k, hk⟩ => hk ▸ hRootJ k⟩
    intro hZero
    by_cases hsmall : x ≤ 1
    · exact ((J1_pos_of_le_one hx hsmall).ne' hZero).elim
    have hx₁ : 1 ≤ x := (lt_of_not_ge hsmall).le
    have hu0 := (oscillator_eq_zero_iff hx).mpr hZero
    have hxr : r ≤ x := le_of_not_gt fun hh => hBeforeNoRoot x hx₁ hh hu0
    exact (hjAll x hxr).mp hu0
  · intro k x hxl hxu
    have hx : 1 ≤ x := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hq : (1 / 2 : ℝ) ≤ (k : ℝ) + 1 / 2 := by linarith only [hk]
      have hh := mul_le_mul_of_nonneg_right hq Real.pi_pos.le
      linarith only [hh, hxl, Real.pi_gt_three]
    have hxE := Real.sqrt_pos_of_pos (hE x hx)
    have hxP := zero_lt_one.trans_le hx
    have hDisp := BesselPruefer.displacement_div_sqrt_energy_eq_sin_from_root hr1 hr₀ hx hS
    have hSigned : 0 < (-1 : ℝ) ^ k * oscillator x := by
      cases k with
      | zero =>
        have hxr : x < r := hxu.trans_eq hj₀
        have hNeg : θ x - θ r < 0 := sub_neg.mpr (hMono hx hr1 hxr)
        have hStep₀ := (hStep x r hx hxr.le).2
        have hπ : -Real.pi < θ x - θ r := by linarith only [hStep₀, hr4, hx, Real.pi_gt_three]
        have hdiv : 0 < oscillator x / Real.sqrt (BesselPruefer.energy oscillator x) := by
          rw [hDisp]
          exact mul_pos_of_neg_of_neg hsNeg (Real.sin_neg_of_neg_of_neg_pi_lt hNeg hπ)
        simpa only [pow_zero, one_mul, zero_mul] using (lt_div_iff₀ hxE).mp hdiv
      | succ k =>
        have hLow : j k < x := by
          apply (hjHi k).trans
          push_cast at hxl
          linarith only [hxl]
        let d := θ x - θ (j k)
        have hd₀ : 0 < d := sub_pos.mpr (hMono (hjMem k) hx hLow)
        have hdπ : d < Real.pi := by
          have hh := hMono hx (hjMem (k+1)) hxu
          have hnext := hjPhase (k+1)
          push_cast at hnext
          dsimp only [d]
          linarith only [hh, hnext, hjPhase k]
        have hArg : θ x - θ r = d + (k : ℝ) * Real.pi := by dsimp only [d]; linarith only [hjPhase k]
        have hSq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; simp
        have hEq : ((-1 : ℝ) ^ k.succ * oscillator x) / Real.sqrt (BesselPruefer.energy oscillator x) =
            -(BesselPruefer.state oscillator r).re * Real.sin d := by
          rw [mul_div_assoc, hDisp, hArg, Real.sin_add_nat_mul_pi, pow_succ]
          calc
            _ = -(BesselPruefer.state oscillator r).re * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * Real.sin d := by ring
            _ = _ := by rw [hSq, mul_one]
        have hp : 0 < -(BesselPruefer.state oscillator r).re * Real.sin d :=
          mul_pos (neg_pos.mpr hsNeg) (Real.sin_pos_of_pos_of_lt_pi hd₀ hdπ)
        rw [← hEq] at hp
        simpa only [zero_mul] using (lt_div_iff₀ hxE).mp hp
    have hTransfer : 0 < Real.sqrt x * ((-1 : ℝ) ^ k * J1 x) := by
      unfold oscillator at hSigned
      simpa only [mul_left_comm] using hSigned
    exact (mul_pos_iff_of_pos_left (Real.sqrt_pos_of_pos hxP)).mp hTransfer
end Krzyz.BesselIntegral
end Replay_BesselContactRoots
noncomputable section Replay_BesselCapOffset
namespace Krzyz.BesselIntegral
open Set
open scoped Real
theorem inward_offsets_lt_881_of_bessel (m : ℕ) (hm : 0 < m) {α β : ℝ}
    (hα : |α| < π / 2) (hβ : |β| < π / 2) :
    let r := (m : ℝ) * π - (α + β) / 2
    let c := (m : ℝ) * π + (α - β) / 2
    0 < Real.cos c * J0 r → |Real.sin c * J1 r| < Real.cos c * J0 r →
      α < 881 / 1000 ∧ β < 881 / 1000 := by
  dsimp only
  intro hCos hSin
  let k := m - 1
  have hk : k + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm.ne')
  have hCast : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk.symm
  let r := (m : ℝ) * π - (α + β) / 2
  let δ := (α - β) / 2
  let c := (m : ℝ) * π + δ
  let σ := (-1 : ℝ) ^ k
  have hδ : |δ| < π / 2 := by
    apply abs_lt.mpr
    dsimp only [δ]
    exact ⟨by linarith only [(abs_lt.mp hα).1,(abs_lt.mp hβ).2],
      by linarith only [(abs_lt.mp hα).2,(abs_lt.mp hβ).1]⟩
  have hInterior : ((k : ℝ) + 1 / 2) * π < r := by
    dsimp only [r]
    rw [hCast]
    linarith only [(abs_lt.mp hα).2,(abs_lt.mp hβ).2]
  have hr : 0 < r := (mul_pos (by positivity) Real.pi_pos).trans hInterior
  have hCδ : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hδ)
  have hPhase : Real.cos c = -σ * Real.cos δ := by
    dsimp only [c,σ]
    rw [Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, ← hk, pow_succ]
    ring
  have hCosActual : 0 < Real.cos c * J0 r := hCos
  have hSigma0 : σ * J0 r < 0 := by
    rw [hPhase] at hCosActual
    apply neg_pos.mp
    apply (mul_pos_iff_of_pos_left hCδ).mp
    rw [show Real.cos δ * -(σ * J0 r) = (-σ * Real.cos δ) * J0 r by ring]
    exact hCosActual
  obtain ⟨j, _, _, hLo, _, _, hSign⟩ := exists_contact_roots
  have hSigned (x : ℝ) (hx : x ∈ Ico r (j k)) : 0 < σ * J1 x :=
    hSign k x (hInterior.trans_le hx.1) hx.2
  let F := fun x => σ * J0 x
  have hF (x : ℝ) : HasDerivAt F (-(σ * J1 x)) x := by
    simpa only [F,mul_neg] using (hasDerivAt_J0 x).const_mul σ
  have hAnti : AntitoneOn F (Ico r (j k)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      (fun x _ => (hF x).continuousAt.continuousWithinAt)
      (fun x _ => (hF x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hF x).deriv]
    exact neg_nonpos.mpr (hSigned x (interior_subset hx)).le
  have hBranch (x : ℝ) (hx : x ∈ Ico r (j k)) : J1 x ≠ 0 ∧ 0 ≤ negativeRatio x := by
    have hJ := hSigned x hx
    have h1 : J1 x ≠ 0 := right_ne_zero_of_mul hJ.ne'
    have hS : σ ≠ 0 := left_ne_zero_of_mul hJ.ne'
    have hJ0 : σ * J0 x < 0 := (hAnti ⟨le_rfl, hx.1.trans_lt hx.2⟩ hx hx.1).trans_lt hSigma0
    refine ⟨h1, (show 0 < negativeRatio x from ?_).le⟩
    have he : negativeRatio x = -(σ * J0 x) / (σ * J1 x) := by
      unfold negativeRatio
      field_simp [h1,hS]
    rw [he]
    exact div_pos (neg_pos.mpr hJ0) hJ
  have hOff := max_inward_endpoint_offset_lt_of_arcsine m hr rfl hδ hCos hSin hBranch
  have hLo' : 38315 / 10000 + ((m : ℝ) - 1) * π < j k := by
    rw [hCast, add_sub_cancel_right]
    exact hLo k
  have hMax := hOff.trans (contact_collar_lt_881_of_root_lower m hLo')
  have hEqα : (m : ℝ) * π - r + δ = α := by dsimp only [r, δ]; ring
  have hEqβ : (m : ℝ) * π - r - δ = β := by dsimp only [r, δ]; ring
  rw [hEqα, hEqβ] at hMax
  exact ⟨(le_max_left _ _).trans_lt hMax, (le_max_right _ _).trans_lt hMax⟩
end Krzyz.BesselIntegral
end Replay_BesselCapOffset
noncomputable section Replay_NominalCapCollar
namespace Krzyz.CosineContactLobes
open Set MeasureTheory BesselIntegral
open scoped Real
theorem exists_positive_span_with_inward_offsets {a b : ℝ} {k l : ℤ}
    (hWidth : π < b - a) (hLeft : |a - center k| < π / 2) (hRight : |b - center l| < π / 2)
    {R Q : ℝ → ℝ} (hQ : ContinuousOn Q (Icc a b)) (hPos : ∀ y ∈ Ioo a b, 0 < Q y)
    (hEq : ∀ y ∈ Ioo a b, R y = 2 * Real.cos y - Q y)
    (h0 : (∫ y : ℝ in Ioo a b, R y / Real.sqrt ((y - a) * (b - y))) = 0)
    (h1 : (∫ y : ℝ in Ioo a b, (y - (a + b) / 2) * R y / Real.sqrt ((y - a) * (b - y))) = 0) :
    ∃ m : ℕ, 0 < m ∧ l = k + (m : ℤ) ∧ a - center k < 881 / 1000 ∧ center l - b < 881 / 1000 := by
  obtain ⟨m, hm, hkl, hRelation⟩ := exists_positive_span hWidth hLeft hRight
  let c := (a + b) / 2
  let r := (b - a) / 2
  let α := a - center k
  let β := center l - b
  have hr : 0 < r := by dsimp only [r]; linarith only [hWidth, Real.pi_pos]
  have ha : c - r = a := by dsimp only [c,r]; ring
  have hb : c + r = b := by dsimp only [c,r]; ring
  have hSigns := bessel_signs_from_positive_exterior c hr
    (R := R) (Q := Q) (by simpa only [ha,hb] using hQ) (by simpa only [ha,hb] using hPos)
    (by simpa only [ha,hb] using hEq) (by simpa only [ha,hb] using h0) (by simpa only [ha,hb,c] using h1)
  have hβ : |β| < π / 2 := by simpa only [β,abs_sub_comm] using hRight
  have hR : (m : ℝ) * π - (α + β) / 2 = r := by
    dsimp only [α,β,r]; linarith only [hRelation]
  have hC : (m : ℝ) * π + (α - β) / 2 = c - center k := by
    dsimp only [α,β,c]; linarith only [hRelation]
  have hCos : Real.cos (c - center k) = Real.cos c := Real.cos_sub_int_mul_two_pi c k
  have hSin : Real.sin (c - center k) = Real.sin c := Real.sin_sub_int_mul_two_pi c k
  have hOff := inward_offsets_lt_881_of_bessel m hm hLeft hβ
  dsimp only at hOff
  rw [hR,hC,hCos,hSin] at hOff
  exact ⟨m, hm, hkl, hOff hSigns.1 hSigns.2⟩
end Krzyz.CosineContactLobes
end Replay_NominalCapCollar
noncomputable section Replay_ActualCapLengthOnPartition
namespace Krzyz.Proofs.ActualSourceCapChart
open Set MeasureTheory AtomMotion BoundaryClosed BoundaryCapMap BoundaryVariation BoundaryTrace
  BoundaryCapSupportPeriodization BoundaryActualExteriorSeries BoundaryPeriodizedWeld
open CosineContactLobes
theorem actual_cap_width_and_span_on_partition {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {cut : ℝ} {L R c : ι → ℝ}
    (hSigns : ∀ i, Signs n p i (L i) (R i) (c i)) :
    let q := (n : ℝ)
    let A := fun t => q * boundaryAngle q p t
    (∀ i, A cut < A (L i) ∧ A (R i) < A cut + 2 * Real.pi * q) →
    (∀ i j, i ≠ j → A (R i) < A (L j) ∨ A (R j) < A (L i)) →
    (∀ y ∈ Ico (A cut) (A cut + 2 * Real.pi * q),
      (∀ j, y ∉ Ioo (A (L j)) (A (R j))) → scaledTrace (Nat.cast_pos.mpr hn) p hp y = 0) →
    ∀ i,
      let a := A (L i)
      let b := A (R i)
      Real.pi < b - a ∧ 0 < Real.cos a ∧ 0 < Real.cos b ∧
        ∃ k l : ℤ, |a - center k| < Real.pi / 2 ∧ |b - center l| < Real.pi / 2 ∧
          ∃ m : ℕ, 0 < m ∧ l = k + (m : ℤ) ∧ a - center k < 881 / 1000 ∧ center l - b < 881 / 1000 := by
  dsimp only
  intro hInside hSep hZero i
  let q := (n : ℝ)
  let A := fun t => q * boundaryAngle q p t
  let T := 2 * Real.pi * q
  let α := A (L i)
  let β := A (R i)
  let G := shiftedCut T (variationTrace n hn p hp) (A ∘ L) (A ∘ R)
  let Q := fun t => ∑' j : {j : ι × ℤ // j ≠ (i, 0)}, lineTraceOperator (G j) t
  let v := seamVariationTrace n hn p hp (L i) (R i)
  have hq : 0 < q := Nat.cast_pos.mpr hn
  have hA : StrictMono A := fun _ _ ht =>
    mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp ht) hq
  have hab : α < β := hA ((hSigns i).left_lt.trans (hSigns i).right_lt)
  have ha : α ∈ Icc α β := ⟨le_rfl, hab.le⟩
  have hb : β ∈ Icc α β := ⟨hab.le, le_rfl⟩
  have hQ (y : ℝ) (hy : y ∈ Icc α β) : DifferentiableAt ℝ Q y ∧
        DifferentiableAt ℝ (deriv Q) y ∧ 0 < Q y ∧ 0 < deriv (deriv Q) y + Q y :=
    actual_exterior_series_data n hn p hMax hp hSite hSigns hInside hSep i hy
  have hIn (j : ι) : Ioo (A (L j)) (A (R j)) ⊆ Ico (A cut) (A cut + T) :=
    fun _ hx => ⟨((hInside j).1.trans hx.1).le, hx.2.trans (hInside j).2⟩
  have hDisj : Pairwise fun j k => Disjoint (Ioo (A (L j)) (A (R j))) (Ioo (A (L k)) (A (R k))) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro t htj htk
    rcases hSep j k hjk with h | h
    · exact (lt_irrefl t) (htj.2.trans (h.trans htk.1))
    · exact (lt_irrefl t) (htk.2.trans (h.trans htj.1))
  have hWeld (y : ℝ) (hy : y ∈ Ioo α β) : 2 * lineTraceOperator v y = 2 * Real.cos y - Q y := by
    change y ∈ Ioo (q * boundaryAngle q p (L i)) (q * boundaryAngle q p (R i)) at hy
    rw [← BoundaryTrace.image_scaledBoundaryAngle_Ioo hq p hp (L i) (R i)] at hy
    obtain ⟨θ,hθ,rfl⟩ := hy
    exact two_variation_line_eq_cos_sub_exterior n hn p hMax hp hSite hSigns hIn hDisj hZero i hθ
  have hQC : ContinuousOn Q (Icc α β) := fun y hy => (hQ y hy).1.continuousAt.continuousWithinAt
  obtain ⟨hWidth, hCosA, hCosB⟩ := (hSigns i).physical_width_and_end_cos_of_exterior hn hMax hp hSite Q
    hQC (hQ α ha).2.2.1.le (hQ β hb).2.2.1.le
    (fun y hy => (hQ y (Ioo_subset_Icc_self hy)).1.differentiableWithinAt)
    (fun y hy => (hQ y (Ioo_subset_Icc_self hy)).2.1.differentiableWithinAt)
    (fun y hy => (hQ y (Ioo_subset_Icc_self hy)).2.2.2.le) hWeld
  obtain ⟨k, hk, _⟩ := existsUnique_center_of_cos_pos hCosA
  obtain ⟨l, hl, _⟩ := existsUnique_center_of_cos_pos hCosB
  refine ⟨hWidth, hCosA, hCosB, k, l, hk, hl, ?_⟩
  have hMoments := (hSigns i).lineVariation_arcsine_moments_eq_zero hn hMax hp hSite
  let w := fun y => Real.sqrt ((y - α) * (β - y))
  let c₀ := (α + β) / 2
  have hScaling (f : ℝ → ℝ) :
      (∫ y in Ioo α β, f y * (2 * lineTraceOperator v y) / w y) =
        2 * ∫ y in Ioo α β, f y * lineTraceOperator v y / w y := by
    rw [← MeasureTheory.integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    change f y * (2 * lineTraceOperator v y) / w y = 2 * (f y * lineTraceOperator v y / w y)
    ring
  have hM0 : (∫ y in Ioo α β, (2 * lineTraceOperator v y) / w y) = 0 := by
    have hs := hScaling (fun _ => 1)
    simp only [one_mul] at hs
    exact hs.trans (by rw [show (∫ y in Ioo α β, lineTraceOperator v y / w y) = 0 from hMoments.1,
      mul_zero])
  have hM1 : (∫ y in Ioo α β, (y - c₀) * (2 * lineTraceOperator v y) / w y) = 0 := by
    rw [hScaling, show (∫ y in Ioo α β, (y - c₀) * lineTraceOperator v y / w y) = 0 from hMoments.2,
      mul_zero]
  exact exists_positive_span_with_inward_offsets hWidth hk hl hQC
    (fun y hy => (hQ y (Ioo_subset_Icc_self hy)).2.2.1) hWeld hM0 hM1
end Krzyz.Proofs.ActualSourceCapChart
end Replay_ActualCapLengthOnPartition
noncomputable section Replay_ActualRegularContact
namespace Krzyz.Proofs.ActualCapSupport
open Complex Set AtomMotion ContourAtomMotion BoundaryClosed
theorem phase_zero_iff_endpoint_of_separated_turn {ι : Type*} [Fintype ι]
    {n : ℕ} {p : Shape ι} {cut : ℝ} {L R c : ι → ℝ}
    (hSite : Function.Injective fun i => site (p.1 i))
    (hSign : ∀ i, ActualSourceCapChart.Signs n p i (L i) (R i) (c i))
    (hCut : ∀ i, cut < L i ∧ R i < cut + 2 * Real.pi)
    (hSep : ∀ i j, c i < c j → R i < L j)
    (Z : Finset ℂ) (hCard : Z.card = 2 * Fintype.card ι)
    (hZ : ∀ z, z ∈ Z ↔ (∀ i, site (p.1 i) ≠ z) ∧ phaseDeriv n p z = 0)
    {t : ℝ} (ht : t ∈ Ico cut (cut + 2 * Real.pi)) :
    ((∀ i, site (p.1 i) ≠ site t) ∧ phaseDeriv n p (site t) = 0) ↔
      ∃ i, t = L i ∨ t = R i := by
  classical
  let angle : ι ⊕ ι → ℝ := Sum.elim L R
  let label : ι ⊕ ι → ι := Sum.elim id id
  have hLR (i : ι) : L i < R i := (hSign i).left_lt.trans (hSign i).right_lt
  have hBounds (u : ι ⊕ ι) : angle u ∈ Icc (L (label u)) (R (label u)) := by
    cases u with
    | inl i => exact ⟨le_rfl, (hLR i).le⟩
    | inr i => exact ⟨(hLR i).le, le_rfl⟩
  have hTurn (u : ι ⊕ ι) : angle u ∈ Ico cut (cut + 2 * Real.pi) :=
    ⟨((hCut (label u)).1.trans_le (hBounds u).1).le,
      (hBounds u).2.trans_lt (hCut (label u)).2⟩
  have hc : Function.Injective c := by
    intro i j he
    apply hSite
    exact (hSign i).center.symm.trans ((congrArg site he).trans (hSign j).center)
  have hAngle : Function.Injective angle := by
    intro u v he
    have hLabels : label u = label v := by
      rcases lt_trichotomy (c (label u)) (c (label v)) with hl | hec | hr
      · exact ((lt_of_le_of_lt (hBounds u).2
          ((hSep _ _ hl).trans_le (hBounds v).1)).ne he).elim
      · exact hc hec
      · exact ((lt_of_le_of_lt (hBounds v).2
          ((hSep _ _ hr).trans_le (hBounds u).1)).ne he.symm).elim
    rcases u with i | i <;> rcases v with j | j
    · exact congrArg Sum.inl hLabels
    · change i = j at hLabels
      subst j
      exact ((hLR i).ne he).elim
    · change i = j at hLabels
      subst j
      exact ((hLR i).ne he.symm).elim
    · exact congrArg Sum.inr hLabels
  let E : (ι ⊕ ι) ↪ ℂ :=
    ⟨fun u => site (angle u), fun u v he =>
      hAngle (RealPhaseGapGeometry.site_injOn_turn cut (hTurn u) (hTurn v) he)⟩
  have hE (u : ι ⊕ ι) : E u ∈ Z := by
    apply (hZ _).mpr
    cases u with
    | inl i =>
        exact ⟨(hSign i).left_free (L i) ⟨le_rfl, (hSign i).left_lt⟩, (hSign i).left_zero⟩
    | inr i =>
        exact ⟨(hSign i).right_free (R i) ⟨(hSign i).right_lt, le_rfl⟩, (hSign i).right_zero⟩
  have hSubset : Finset.univ.map E ⊆ Z := by
    intro z hz
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz
    exact hE u
  have hExhaust : Finset.univ.map E = Z := by
    apply Finset.eq_of_subset_of_card_le hSubset
    rw [hCard, Finset.card_map, Finset.card_univ, Fintype.card_sum, two_mul]
  constructor
  · intro h
    have hz : site t ∈ Finset.univ.map E := hExhaust.symm ▸ (hZ _).mpr h
    obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hz
    have he : angle u = t := RealPhaseGapGeometry.site_injOn_turn cut (hTurn u) ht hu
    cases u with
    | inl i => exact ⟨i, Or.inl he.symm⟩
    | inr i => exact ⟨i, Or.inr he.symm⟩
  · rintro ⟨i, he | he⟩
    · subst t
      exact (hZ _).mp (hE (Sum.inl i))
    · subst t
      exact (hZ _).mp (hE (Sum.inr i))
theorem exists_regular_source_contact_partition {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i)) :
    ∃ (cut : ℝ) (L R c : ι → ℝ),
      (∀ i, ActualSourceCapChart.Signs n p i (L i) (R i) (c i)) ∧
      (∀ i, cut < L i ∧ R i < cut + 2 * Real.pi) ∧
      (∀ i j, c i < c j → R i < L j) ∧
      ({t ∈ Ico cut (cut + 2 * Real.pi) | 0 < zeroRadius (n : ℝ) p t} =
        ⋃ i, Ioo (L i) (R i)) ∧
      ∀ t ∈ Ico cut (cut + 2 * Real.pi), (∀ i, t ∉ Icc (L i) (R i)) →
        zeroRadius (n : ℝ) p t = 0 ∧ (∀ i, site (p.1 i) ≠ site t) ∧
          phaseDeriv n p (site t) ≠ 0 := by
  obtain ⟨cut, L, R, c, hSign, hCut, _, hSep, hSupport⟩ :=
    exists_source_partition_separated n hn p hMax hp hSite
  obtain ⟨Z, hCard, hZ⟩ := RealPhaseZeroSet.phase_zero_card_of_simple hn.ne' p hp hSite
    (fun z ha hz => (ActualPhaseCrossings.unit_and_simple_of_actual_phase_zero
      n hn.ne' p hMax hp hSite ha hz).2)
  refine ⟨cut, L, R, c, hSign, hCut, hSep, hSupport, ?_⟩
  intro t ht hContact
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hZero : zeroRadius (n : ℝ) p t = 0 := by
    apply le_antisymm _ (zeroRadius_nonneg _ _ _)
    apply le_of_not_gt
    intro hpos
    have hin : t ∈ ⋃ i, Ioo (L i) (R i) := by
      rw [← hSupport]
      exact ⟨ht, hpos⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hin
    exact hContact i ⟨hi.1.le, hi.2.le⟩
  have hAway (i : ι) : site (p.1 i) ≠ site t := by
    intro he
    have hpos := zeroRadius_pos_at_atom hq p hp t i he.symm
    rw [hZero] at hpos
    exact (lt_irrefl 0) hpos
  refine ⟨hZero, hAway, ?_⟩
  intro hPhase
  obtain ⟨i, hEnd | hEnd⟩ :=
    (phase_zero_iff_endpoint_of_separated_turn hSite hSign hCut hSep Z hCard hZ ht).mp
      ⟨hAway, hPhase⟩
  · exact hContact i ⟨hEnd.ge, hEnd.le.trans ((hSign i).left_lt.trans (hSign i).right_lt).le⟩
  · exact hContact i ⟨((hSign i).left_lt.trans (hSign i).right_lt).le.trans hEnd.ge, hEnd.le⟩
end Krzyz.Proofs.ActualCapSupport
end Replay_ActualRegularContact
noncomputable section Replay_BoundaryContactCosine
namespace Krzyz.Proofs.BoundaryContactCosine
open Complex Filter Set MeasureTheory AtomMotion BoundaryClosed BoundaryCapMap BoundaryVariation
  BoundaryCapSupportPeriodization BoundaryCapVariationPeriodization
open scoped Topology
theorem cos_pos_at_regular_contact_of_partition {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {cut : ℝ} {L R c : ι → ℝ}
    (hSigns : ∀ i, ActualSourceCapChart.Signs n p i (L i) (R i) (c i))
    (θ : ℝ) (hZeroRadius : zeroRadius (n : ℝ) p θ = 0)
    (hCrit : ContourAtomMotion.phaseDeriv n p (site θ) ≠ 0) :
    let q := (n : ℝ)
    let A := fun t => q * boundaryAngle q p t
    let y := A θ
    let v := variationTrace n hn p hp
    (∀ i, Ioo (A (L i)) (A (R i)) ⊆ Ico (A cut) (A cut + 2 * Real.pi * q)) →
    (Pairwise fun i j => Disjoint (Ioo (A (L i)) (A (R i))) (Ioo (A (L j)) (A (R j)))) →
    (∀ t ∈ Ico (A cut) (A cut + 2 * Real.pi * q),
      (∀ i, t ∉ Ioo (A (L i)) (A (R i))) → v t = 0) →
    (v =ᶠ[𝓝 y] (fun _ => 0)) →
    (∀ j : ι × ℤ, y + j.2 * (2 * Real.pi * q) ∉ Icc (A (L j.1)) (A (R j.1))) →
    0 < Real.cos y := by
  dsimp only
  intro hIn hDisj hZero hLocal hOutside
  let q := (n : ℝ)
  let A := fun t => q * boundaryAngle q p t
  let T := 2 * Real.pi * q
  let y := A θ
  let v := variationTrace n hn p hp
  let g := shiftedCut T v (A ∘ L) (A ∘ R)
  have hq : 0 < q := Nat.cast_pos.mpr hn
  have hT : 0 < T := mul_pos Real.two_pi_pos hq
  have hv : Continuous v := continuous_variationTrace n hn p hp
  have hperiod : Function.Periodic v T := periodic_variationTrace n hn p hp
  obtain ⟨M, hM⟩ := (hperiod.isBounded_of_continuous hT.ne' hv).exists_norm_le
  have hM₀ : 0 ≤ M := (norm_nonneg (v y)).trans (hM _ (mem_range_self y))
  have hMbound (t : ℝ) : |v t| ≤ M := by simpa only [Real.norm_eq_abs] using hM _ (mem_range_self t)
  have hC : ContDiffAt ℝ 2 v y := contDiffAt_const.congr_of_eventuallyEq hLocal
  obtain ⟨ρ, B, hρ, hB, hNear⟩ := exists_local_symmetric_quadratic_of_contDiffAt hC
  obtain ⟨hP, _⟩ := hasSum_periodized_cuts hq hB hM₀ hv.measurable hperiod hMbound
    hIn hDisj hZero (Or.inr hLocal) hρ hNear
  have hV0 (i : ι) := Signs.variationTrace_zero_at_endpoints hn hp (hSigns i)
  have hCut (i : ι) : g (i, 0) = seamVariationTrace n hn p hp (L i) (R i) := by
    funext t
    have hh := shiftedCut_eq_closed_of_endpoints_zero (T := T) (u := v)
      (L := A ∘ L) (R := A ∘ R) (fun j => (hV0 j).1) (fun j => (hV0 j).2) (i, 0) t
    simpa [g,A,v,seamVariationTrace] using hh
  have hLine (j : ι × ℤ) : 0 < lineTraceOperator (g j) y := by
    obtain ⟨i,k⟩ := j
    have he : lineTraceOperator (g (i,k)) y = lineTraceOperator (g (i,0)) (y + k * T) := by
      unfold lineTraceOperator
      simp_rw [show ∀ s, symmetricDeficit (g (i,k)) y s =
          symmetricDeficit (g (i,0)) (y + k * T) s from
        fun s => symmetricDeficit_shiftedCut T v (A ∘ L) (A ∘ R) i k y s]
    rw [he, hCut i]
    obtain ⟨_, _, _, _, hpos⟩ := (hSigns i).lineVariation_eq_source_exterior hn hMax hp hSite (hOutside (i,k))
    exact hpos
  have hOperator : 0 ≤ weldedTraceOperator q v (fun _ => 0) y := by
    have hEq : weldedTraceOperator q v (fun _ => 0) y = ∑' j : ι × ℤ, lineTraceOperator (g j) y := by
      simp only [weldedTraceOperator, symmetricDeficit, mul_zero, sub_zero, zero_div,
        integral_zero, add_zero]
      exact hP.tsum_eq.symm
    rw [hEq]
    exact tsum_nonneg fun j => (hLine j).le
  have hResidual := contactVariation_residual_pos n hn p hp hMax θ hZeroRadius hCrit hLocal
  change 0 < 2 * Real.cos y - weldedTraceOperator q v (fun _ => 0) y at hResidual
  linarith only [hResidual, hOperator]
end Krzyz.Proofs.BoundaryContactCosine
end Replay_BoundaryContactCosine
noncomputable section Replay_ActualContactChart
namespace Krzyz.Proofs.ActualCapSupport
open Complex Set AtomMotion BoundaryClosed BoundaryTrace BoundaryVariation ContourAtomMotion
  BoundaryCapSupportPeriodization CosineContactLobes
theorem exists_physical_partition_with_contact_cosine {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i)) :
    let q := (n : ℝ)
    let A := fun t => q * boundaryAngle q p t
    let u := scaledTrace (Nat.cast_pos.mpr hn) p hp
    ∃ (cut : ℝ) (L R c : ι → ℝ),
      (∀ i, ActualSourceCapChart.Signs n p i (L i) (R i) (c i)) ∧
      (∀ i, A cut < A (L i) ∧ A (R i) < A cut + 2 * Real.pi * q) ∧
      (∀ i j, c i < c j → A (R i) < A (L j)) ∧
      (∀ y ∈ Ico (A cut) (A cut + 2 * Real.pi * q),
        (∀ i, y ∉ Ioo (A (L i)) (A (R i))) → u y = 0 ∧ 0 < Real.cos y) ∧
      ∀ i, ∃ (k l : ℤ) (m : ℕ),
        |A (L i) - center k| < Real.pi / 2 ∧ |A (R i) - center l| < Real.pi / 2 ∧
        0 < m ∧ l = k + (m : ℤ) ∧ A (L i) - center k < 881 / 1000 ∧ center l - A (R i) < 881 / 1000 := by
  dsimp only
  let q := (n : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr hn
  let A := fun t => q * boundaryAngle q p t
  let T := 2 * Real.pi * q
  let u := scaledTrace hq p hp
  let v := variationTrace n hn p hp
  have hT : 0 < T := mul_pos Real.two_pi_pos hq
  have hA : StrictMono A := fun _ _ ht => mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp ht) hq
  obtain ⟨cut,L,R,c,hSigns,hSourceIn,hSourceSep,hSourceSupport,hRegular⟩ :=
    exists_regular_source_contact_partition n hn p hMax hp hSite
  have hTurn : A (cut + 2 * Real.pi) = A cut + T := by
    dsimp only [A,T]
    rw [boundaryAngle_add_two_pi hq p hp cut]
    ring
  have hSourceInside (i : ι) : Ioo (L i) (R i) ⊆ Ico cut (cut + 2 * Real.pi) :=
    fun _ ht => ⟨((hSourceIn i).1.trans ht.1).le, ht.2.trans (hSourceIn i).2⟩
  have hInjective : Function.Injective c := by
    intro i j he
    exact hSite ((hSigns i).center.symm.trans ((congrArg site he).trans (hSigns j).center))
  have hSourceDisj : Pairwise fun i j => Disjoint (Ioo (L i) (R i)) (Ioo (L j) (R j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro t hti htj
    obtain ht | ht := lt_or_gt_of_ne (fun he => hij (hInjective he))
    · exact (lt_irrefl t) (hti.2.trans ((hSourceSep i j ht).trans htj.1))
    · exact (lt_irrefl t) (htj.2.trans ((hSourceSep j i ht).trans hti.1))
  obtain ⟨hSupport,hIn,hDisj⟩ := transport_support hq p hp cut L R hSourceInside hSourceDisj hSourceSupport
  have hBounds (i : ι) : A cut < A (L i) ∧ A (R i) < A cut + T :=
    ⟨hA (hSourceIn i).1, (hA (hSourceIn i).2).trans_eq hTurn⟩
  have hOrder (i j : ι) (hij : c i < c j) : A (R i) < A (L j) := hA (hSourceSep i j hij)
  have hSep (i j : ι) (hij : i ≠ j) : A (R i) < A (L j) ∨ A (R j) < A (L i) :=
    (lt_or_gt_of_ne (fun he => hij (hInjective he))).imp (hOrder i j) (hOrder j i)
  have hZero (y : ℝ) (hy : y ∈ Ico (A cut) (A cut + T))
      (hOut : ∀ i, y ∉ Ioo (A (L i)) (A (R i))) : u y = 0 := by
    apply le_antisymm _ (logTrace_nonneg hq p hp (y/q))
    apply le_of_not_gt
    intro hpos
    have hm : y ∈ ⋃ i, Ioo (A (L i)) (A (R i)) := by
      rw [← hSupport]
      exact ⟨hy, hpos⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact hOut i hi
  have hWidth := ActualSourceCapChart.actual_cap_width_and_span_on_partition
    n hn p hMax hp hSite hSigns hBounds hSep hZero
  refine ⟨cut,L,R,c,hSigns,hBounds,hOrder,?_,?_⟩
  · intro y hy hOut
    refine ⟨hZero y hy hOut, ?_⟩
    by_cases hEnd : ∃ i, y ∈ Icc (A (L i)) (A (R i))
    · obtain ⟨i,hi⟩ := hEnd
      rcases hi.1.eq_or_lt with hh | hh
      · exact hh ▸ (hWidth i).2.1
      · have he : y = A (R i) := le_antisymm hi.2 (le_of_not_gt fun h => hOut i ⟨hh,h⟩)
        exact he.symm ▸ (hWidth i).2.2.1
    have hNoClosed : ∀ i, y ∉ Icc (A (L i)) (A (R i)) := fun i hi => hEnd ⟨i,hi⟩
    obtain ⟨θ,hθ,rfl⟩ : ∃ θ ∈ Ico cut (cut + 2 * Real.pi), A θ = y := by
      rcases hy.1.eq_or_lt with hh | hh
      · exact ⟨cut, ⟨le_rfl, lt_add_of_pos_right _ Real.two_pi_pos⟩, hh⟩
      · have hy' : y ∈ Ioo (q * boundaryAngle q p cut) (q * boundaryAngle q p (cut + 2 * Real.pi)) :=
          ⟨hh,hy.2.trans_eq hTurn.symm⟩
        rw [← BoundaryTrace.image_scaledBoundaryAngle_Ioo hq p hp cut (cut + 2 * Real.pi)] at hy'
        obtain ⟨t,ht,hty⟩ := hy'
        exact ⟨t,⟨ht.1.le,ht.2⟩,hty⟩
    have hSourceOut (i : ι) : θ ∉ Icc (L i) (R i) := fun h => hNoClosed i ⟨hA.monotone h.1,hA.monotone h.2⟩
    obtain ⟨hρ,hAway,hCrit⟩ := hRegular θ hθ hSourceOut
    have hRe : 0 ≤ (phaseDeriv n p (site θ)).re :=
      (scaledTrace_zero_iff_phaseDeriv_nonneg hn p hp θ (fun i => (hAway i).symm)).mp (hZero _ hy hOut)
    have hPhase : 0 < (phaseDeriv n p (site θ)).re := by
      by_contra! h
      apply hCrit
      apply Complex.ext
      · exact (le_antisymm h hRe).trans Complex.zero_re.symm
      · rw [phaseDeriv_site_eq_poisson,Complex.ofReal_im,Complex.zero_im]
    have hLocal := (zeroRadius_and_eventually_variationTrace_zero_of_positive_phase n hn p hp θ hAway hPhase).2
    have hVzero (x : ℝ) (hx : x ∈ Ico (A cut) (A cut + T))
        (hC : ∀ i, x ∉ Ioo (A (L i)) (A (R i))) : v x = 0 :=
      ActualSourceCapChart.variationTrace_eq_zero_of_scaledTrace_eq_zero n hn p hp (hZero x hx hC)
    apply BoundaryContactCosine.cos_pos_at_regular_contact_of_partition n hn p hMax hp hSite
      hSigns θ hρ hCrit hIn hDisj hVzero hLocal
    intro j hj
    have hIn' : A θ + j.2 * T ∈ Ico (A cut) (A cut + T) :=
      ⟨((hBounds j.1).1.trans_le hj.1).le,hj.2.trans_lt (hBounds j.1).2⟩
    have hk : j.2 = 0 := lifted_period_unique hT hIn' (show A θ + (0 : ℤ) * T ∈ _ by simpa using hy)
    exact hNoClosed j.1 (by simpa only [hk,Int.cast_zero,zero_mul,add_zero] using hj)
  · intro i
    obtain ⟨k,l,hk,hl,m,hm,hkl,hLeft,hRight⟩ := (hWidth i).2.2.2
    exact ⟨k,l,m,hk,hl,hm,hkl,hLeft,hRight⟩
end Krzyz.Proofs.ActualCapSupport
end Replay_ActualContactChart
noncomputable section Replay_NominalClosedContacts
namespace Krzyz.CosineContactLobes
open Set
theorem closed_contacts_and_spans {N n : ℕ} (hN : 0 < N)
    (cut : ℝ) (a b : Fin N → ℝ) (k l : Fin N → ℤ) (m : Fin N → ℕ)
    (hWidth : ∀ i, a i < b i) (hOrder : ∀ i j : Fin N, i < j → b i < a j)
    (hLeftNear : ∀ i, |a i - center (k i)| < Real.pi / 2)
    (hRightNear : ∀ i, |b i - center (l i)| < Real.pi / 2)
    (hLeft : ∀ i, a i - center (k i) < 881 / 1000)
    (hRight : ∀ i, center (l i) - b i < 881 / 1000)
    (hM : ∀ i, 0 < m i ∧ l i = k i + (m i : ℤ)) :
    let T := 2 * Real.pi * (n : ℝ)
    let first : Fin N := ⟨0, hN⟩
    let last : Fin N := ⟨N-1, Nat.sub_lt hN Nat.zero_lt_one⟩
    (∀ i, cut < a i ∧ b i < cut + T) →
    (∀ y ∈ Ico cut (cut+T), (∀ i, y ∉ Ioo (a i) (b i)) → 0 < Real.cos y) →
    (∀ (i : Fin N) (hi : i.val+1 < N), l i = k ⟨i.val+1,hi⟩ ∧
      ∀ y ∈ Icc (b i) (a ⟨i.val+1,hi⟩), |y - center (l i)| < 881 / 1000) ∧
    (l last = k first + (n : ℤ) ∧ ∀ y ∈ Icc (b last) (a first+T), |y - center (l last)| < 881 / 1000) ∧
    ((∑ i : Fin N, m i) = n) ∧ ((∃ i : Fin N, 1 < m i) ↔ N < n) ∧
    ∀ i, |a i - center (k i)| < 881 / 1000 ∧ |b i - center (l i)| < 881 / 1000 := by
  dsimp only
  intro hWindow hCos
  let T := 2 * Real.pi * (n : ℝ)
  let first : Fin N := ⟨0,hN⟩
  let last : Fin N := ⟨N-1,Nat.sub_lt hN Nat.zero_lt_one⟩
  have ha : Monotone a := (show StrictMono a from fun i j hij => (hWidth i).trans (hOrder i j hij)).monotone
  have hb : Monotone b := (show StrictMono b from fun i j hij => (hOrder i j hij).trans (hWidth j)).monotone
  have hFirst (i : Fin N) : first ≤ i := Nat.zero_le i.val
  have hLast (i : Fin N) : i ≤ last := by
    change i.val ≤ N-1
    have hi := i.isLt
    omega
  have hAdj (i : Fin N) (hi : i.val+1 < N) : l i = k ⟨i.val+1,hi⟩ ∧
      ∀ y ∈ Icc (b i) (a ⟨i.val+1,hi⟩), |y - center (l i)| < 881 / 1000 := by
    let j : Fin N := ⟨i.val+1,hi⟩
    have hij : i < j := Nat.lt_succ_self i.val
    have hBand (y : ℝ) (hy : y ∈ Icc (b i) (a j)) : 0 < Real.cos y := by
      apply hCos y
      · exact ⟨((hWindow i).1.trans (hWidth i)).le.trans hy.1,
          hy.2.trans_lt ((hWidth j).trans (hWindow j).2)⟩
      · intro p hp
        by_cases hpi : p ≤ i
        · exact (not_lt_of_ge ((hb hpi).trans hy.1)) hp.2
        · have hjp : j ≤ p := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp (lt_of_not_ge hpi)))
          exact (not_lt_of_ge (hy.2.trans (ha hjp))) hp.1
    have hj : a j ∈ Icc (b i) (a j) := ⟨(hOrder i j hij).le,le_rfl⟩
    have hNear := all_same_center_on_Icc (hRightNear i) hBand (a j) hj
    obtain ⟨_,_,hUnique⟩ := existsUnique_center_of_cos_pos (hBand _ hj)
    have hCenter : l i = k j := (hUnique _ hNear).trans (hUnique _ (hLeftNear j)).symm
    refine ⟨hCenter, contact_within_collar (hRight i) ?_⟩
    rw [hCenter]
    exact hLeft j
  have hPeriod : Function.Periodic Real.cos T := by
    simpa only [T,mul_comm (n : ℝ)] using Real.cos_periodic.nat_mul n
  have hWrapBand (y : ℝ) (hy : y ∈ Icc (b last) (a first+T)) : 0 < Real.cos y := by
    by_cases hyCut : y < cut+T
    · apply hCos y ⟨((hWindow last).1.trans (hWidth last)).le.trans hy.1,hyCut⟩
      intro j hj
      exact (not_lt_of_ge ((hb (hLast j)).trans hy.1)) hj.2
    · have hy₁ : cut ≤ y-T := by linarith only [le_of_not_gt hyCut]
      have hy₂ : y-T ≤ a first := by linarith only [hy.2]
      have hVal := hCos (y-T) ⟨hy₁,hy₂.trans_lt ((hWidth first).trans (hWindow first).2)⟩
        (fun j hj => (not_lt_of_ge (hy₂.trans (ha (hFirst j)))) hj.1)
      have he := hPeriod (y-T)
      rw [sub_add_cancel] at he
      rwa [he]
  have hWrapMem : a first+T ∈ Icc (b last) (a first+T) :=
    ⟨((hWindow last).2.trans (by linarith only [(hWindow first).1] : cut+T < a first+T)).le, le_rfl⟩
  have hCenterShift : center (k first+(n : ℤ)) = center (k first)+T := by
    dsimp only [center,T]
    push_cast
    ring
  have hShiftNear : |(a first+T)-center (k first+(n : ℤ))| < Real.pi / 2 := by
    rw [hCenterShift,add_sub_add_right_eq_sub]
    exact hLeftNear first
  obtain ⟨_,_,hUnique⟩ := existsUnique_center_of_cos_pos (hWrapBand _ hWrapMem)
  have hWrap : l last = k first+(n : ℤ) :=
    (hUnique _ (all_same_center_on_Icc (hRightNear last) hWrapBand _ hWrapMem)).trans (hUnique _ hShiftNear).symm
  have hWrapCollar : ∀ y ∈ Icc (b last) (a first+T), |y - center (l last)| < 881 / 1000 := by
    apply contact_within_collar (hRight last)
    rw [hWrap,hCenterShift,add_sub_add_right_eq_sub]
    exact hLeft first
  let index := fun i : ℕ => if hi : i < N then k ⟨i,hi⟩ else k first+(n : ℤ)
  let span := fun i : ℕ => if hi : i < N then m ⟨i,hi⟩ else 0
  have hStep (i : ℕ) (hi : i < N) : index (i+1) = index i+(span i : ℤ) := by
    by_cases hs : i+1 < N
    · simp only [index,span,dif_pos hi,dif_pos hs]
      exact ((hAdj ⟨i,hi⟩ hs).1).symm.trans (hM ⟨i,hi⟩).2
    · have hiLast : (⟨i,hi⟩ : Fin N) = last := by
        apply Fin.ext
        change i = N-1
        omega
      simp only [index,span,dif_pos hi,dif_neg hs,hiLast]
      exact hWrap.symm.trans (hM last).2
  have hIndexPeriod : index N = index 0 + (n : ℤ) := by simp [index,hN,first]
  obtain ⟨hSum,_,hLong⟩ := sum_spans_and_exists_long_of_cycle (N := N) (n := n)
    index span hStep hIndexPeriod
    (fun i hi => by simpa only [span,dif_pos hi] using (hM ⟨i,hi⟩).1)
  have hSumFin : (∑ i : Fin N, m i) = n := by
    have he : (fun i : Fin N => span i.val) = m := by funext i; simp only [span,dif_pos i.isLt]
    rw [← he,Fin.sum_univ_eq_sum_range]
    exact hSum
  have hLongFin : (∃ i : Fin N, 1 < m i) ↔ N < n := by
    rw [← hLong]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i.val,i.isLt,by simpa only [span,dif_pos i.isLt] using hi⟩
    · rintro ⟨i,hi,hs⟩
      exact ⟨⟨i,hi⟩,by simpa only [span,dif_pos hi] using hs⟩
  refine ⟨hAdj,⟨hWrap,hWrapCollar⟩,hSumFin,hLongFin,?_⟩
  intro i
  constructor
  · by_cases hi : i.val = 0
    · have he : i = first := Fin.ext hi
      rw [he]
      have h := hWrapCollar _ hWrapMem
      rw [hWrap,hCenterShift,add_sub_add_right_eq_sub] at h
      exact h
    · let j : Fin N := ⟨i.val-1, (Nat.sub_le ..).trans_lt i.isLt⟩
      have hj : j.val+1 = i.val := by dsimp only [j]; have ht := i.isLt; omega
      have hN' : j.val+1 < N := hj.trans_lt i.isLt
      have hei : (⟨j.val+1,hN'⟩ : Fin N) = i := Fin.ext hj
      have hji : j < i := by
        change i.val - 1 < i.val
        omega
      obtain ⟨hC,h⟩ := hAdj j hN'
      rw [hei] at hC h
      rw [hC] at h
      exact h _ ⟨(hOrder j i hji).le,le_rfl⟩
  · by_cases hi : i.val+1 < N
    · exact (hAdj i hi).2 _ ⟨le_rfl,(hOrder i ⟨i.val+1,hi⟩ (Nat.lt_succ_self _)).le⟩
    · have he : i = last := by
        apply Fin.ext
        change i.val = N-1
        have h := i.isLt
        omega
      rw [he]
      exact hWrapCollar _ ⟨le_rfl,hWrapMem.1⟩
end Krzyz.CosineContactLobes
end Replay_NominalClosedContacts
noncomputable section Replay_ActualOrderedContactCycle
namespace Krzyz.Proofs.ActualCapSupport
open Set AtomMotion BoundaryClosed BoundaryTrace CosineContactLobes
theorem exists_ordered_contact_cycle {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i)) :
    let N := Fintype.card ι
    let hN : 0 < N := Fintype.card_pos
    let q := (n : ℝ)
    let A := fun t => q * boundaryAngle q p t
    let T := 2 * Real.pi * q
    let u := scaledTrace (Nat.cast_pos.mpr hn) p hp
    let first : Fin N := ⟨0,hN⟩
    let last : Fin N := ⟨N-1,Nat.sub_lt hN Nat.zero_lt_one⟩
    ∃ (cut : ℝ) (L R c : Fin N → ℝ) (e : Fin N ≃ ι) (k l : Fin N → ℤ) (m : Fin N → ℕ),
      (∀ i, ActualSourceCapChart.Signs n p (e i) (L i) (R i) (c i)) ∧
      (∀ i, A cut < A (L i) ∧ A (R i) < A cut + T) ∧
      (∀ i j, i < j → A (R i) < A (L j)) ∧
      (∀ y ∈ Ico (A cut) (A cut+T), (∀ i, y ∉ Ioo (A (L i)) (A (R i))) → u y = 0 ∧ 0 < Real.cos y) ∧
      (∀ i, 0 < m i ∧ l i = k i + (m i : ℤ) ∧
        |A (L i) - center (k i)| < 881 / 1000 ∧ |A (R i) - center (l i)| < 881 / 1000) ∧
      (∀ (i : Fin N) (hi : i.val+1 < N), l i = k ⟨i.val+1,hi⟩) ∧
      l last = k first + (n : ℤ) ∧ (∑ i : Fin N, m i) = n ∧ ((∃ i : Fin N, 1 < m i) ↔ N < n) := by
  dsimp only
  let N := Fintype.card ι
  have hN : 0 < N := Fintype.card_pos
  let q := (n : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr hn
  let A := fun t => q * boundaryAngle q p t
  let T := 2 * Real.pi * q
  let u := scaledTrace hq p hp
  have hA : StrictMono A := fun _ _ ht => mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp ht) hq
  obtain ⟨cut,L,R,c,hSign,hInside,hOrder,hContact,hSpan⟩ :=
    exists_physical_partition_with_contact_cosine n hn p hMax hp hSite
  have hc : Function.Injective c := by
    intro i j he
    exact hSite ((hSign i).center.symm.trans ((congrArg site he).trans (hSign j).center))
  letI : LinearOrder ι := LinearOrder.lift' c hc
  let iso : Fin N ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  let e : Fin N ≃ ι := iso.toEquiv
  have hCMono (i j : Fin N) (hij : i < j) : c (e i) < c (e j) := iso.strictMono hij
  let a := fun i : Fin N => A (L (e i))
  let b := fun i : Fin N => A (R (e i))
  choose k l m hk hl hm hlk hLeft hRight using (fun i : Fin N => hSpan (e i))
  have hWidth (i : Fin N) : a i < b i := hA ((hSign (e i)).left_lt.trans (hSign (e i)).right_lt)
  have hOrd (i j : Fin N) (hin : i < j) : b i < a j := hOrder _ _ (hCMono i j hin)
  have hWin (i : Fin N) : A cut < a i ∧ b i < A cut+T := hInside (e i)
  have hOut (y : ℝ) (hy : y ∈ Ico (A cut) (A cut+T))
      (hOut : ∀ i, y ∉ Ioo (a i) (b i)) : u y = 0 ∧ 0 < Real.cos y := by
    apply hContact y hy
    intro j hj
    obtain ⟨i,rfl⟩ := e.surjective j
    exact hOut i hj
  obtain ⟨hAdjacent,hLast,hTotal,hLong,hBound⟩ := closed_contacts_and_spans (n := n) hN
    (A cut) a b k l m hWidth hOrd hk hl hLeft hRight (fun i => ⟨hm i,hlk i⟩) hWin
    (fun y hy hOut' => (hOut y hy hOut').2)
  exact ⟨cut,L∘e,R∘e,c∘e,e,k,l,m,fun i => hSign (e i),hWin,hOrd,hOut,
    fun i => ⟨hm i,hlk i,(hBound i).1,(hBound i).2⟩,
    fun i hi => (hAdjacent i hi).1,hLast.1,hTotal,hLong⟩
end Krzyz.Proofs.ActualCapSupport
end Replay_ActualOrderedContactCycle
noncomputable section Replay_AtomicPhaseClassification
namespace Krzyz
open AtomMotion ContourAtomMotion
theorem NormalizedGlobalMaximizer.exists_atom_shape_with_phase_zeros {n : ℕ} (hn : 0 < n)
    {f : ℂ → ℂ} (hf : NormalizedGlobalMaximizer n f) :
    ∃ (sites : Finset ℂ) (support : Finset sites) (p : Shape support) (Z : Finset ℂ),
      support.Nonempty ∧ support.card ≤ n ∧ (∀ i, 0 < p.2 i) ∧
      Function.Injective (fun i => site (p.1 i)) ∧
      (∀ i, FirstVariation.V n f (site (p.1 i)) = 0) ∧
      Set.EqOn f (diskFunction p) disk ∧ NormalizedGlobalMaximizer n (diskFunction p) ∧
      Z.card = 2 * support.card ∧
      (∀ z, z ∈ Z ↔ (∀ i, site (p.1 i) ≠ z) ∧ phaseDeriv n p z = 0) ∧
      ∀ z ∈ Z, ‖z‖ = 1 ∧ analyticOrderAt (phaseDeriv n p) z = 1 := by
  obtain ⟨sites, support, p, hne, hsize, hMass, hSite, hVariation, hRep⟩ := hf.exists_atom_shape hn
  letI : Nonempty support := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨⟨i, hi⟩⟩
  have hCoeff := coeff_eq_of_eqOn hRep n
  have hValue := hRep zero_mem_disk
  have hMax : NormalizedGlobalMaximizer n (diskFunction p) := by
    refine ⟨⟨admissible_diskFunction hMass, fun g hg => ?_⟩, ?_, ?_⟩
    · rw [← hCoeff]
      exact hf.1.2 g hg
    · rw [← hValue]
      exact hf.2.1
    · rw [← hCoeff]
      exact hf.2.2
  have hZero (z : ℂ) (ha : ∀ i, site (p.1 i) ≠ z) (hz : phaseDeriv n p z = 0) :
      ‖z‖ = 1 ∧ analyticOrderAt (phaseDeriv n p) z = 1 :=
    Proofs.ActualPhaseCrossings.unit_and_simple_of_actual_phase_zero n hn.ne' p hMax hMass hSite ha hz
  obtain ⟨Z, hCard, hSet⟩ := Proofs.RealPhaseZeroSet.phase_zero_card_of_simple hn.ne' p hMass hSite
    (fun z ha hz => (hZero z ha hz).2)
  have hSize : Z.card = 2 * support.card := by simpa only [Fintype.card_coe] using hCard
  refine ⟨sites, support, p, Z, hne, hsize, hMass, hSite, hVariation, hRep, hMax, hSize, hSet, ?_⟩
  intro z hz
  exact hZero z ((hSet z).mp hz).1 ((hSet z).mp hz).2
end Krzyz
end Replay_AtomicPhaseClassification
noncomputable section Replay_ReferenceMass
namespace Krzyz.ReferenceProfile
open Filter MeasureTheory Set ReferencePrimitives
open scoped Real Topology
theorem exterior_integrableOn_Ioi {d : ℝ} (hd : capRadius ≤ d) : IntegrableOn exterior (Ioi d) := by
  have hπd : π / 2 < d := by
    unfold capRadius at hd
    linarith only [hd]
  have hmodel : IntegrableOn (fun x : ℝ => (x + -(π / 2)) ^ (-(2 : ℝ))) (Ioi d) :=
    integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by simpa only [neg_neg] using hπd)
  apply (hmodel.const_mul (2 : ℝ)).mono' continuous_exterior.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change ‖exterior x‖ ≤ 2 * (x + -(π / 2)) ^ (-(2 : ℝ))
  have hNon : 0 ≤ x - π / 2 := sub_nonneg.mpr (hπd.trans hx).le
  have hpow : (x + -(π / 2)) ^ (-(2 : ℝ)) = ((x - π / 2) ^ (2 : ℕ))⁻¹ := by
    rw [← sub_eq_add_neg, Real.rpow_neg hNon, Real.rpow_two]
  rw [Real.norm_of_nonneg (exterior_nonneg _), hpow, ← div_eq_mul_inv]
  exact (exterior_rational_bounds (hd.trans hx.le)).2
theorem integral_exterior_Ioi {d : ℝ} (hd : capRadius ≤ d) :
    (∫ x in Ioi d, exterior x) = primitiveParameter (exteriorParameter d) := by
  let p := exteriorParameter d
  let q (k : ℕ) := ((k : ℝ) + 1)⁻¹
  let b (k : ℕ) := exteriorDistance (q k)
  have hp : p ∈ Ioc 0 1 := exteriorParameter_mem d
  have hdp : exteriorDistance p = d := exteriorParameter_eq_distance hd
  have hq₀ (k : ℕ) : 0 < q k := by unfold q; positivity
  have hNat : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R := ℝ))
  have hq : Tendsto q atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hNat
  have hb : Tendsto b atTop atTop := by
    apply tendsto_atTop_mono _ hNat
    intro k
    have hArc := Real.arctan_nonneg.mpr (hq₀ k).le
    unfold b exteriorDistance
    rw [show (q k)⁻¹ = (k : ℝ) + 1 by simp [q]]
    linarith only [hArc]
  have hI := intervalIntegral_tendsto_integral_Ioi d (exterior_integrableOn_Ioi hd) hb
  have hprim : Continuous primitiveParameter := by
    unfold primitiveParameter
    exact (continuous_id.const_mul _).div (continuous_const.add (continuous_id.pow 2)) (fun _ => by positivity)
  have hLim : Tendsto (fun k => primitiveParameter p - primitiveParameter (q k)) atTop
      (𝓝 (primitiveParameter p)) := by
    simpa [Function.comp_def, primitiveParameter] using
      (tendsto_const_nhds (x := primitiveParameter p)).sub ((hprim.tendsto 0).comp hq)
  have hEq : (fun k => primitiveParameter p - primitiveParameter (q k)) =ᶠ[atTop]
      fun k => ∫ x in d..b k, exterior x := by
    filter_upwards [hq.eventually (Iio_mem_nhds hp.1)] with k hk
    have hInt := integral_exterior (hq₀ k) (mem_Iio.mp hk).le hp.2
    rw [hdp] at hInt
    exact hInt.symm
  exact tendsto_nhds_unique hI (hLim.congr' hEq)
theorem exterior_eq_one_of_le_capRadius {d : ℝ} (hd : d ≤ capRadius) : exterior d = 1 := by
  have hjoin : exteriorParameter capRadius = 1 := by
    simpa only [exteriorDistance_one] using
      (exteriorParameter_leftInverse (p := 1) ⟨zero_lt_one, le_rfl⟩)
  have he : exterior capRadius = 1 := by norm_num [exterior, hjoin]
  exact le_antisymm (exterior_le_one d) (he ▸ exterior_antitone hd)
theorem exterior_integrableOn_Ioi_zero : IntegrableOn exterior (Ioi (0 : ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi capRadius_pos.le]
  exact (continuous_exterior.intervalIntegrable 0 capRadius).1.union (exterior_integrableOn_Ioi le_rfl)
theorem integral_exterior_Ioi_zero : (∫ x in Ioi (0 : ℝ), exterior x) = capRadius + 1 := by
  have hFinite : IntervalIntegrable exterior volume 0 capRadius := continuous_exterior.intervalIntegrable _ _
  have hSmall : (∫ x in 0..capRadius, exterior x) = capRadius := by
    have he : (∫ x in 0..capRadius, exterior x) = ∫ _ in 0..capRadius, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le capRadius_pos.le] at hx
      exact exterior_eq_one_of_le_capRadius hx.2
    rw [he]
    simp
  have hDisj : Disjoint (Ioc (0 : ℝ) capRadius) (Ioi capRadius) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  have hInt : (∫ x in Ioi capRadius, exterior x) = 1 := by
    have he := integral_exterior_Ioi (d := capRadius) le_rfl
    have hjoin : exteriorParameter capRadius = 1 := by
      simpa only [exteriorDistance_one] using
        (exteriorParameter_leftInverse (p := 1) ⟨zero_lt_one, le_rfl⟩)
    norm_num [hjoin, primitiveParameter] at he
    exact he
  rw [← Ioc_union_Ioi_eq_Ioi capRadius_pos.le,
    setIntegral_union hDisj measurableSet_Ioi hFinite.1 (exterior_integrableOn_Ioi le_rfl),
    ← intervalIntegral.integral_of_le capRadius_pos.le, hSmall, hInt]
theorem integral_contact_core : (∫ x in 0..contactRadius, contact x) = 1 := by
  have h := integral_contact (p := 0) (q := 1) le_rfl zero_le_one le_rfl
  norm_num [primitiveParameter] at h
  exact h
theorem contact_eq_one_of_contactRadius_le {d : ℝ} (hd : contactRadius ≤ d) : contact d = 1 := by
  have hp : contactParameter contactRadius = 1 := by
    simpa only [contactDistance_one] using (contactParameter_leftInverse (p := 1) ⟨zero_le_one, le_rfl⟩)
  have hj : contact contactRadius = 1 := by norm_num [contact, hp]
  exact le_antisymm (by simpa only [hj] using contact_antitone hd) (one_le_contact _)
end Krzyz.ReferenceProfile
namespace Krzyz.ReferenceResidual
open Filter MeasureTheory Set ReferenceProfile
open scoped Real Topology
theorem latticeDistance_eq_self_of_nonneg_of_le_pi {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ π) :
    latticeDistance x = x := by
  rw [latticeDistance_eq_infDist]
  let L := range fun j : ℤ => 2 * π * (j : ℝ)
  have hzero : (0 : ℝ) ∈ L := ⟨0, by simp⟩
  refine le_antisymm ?_ ((Metric.le_infDist ⟨0, hzero⟩).mpr ?_)
  · have h := Metric.infDist_le_dist_of_mem (x := x) hzero
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hx₀] using h
  · rintro _ ⟨j, rfl⟩
    rw [Real.dist_eq]
    rcases le_or_gt j 0 with hj | hj
    · have hj' : (j : ℝ) ≤ 0 := by exact_mod_cast hj
      have hc : 2 * π * (j : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le hj'
      rw [abs_of_nonneg (sub_nonneg.mpr (hc.trans hx₀))]
      linarith only [hc]
    · have hj₀ : (1 : ℤ) ≤ j := by omega
      have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj₀
      have hc : 2 * π ≤ 2 * π * (j : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hj' Real.two_pi_pos.le
      rw [abs_of_nonpos (sub_nonpos.mpr (hx₁.trans (by linarith only [hc, Real.pi_pos])))]
      linarith only [hc, hx₁]
theorem integral_periodic_contact :
    (∫ x in 0..2 * π, contact (latticeDistance x)) = π + 4 := by
  let F (x : ℝ) := contact (latticeDistance x)
  have hF : Continuous F := continuous_contact.comp continuous_latticeDistance
  have hCπ : contactRadius ≤ π := by unfold contactRadius; linarith only [Real.pi_pos]
  have hC : 0 ≤ contactRadius := contactRadius_pos.le
  have hFirst : (∫ x in 0..π, F x) = ∫ x in 0..π, contact x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le Real.pi_pos.le] at hx
    unfold F
    rw [latticeDistance_eq_self_of_nonneg_of_le_pi hx.1 hx.2]
  have hClip : (∫ x in contactRadius..π, contact x) = π - contactRadius := by
    have he : (∫ x in contactRadius..π, contact x) = ∫ _ in contactRadius..π, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hCπ] at hx
      exact contact_eq_one_of_contactRadius_le hx.1
    rw [he]
    simp
  have hHalf : (∫ x in 0..π, F x) = 1 + (π - contactRadius) := by
    have hSplit := intervalIntegral.integral_add_adjacent_intervals
      (continuous_contact.intervalIntegrable (μ := volume) 0 contactRadius)
      (continuous_contact.intervalIntegrable (μ := volume) contactRadius π)
    rw [integral_contact_core, hClip] at hSplit
    exact hFirst.trans hSplit.symm
  have hFlip (x : ℝ) : F (2 * π - x) = F x := by
    have he : 2 * π - x = -x + 2 * π := by ring
    unfold F
    rw [he, latticeDistance_periodic, latticeDistance_even]
  have hSecond : (∫ x in π..2 * π, F x) = ∫ x in 0..π, F x := calc
    _ = (∫ x in π..2 * π, F (2 * π - x)) :=
      intervalIntegral.integral_congr fun x _ => (hFlip x).symm
    _ = (∫ x in (2 * π - 2 * π)..(2 * π - π), F x) :=
      intervalIntegral.integral_comp_sub_left _ _
    _ = _ := by rw [sub_self, show 2 * π - π = π by ring]
  have hSplit := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) 0 π) (hF.intervalIntegrable (μ := volume) π (2 * π))
  rw [hSecond, hHalf] at hSplit
  unfold contactRadius at hSplit
  change (∫ x in 0..2 * π, F x) = π + 4
  linarith only [hSplit]
end Krzyz.ReferenceResidual
end Replay_ReferenceMass
noncomputable section Replay_CanonicalReferenceFlux
namespace Krzyz.Proofs.CanonicalReferenceFlux
open Complex AtomMotion BoundaryCoefficient BoundaryClosed BoundaryTrace BoundaryVariation
  BoundaryCapMap BoundaryCapSupportPeriodization ReferenceCapTraces NominalReferenceGrouping
  ActualSourceCapChart
open Set Filter MeasureTheory
open scoped Real Topology BigOperators
def a : ℝ := π/2-1
def b : ℝ := 3*π/2+1
def endpointLattice : Set ℝ :=
  range (fun j : ℤ => a + (j : ℝ)*(2*π)) ∪ range (fun j : ℤ => b + (j : ℝ)*(2*π))
theorem endpointLattice_countable : endpointLattice.Countable := by
  unfold endpointLattice
  exact (countable_range _).union (countable_range _)
theorem canonical_regular_seam {x : ℝ} (hx : x ∈ Ioo a b) :
    ContDiffAt ℝ 2 canonicalTrace x := by
  let hp : ∀ i : Fin 1, 0 < oneRootGrid.2 i := fun _ => zero_lt_one
  let hq : 0 < (1 : ℝ) := zero_lt_one
  obtain ⟨θ,hθ⟩ := surjective_boundaryAngle hq oneRootGrid hp x
  have hM := strictMono_boundaryAngle hq oneRootGrid hp
  have ⟨hA,hB⟩ := oneRootGrid_physical_endpoints
  have hθ' : θ ∈ Ioo (π/2) (3*π/2) :=
    ⟨hM.lt_iff_lt.mp (by rw [hA,hθ]; exact hx.1),
      hM.lt_iff_lt.mp (by rw [hB,hθ]; exact hx.2)⟩
  have hS : Function.Injective (fun i : Fin 1 => site (oneRootGrid.1 i)) :=
    fun _ _ _ => Subsingleton.elim _ _
  have hPos := (oneRootGrid_signs.radii (by decide : (1 : ℕ) ≠ 0) hp).1
  obtain ⟨hCrit,hReg⟩ := phase_nonzero_in_cap (by decide : (1 : ℕ) ≠ 0) oneRootGrid
    oneRootGrid_normalizedGlobalMaximizer hp hS hPos
  have hC := contDiffAt_variationTrace_open_seam 1 Nat.one_pos oneRootGrid hp
    oneRootGrid_signs.width hPos hθ' hCrit
    (oneRootGrid_signs.bijective Nat.one_pos oneRootGrid_normalizedGlobalMaximizer hp hS) (hReg θ hθ')
  simpa only [canonicalTrace,Nat.cast_one,one_mul,hθ] using hC
theorem canonical_zero_near_first_contact {x : ℝ} (hx : x ∈ Ioo (-a) a) :
    canonicalTrace =ᶠ[𝓝 x] (fun _ => 0) := by
  obtain ⟨_,hPer,hSupport⟩ := oneRootGrid_trace_support
  have ha : a < 2*π := by unfold a; linarith only [Real.pi_pos]
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  by_cases ht0 : 0 ≤ t
  · exact ((hSupport t ⟨ht0,ht.2.trans ha⟩).2
      (fun h => ht.2.not_ge h.1.le)).2
  · have ht' : t+2*π ∈ Ico 0 (2*π) :=
      ⟨by linarith only [ht.1,ha],by linarith only [lt_of_not_ge ht0]⟩
    change canonicalTrace t = 0
    rw [← show canonicalTrace (t+2*π) = canonicalTrace t from hPer t]
    exact ((hSupport _ ht').2 (fun h => by
      have hb := h.2
      have hL := ht.1
      dsimp [a] at hL
      linarith only [hb,hL])).2
theorem canonical_open_seam_or_locally_zero {y : ℝ} (hy : y ∉ endpointLattice) :
    (∃ j : ℤ, y+(j : ℝ)*(2*π) ∈ Ioo a b) ∨ canonicalTrace =ᶠ[𝓝 y] (fun _ => 0) := by
  let T := 2*π
  have hPer : Function.Periodic canonicalTrace T := oneRootGrid_trace_support.2.1
  obtain ⟨j,hj,_⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos y 0
  let x := y+(j : ℝ)*T
  have hx : x ∈ Ico 0 T := by simpa only [x,T,zsmul_eq_mul,zero_add] using hj
  have ha : x ≠ a := by
    intro he
    apply hy
    left
    refine ⟨-j,?_⟩
    push_cast
    dsimp [x,T] at he
    linarith only [he]
  have hb : x ≠ b := by
    intro he
    apply hy
    right
    refine ⟨-j,?_⟩
    push_cast
    dsimp [x,T] at he
    linarith only [he]
  by_cases hs : x ∈ Ioo a b
  · exact Or.inl ⟨j,hs⟩
  right
  have ha0 : 0 < a := by unfold a; linarith only [Real.pi_gt_d2]
  have hTranslate (k : ℤ)
      (h : canonicalTrace =ᶠ[𝓝 (y+(k : ℝ)*T)] (fun _ => 0)) :
      canonicalTrace =ᶠ[𝓝 y] (fun _ => 0) := by
    have hc : ContinuousAt (fun t : ℝ => t+(k : ℝ)*T) y :=
      continuousAt_id.add continuousAt_const
    filter_upwards [hc.tendsto.eventually h] with t ht
    exact (hPer.int_mul k t).symm.trans ht
  by_cases hl : x < a
  · exact hTranslate j (canonical_zero_near_first_contact ⟨by linarith only [ha0,hx.1],hl⟩)
  · have hr : b < x := by
      apply lt_of_le_of_ne _ (Ne.symm hb)
      exact le_of_not_gt fun h => hs ⟨lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm ha),h⟩
    apply hTranslate (j-1)
    apply canonical_zero_near_first_contact
    have hEq : y+((j-1 : ℤ) : ℝ)*T = x-T := by
      simp only [Int.cast_sub,Int.cast_one,x]
      ring
    rw [hEq]
    constructor
    · dsimp [a,b,T] at *
      linarith only [hr]
    · linarith only [hx.2,ha0]
theorem symDeficit_canonical_shift (y : ℝ) (j : ℤ) (s : ℝ) :
    symmetricDeficit canonicalTrace (y+(j : ℝ)*(2*π)) s =
      symmetricDeficit canonicalTrace y s := by
  have hp : Function.Periodic canonicalTrace (2*π) := oneRootGrid_trace_support.2.1
  unfold symmetricDeficit
  rw [show y+(j:ℝ)*(2*π)+s = y+s+(j:ℝ)*(2*π) by ring,
    show y+(j:ℝ)*(2*π)-s = y-s+(j:ℝ)*(2*π) by ring,
    hp.int_mul j y,hp.int_mul j (y+s),hp.int_mul j (y-s)]
theorem canonical_quadratic {y : ℝ} (hy : y ∉ endpointLattice) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧
      ∀ s, |s| ≤ ρ → |symmetricDeficit canonicalTrace y s| ≤ B*s^2 := by
  rcases canonical_open_seam_or_locally_zero hy with ⟨j,hj⟩ | hz
  · obtain ⟨ρ,B,hρ,hB,hQ⟩ :=
      exists_local_symmetric_quadratic_of_contDiffAt (canonical_regular_seam hj)
    refine ⟨ρ,B,hρ,hB,fun s hs => ?_⟩
    have hh : |symmetricDeficit canonicalTrace (y+(j : ℝ)*(2*π)) s| ≤ B*s^2 := hQ s hs
    rwa [symDeficit_canonical_shift] at hh
  · exact exists_local_symmetric_quadratic_of_contDiffAt
      (contDiffAt_const.congr_of_eventuallyEq hz)
def indexedCut (j : ℤ) (x : ℝ) : ℝ := canonicalCut (x-(j : ℝ)*(2*π))
theorem canonical_hasSum_lineTrace {y : ℝ} (hy : y ∉ endpointLattice) :
    HasSum (fun j : ℤ => lineTraceOperator (indexedCut j) y)
      (weldedTraceOperator 1 canonicalTrace (fun _ => 0) y) ∧
    Integrable (fun s : ℝ => symmetricDeficit canonicalTrace y s/s^2) := by
  classical
  let T := 2*π
  have hT : 0 < T := Real.two_pi_pos
  obtain ⟨_,hPer,hSupport⟩ := oneRootGrid_trace_support
  have hv : Continuous canonicalTrace :=
    continuous_variationTrace 1 Nat.one_pos oneRootGrid (fun _ => zero_lt_one)
  obtain ⟨M,hM⟩ := (hPer.isBounded_of_continuous hT.ne' hv).exists_norm_le
  have hV (t : ℝ) : ‖canonicalTrace t‖ ≤ M := hM _ (mem_range_self t)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hV y)
  obtain ⟨ρ,B,hρ,hB,hQ⟩ := canonical_quadratic hy
  have hClosed (t : ℝ) (ht : t ∈ Ioo a b) : t ∈ Ico 0 T := by
    have ha := ht.1
    have hb := ht.2
    dsimp [a,b,T] at ha hb ⊢
    exact ⟨by linarith only [ha,Real.pi_gt_d2],by linarith only [hb,Real.pi_gt_d2]⟩
  let L : Unit → ℝ := fun _ => a
  let R : Unit → ℝ := fun _ => b
  have hInside (i : Unit) : Ioo (L i) (R i) ⊆ Ico 0 (0+2*π*(1:ℝ)) := by
    intro t ht
    simpa only [zero_add,mul_one] using hClosed t ht
  have hZero (t : ℝ) (ht : t ∈ Ico 0 (0+2*π*(1:ℝ)))
      (hout : ∀ i : Unit, t ∉ Ioo (L i) (R i)) : canonicalTrace t = 0 :=
    ((hSupport t (by simpa only [zero_add,mul_one] using ht)).2 (hout ())).2
  have hY : (∃ j : Unit × ℤ, y+(j.2 : ℝ)*(2*π*(1:ℝ)) ∈ Ioo (L j.1) (R j.1)) ∨
      canonicalTrace =ᶠ[𝓝 y] (fun _ => 0) := by
    rcases canonical_open_seam_or_locally_zero hy with ⟨j,hj⟩ | hz
    · exact Or.inl ⟨((),j),by simpa only [mul_one] using hj⟩
    · exact Or.inr hz
  have hPer' : Function.Periodic canonicalTrace (2*π*(1:ℝ)) :=
    by simpa only [mul_one] using hPer
  have hSeries := (hasSum_periodized_cuts (q := 1) (cut := 0) zero_lt_one hB hM0
    hv.measurable hPer' hV hInside
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) hZero hY hρ hQ).1
  let e : ℤ ≃ Unit × ℤ :=
    { toFun := fun j => ((),-j)
      invFun := fun p => -p.2
      left_inv := fun j => neg_neg j
      right_inv := fun p => Prod.ext (Subsingleton.elim _ _) (neg_neg p.2) }
  have hCut (j : ℤ) : shiftedCut (2*π*(1:ℝ)) canonicalTrace L R (e j) = indexedCut j := by
    funext t
    let x := t-(j : ℝ)*T
    have hh : t+((e j).2 : ℝ)*(2*π*(1:ℝ)) = x := by
      change t+(((-j : ℤ) : ℝ))*(2*π*(1:ℝ)) = _
      simp only [mul_one,Int.cast_neg,x,T]
      ring
    unfold shiftedCut
    rw [hh]
    change (if x ∈ Ioo a b then canonicalTrace x else 0) =
      (Ico 0 (2*π)).indicator canonicalTrace x
    by_cases hx : x ∈ Ioo a b
    · rw [if_pos hx,indicator_of_mem (hClosed x hx)]
    · rw [if_neg hx]
      by_cases hPeriod : x ∈ Ico 0 (2*π)
      · rw [indicator_of_mem hPeriod]
        exact (show canonicalTrace x = 0 from ((hSupport x hPeriod).2 hx).2).symm
      · rw [indicator_of_notMem hPeriod]
  have hReindex : HasSum (fun j : ℤ =>
      lineTraceOperator (shiftedCut (2*π*(1:ℝ)) canonicalTrace L R (e j)) y)
      ((2*π*(1:ℝ)^2)⁻¹ * (∫ s in Ioc (-(π*(1:ℝ))) (π*(1:ℝ)),
        symmetricDeficit canonicalTrace y s / normSq (site (s/(1:ℝ))-1))) :=
    e.hasSum_iff.mpr hSeries
  simp_rw [hCut] at hReindex
  have hn : HasSum (fun j : ℤ => lineTraceOperator (indexedCut j) y)
      (weldedTraceOperator 1 canonicalTrace (fun _ => 0) y) := by
    simpa only [weldedTraceOperator,symmetricDeficit,mul_zero,sub_zero,zero_div,integral_zero,add_zero]
      using hReindex
  exact ⟨hn,integrable_line_dividedDifference (measurable_symmetricDeficit hv.measurable y)
    hρ hB (by positivity : 0 ≤ 4*M) hQ (abs_symmetricDeficit_le hV y)⟩
theorem canonical_hasSum_lineTrace_degree (n : ℕ) (hn : 0 < n)
    {y : ℝ} (hy : y ∉ endpointLattice) :
    HasSum (fun j : ℤ => lineTraceOperator (indexedCut j) y)
      (weldedTraceOperator (n : ℝ) canonicalTrace (fun _ => 0) y) := by
  obtain ⟨hSum,hInt⟩ := canonical_hasSum_lineTrace hy
  rw [weldedTraceOperator_period_multiple oneRootGrid_trace_support.2.1 n hn y hInt]
  exact hSum
theorem indexedCut_line_eq_exterior (j : ℤ) {y : ℝ}
    (hy : y-(j : ℝ)*(2*π) ∉ Icc a b) :
    lineTraceOperator (indexedCut j) y = bound * ReferenceProfile.exterior (ReferenceResidual.rayDistance y j) := by
  apply translated_reference_exterior_line_eq_profile canonicalCut _ y j hy
  intro x hx
  rw [canonicalCut_eq_seam]
  exact oneRootGrid_exterior_line_eq_profile hx
theorem left_overlap_index_geometry {z : ℝ}
    (hlo : -(881/1000 : ℝ) ≤ z) (hhi : z < -a) :
    z+2*π ∈ Ioo a b ∧
    ∀ j : ℤ, j ≠ -1 → z-(j : ℝ)*(2*π) ∉ Icc a b := by
  have hπ := Real.pi_gt_d2
  have ha : 0 < a := by unfold a; linarith only [hπ]
  refine ⟨⟨?_,?_⟩,?_⟩
  · dsimp [a]
    linarith only [hlo,hπ]
  · dsimp [a] at hhi
    dsimp [b]
    linarith only [hhi]
  intro j hj hz
  by_cases h₀ : 0 ≤ j
  · have hj' : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast h₀
    have hMul : 0 ≤ (j : ℝ)*(2*π) := mul_nonneg hj' Real.two_pi_pos.le
    linarith only [hhi,ha,hMul,hz.1]
  · have hj' : (j : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast (show j ≤ -2 by omega)
    have hMul := mul_le_mul_of_nonneg_right hj' Real.two_pi_pos.le
    have hb := hz.2
    dsimp [b] at hb
    linarith only [hlo,hπ,hMul,hb]
theorem left_overlap_grouped_residual_neg (n : ℕ) (hn : 0 < n) (m : ℕ) {z : ℝ}
    (hlo : -(881/1000 : ℝ) ≤ z) (hhi : z < -a) (hz : z ∉ endpointLattice)
    (hWeld : weldedTraceOperator (n : ℝ) canonicalTrace (indexedCut (-1)) z =
      2*Real.cos z) :
    weldedTraceOperator (n : ℝ) canonicalTrace (fun _ => 0) z +
      (∑ j ∈ Finset.range m, lineTraceOperator (indexedCut (j : ℤ)) z) - 2*Real.cos z < 0 := by
  apply grouped_residual_neg_of_integer_flux
    (fun j => lineTraceOperator (indexedCut j) z) hlo hhi.le
    (canonical_hasSum_lineTrace_degree n hn hz)
    (fun j hj => indexedCut_line_eq_exterior j ((left_overlap_index_geometry hlo hhi).2 j hj))
  simpa only [weldedTraceOperator,lineTraceOperator,symmetricDeficit,mul_zero,sub_zero,
    zero_div,integral_zero,add_zero] using hWeld
theorem canonical_welded_variation_on_base {x : ℝ} (hx : x ∈ Ioo a b) :
    weldedTraceOperator 1 canonicalTrace canonicalCut x = 2*Real.cos x := by
  let hp : ∀ i : Fin 1, 0 < oneRootGrid.2 i := fun _ => zero_lt_one
  have hS : Function.Injective (fun i : Fin 1 => site (oneRootGrid.1 i)) :=
    fun _ _ _ => Subsingleton.elim _ _
  have hV := oneRootGrid_signs.welded_variationTrace_eq_cos Nat.one_pos
    oneRootGrid_normalizedGlobalMaximizer hp hS (y := x)
  have ⟨hA,hB⟩ := oneRootGrid_physical_endpoints
  dsimp only at hV
  norm_num only [Nat.cast_one,one_mul,hA,hB] at hV
  rw [canonicalCut_eq_seam]
  exact hV hx
theorem left_overlap_canonical_residual_neg (n : ℕ) (hn : 0 < n) (m : ℕ) {z : ℝ}
    (hlo : -(881/1000 : ℝ) ≤ z) (hhi : z < -a) (hz : z ∉ endpointLattice) :
    weldedTraceOperator (n : ℝ) canonicalTrace (fun _ => 0) z +
      (∑ j ∈ Finset.range m, lineTraceOperator (indexedCut (j : ℤ)) z) - 2*Real.cos z < 0 := by
  apply left_overlap_grouped_residual_neg n hn m hlo hhi hz
  have hPer : Function.Periodic canonicalTrace (2*π) := oneRootGrid_trace_support.2.1
  rw [weldedTraceOperator_period_multiple hPer n hn z (canonical_hasSum_lineTrace hz).2]
  have hP (s : ℝ) : symmetricDeficit canonicalTrace (z+2*π) s =
      symmetricDeficit canonicalTrace z s := by
    simpa only [Int.cast_one,one_mul] using symDeficit_canonical_shift z 1 s
  have hL (s : ℝ) : symmetricDeficit (indexedCut (-1)) z s =
      symmetricDeficit canonicalCut (z+2*π) s := by
    unfold symmetricDeficit
    have h (t : ℝ) : indexedCut (-1) t = canonicalCut (t+2*π) := by
      unfold indexedCut
      simp only [Int.cast_neg, Int.cast_one,neg_one_mul,sub_neg_eq_add]
    simp only [h,show z+s+2*π = z+2*π+s by ring,show z-s+2*π = z+2*π-s by ring]
  have hE : weldedTraceOperator 1 canonicalTrace (indexedCut (-1)) z =
      weldedTraceOperator 1 canonicalTrace canonicalCut (z+2*π) := by
    unfold weldedTraceOperator
    simp_rw [hP,hL]
  rw [hE,canonical_welded_variation_on_base (left_overlap_index_geometry hlo hhi).1,
    Real.cos_add_two_pi]
theorem indexed_welded_variation (n : ℕ) (hn : 0 < n) (j : ℤ) {y : ℝ}
    (hy : y ∉ endpointLattice) (hSeam : y-(j : ℝ)*(2*π) ∈ Ioo a b) :
    weldedTraceOperator (n : ℝ) canonicalTrace (indexedCut j) y = 2*Real.cos y := by
  let T : ℝ := 2*π
  let x := y-(j : ℝ)*T
  have hPer : Function.Periodic canonicalTrace T := oneRootGrid_trace_support.2.1
  rw [weldedTraceOperator_period_multiple hPer n hn y (canonical_hasSum_lineTrace hy).2]
  have hP (s : ℝ) : symmetricDeficit canonicalTrace x s = symmetricDeficit canonicalTrace y s := by
    simpa only [x,T,Int.cast_neg,neg_mul,sub_eq_add_neg] using symDeficit_canonical_shift y (-j) s
  have hL (s : ℝ) : symmetricDeficit (indexedCut j) y s = symmetricDeficit canonicalCut x s := by
    unfold symmetricDeficit indexedCut
    rw [show y+s-(j : ℝ)*(2*π) = x+s by unfold x T; ring,
      show y-s-(j : ℝ)*(2*π) = x-s by unfold x T; ring]
  have hE : weldedTraceOperator 1 canonicalTrace (indexedCut j) y =
      weldedTraceOperator 1 canonicalTrace canonicalCut x := by
    unfold weldedTraceOperator
    simp_rw [hP,hL]
  rw [hE,canonical_welded_variation_on_base hSeam]
  congr 1
  simpa only [x,T,Int.cast_neg,neg_mul,sub_eq_add_neg] using Real.cos_add_int_mul_two_pi y (-j)
theorem reflected_rayDistance (m : ℕ) (z : ℝ) (j : ℤ) :
    ReferenceResidual.rayDistance z ((m : ℤ)-1-j) =
      ReferenceResidual.rayDistance (2*(m : ℝ)*π-z) j := by
  unfold ReferenceResidual.rayDistance
  rw [← abs_neg (2*(m : ℝ)*π-z-(2*(j : ℝ)+1)*π)]
  congr 1
  push_cast
  ring
theorem right_overlap_canonical_residual_neg (n : ℕ) (hn : 0 < n) (m : ℕ) {z : ℝ}
    (hlo : -(881/1000 : ℝ) ≤ 2*(m : ℝ)*π-z)
    (hhi : 2*(m : ℝ)*π-z < -a) (hz : z ∉ endpointLattice) :
    weldedTraceOperator (n : ℝ) canonicalTrace (fun _ => 0) z +
      (∑ j ∈ Finset.range m, lineTraceOperator (indexedCut (j : ℤ)) z) - 2*Real.cos z < 0 := by
  let w := 2*(m : ℝ)*π-z
  let P := weldedTraceOperator (n : ℝ) canonicalTrace (fun _ => 0) z
  let L (j : ℤ) := lineTraceOperator (indexedCut j) z
  let e : ℤ ≃ ℤ :=
    { toFun := fun j => (m : ℤ)-1-j
      invFun := fun j => (m : ℤ)-1-j
      left_inv := fun j => by change (m : ℤ)-1-((m : ℤ)-1-j) = j; omega
      right_inv := fun j => by change (m : ℤ)-1-((m : ℤ)-1-j) = j; omega }
  have hGeo := left_overlap_index_geometry hlo hhi
  have haB : 2*π-b = a := by unfold a b; ring
  have hbA : 2*π-a = b := by unfold a b; ring
  have hDist (j : ℤ) : z-((e j : ℤ) : ℝ)*(2*π) = 2*π-(w-(j : ℝ)*(2*π)) := by
    change z-(( (m : ℤ)-1-j : ℤ) : ℝ)*(2*π) = _
    unfold w
    push_cast
    ring
  have hLeft : e (-1) = (m : ℤ) := by change (m:ℤ)-1-(-1) = _; omega
  have hSeam : z-(m : ℝ)*(2*π) ∈ Ioo a b := by
    have hD := hDist (-1)
    rw [hLeft,Int.cast_natCast,Int.cast_neg,Int.cast_one,neg_one_mul,sub_neg_eq_add] at hD
    rw [hD]
    exact ⟨by linarith only [hGeo.1.2,haB],by linarith only [hGeo.1.1,hbA]⟩
  have hProfile (j : ℤ) (hj : j ≠ -1) :
      L (e j) = bound * ReferenceProfile.exterior (ReferenceResidual.rayDistance w j) := by
    have ho : z-((e j : ℤ) : ℝ)*(2*π) ∉ Icc a b := by
      rw [hDist]
      intro h
      exact hGeo.2 j hj ⟨by linarith only [h.2,haB],by linarith only [h.1,hbA]⟩
    have h := indexedCut_line_eq_exterior (e j) ho
    change L (e j) = _ at h
    rw [show ReferenceResidual.rayDistance z (e j) = ReferenceResidual.rayDistance w j from
      reflected_rayDistance m z j] at h
    exact h
  have hCos : Real.cos w = Real.cos z := by
    have h : w = -z+(m : ℝ)*(2*π) := by unfold w; ring
    rw [h, ← Int.cast_natCast m, Real.cos_add_int_mul_two_pi,Real.cos_neg]
  have hW := indexed_welded_variation n hn (m : ℤ) hz (by simpa only [Int.cast_natCast] using hSeam)
  have hW' : P+L (e (-1)) = 2*Real.cos w := by
    rw [hLeft,hCos]
    simpa only [P,L,weldedTraceOperator,lineTraceOperator,symmetricDeficit,mul_zero,
      sub_zero,zero_div,integral_zero,add_zero] using hW
  have hSum : HasSum (fun j => L (e j)) P :=
    e.hasSum_iff.mpr (canonical_hasSum_lineTrace_degree n hn hz)
  have hNeg := grouped_residual_neg_of_integer_flux (m := m)
    (fun j => L (e j)) hlo hhi.le hSum hProfile hW'
  have hReindex : (∑ j ∈ Finset.range m, L (e (j : ℤ))) = ∑ j ∈ Finset.range m, L (j : ℤ) := by
    calc
      _ = ∑ j ∈ Finset.range m, L ((m-1-j : ℕ) : ℤ) := by
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        change (m : ℤ)-1-(j : ℤ) = ((m-1-j : ℕ) : ℤ)
        have hj' := Finset.mem_range.mp hj
        omega
      _ = _ := Finset.sum_range_reflect (fun j : ℕ => L (j : ℤ)) m
  rw [hReindex,hCos] at hNeg
  exact hNeg
theorem grouped_welded_residual_eq_centered
    (q : ℝ) (k : ℤ) (m : ℕ) (g : ℝ → ℝ) (y : ℝ)
    (hG : ∀ t, g t = ∑ j ∈ Finset.range m, indexedCut (j : ℤ) (t-(k : ℝ)*(2*π)))
    (hInt : ∀ j ∈ Finset.range m,
      Integrable (fun s : ℝ => symmetricDeficit (indexedCut (j : ℤ))
        (y-(k : ℝ)*(2*π)) s/s^2)) :
    let z := y-(k : ℝ)*(2*π)
    weldedTraceOperator q canonicalTrace g y - 2*Real.cos y =
      weldedTraceOperator q canonicalTrace (fun _ => 0) z +
        (∑ j ∈ Finset.range m, lineTraceOperator (indexedCut (j : ℤ)) z) - 2*Real.cos z := by
  dsimp only
  let d := (k : ℝ)*(2*π)
  let z := y-d
  let F (x : ℝ) := ∑ j ∈ Finset.range m, indexedCut (j : ℤ) x
  have hP (s : ℝ) : symmetricDeficit canonicalTrace z s =
      symmetricDeficit canonicalTrace y s := by
    simpa only [z,d,Int.cast_neg,neg_mul,sub_eq_add_neg] using
      symDeficit_canonical_shift y (-k) s
  have hL (s : ℝ) : symmetricDeficit g y s = symmetricDeficit F z s := by
    unfold symmetricDeficit
    rw [hG y,hG (y+s),hG (y-s)]
    dsimp [F,z,d]
    rw [show y+s-(k : ℝ)*(2*π) = y-(k : ℝ)*(2*π)+s by ring,
      show y-s-(k : ℝ)*(2*π) = y-(k : ℝ)*(2*π)-s by ring]
  have hLine : lineTraceOperator g y = lineTraceOperator F z := by
    unfold lineTraceOperator
    simp_rw [hL]
  have hCos : Real.cos z = Real.cos y := by
    simpa only [z,d,Int.cast_neg,neg_mul,sub_eq_add_neg] using
      Real.cos_add_int_mul_two_pi y (-k)
  have hSplit (v : ℝ → ℝ) (x : ℝ) :
      weldedTraceOperator q canonicalTrace v x =
        weldedTraceOperator q canonicalTrace (fun _ => 0) x + lineTraceOperator v x := by
    simp only [weldedTraceOperator,lineTraceOperator,symmetricDeficit,mul_zero,sub_zero,
      zero_div,integral_zero,add_zero]
  have hPeriod : weldedTraceOperator q canonicalTrace (fun _ => 0) z =
      weldedTraceOperator q canonicalTrace (fun _ => 0) y := by
    unfold weldedTraceOperator
    simp_rw [hP]
    simp only [symmetricDeficit,mul_zero,sub_zero,zero_div,integral_zero,add_zero]
  change weldedTraceOperator q canonicalTrace g y - 2*Real.cos y =
    weldedTraceOperator q canonicalTrace (fun _ => 0) z + _ - 2*Real.cos z
  rw [hSplit,hLine,lineTraceOperator_finsetSum _ _ _ hInt,hPeriod,hCos]
theorem canonical_shift_contact_or_open_cap {z : ℝ} (hz : z ∉ endpointLattice) :
    ∃ k : ℤ, z-(k : ℝ)*(2*π) ∈ Ioo (-a) a ∨ z-(k : ℝ)*(2*π) ∈ Ioo a b := by
  obtain ⟨j,hj,_⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos z (-a)
  let x := z+(j : ℝ)*(2*π)
  have he : -a+2*π = b := by unfold a b; ring
  have hx : x ∈ Ico (-a) b := by simpa only [x,zsmul_eq_mul,he] using hj
  have hEndL : x ≠ -a := by
    intro h
    apply hz
    right
    refine ⟨-j-1,?_⟩
    push_cast
    dsimp [x] at h
    linarith only [h,he]
  have hEndR : x ≠ a := by
    intro h
    apply hz
    left
    refine ⟨-j,?_⟩
    push_cast
    dsimp [x] at h
    linarith only [h]
  refine ⟨-j,?_⟩
  have hX : z-((-j : ℤ) : ℝ)*(2*π) = x := by simp [x,sub_eq_add_neg]
  rw [hX]
  rcases lt_or_gt_of_ne hEndR with h | h
  · exact Or.inl ⟨lt_of_le_of_ne hx.1 hEndL.symm,h⟩
  · exact Or.inr ⟨h,hx.2⟩
theorem canonical_contact_distance {z : ℝ} (k : ℤ)
    (hx : z-(k : ℝ)*(2*π) ∈ Ioo (-a) a) :
    ReferenceResidual.latticeDistance z = |z-(k : ℝ)*(2*π)| := by
  let x := z-(k : ℝ)*(2*π)
  have hperiod := ReferenceResidual.latticeDistance_periodic.int_mul (-k) z
  have hP : ReferenceResidual.latticeDistance x = ReferenceResidual.latticeDistance z := by
    simpa only [x,Int.cast_neg,neg_mul,sub_eq_add_neg] using hperiod
  have hxB : |x| ≤ π := (abs_lt.mpr hx).le.trans (by unfold a; linarith only [Real.pi_pos])
  rw [← hP]
  calc
    _ = ReferenceResidual.latticeDistance |x| := by
      rcases le_or_gt 0 x with hh | hh
      · rw [abs_of_nonneg hh]
      · rw [abs_of_neg hh,ReferenceResidual.latticeDistance_even x]
    _ = _ := ReferenceResidual.latticeDistance_eq_self_of_nonneg_of_le_pi (abs_nonneg _) hxB
theorem strict_contact_other_exterior {z : ℝ} (k : ℤ)
    (hx : z-(k : ℝ)*(2*π) ∈ Ioo (-a) a) (j : ℤ) :
    z-(j : ℝ)*(2*π) ∉ Icc a b := by
  intro hz
  let d : ℝ := ((k-j : ℤ) : ℝ)*(2*π)
  have h : z-(j : ℝ)*(2*π) = z-(k : ℝ)*(2*π)+d := by unfold d; push_cast; ring
  rcases le_or_gt k j with hkj | hjk
  · have hd : d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (show k-j ≤ 0 by omega)) Real.two_pi_pos.le
    linarith only [h,hd,hx.2,hz.1]
  · have hd : 2*π ≤ d := by
      have hd' : (1 : ℝ) ≤ ((k-j : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ k-j by omega)
      simpa only [d,one_mul] using mul_le_mul_of_nonneg_right hd' Real.two_pi_pos.le
    have hb : 2*π-a = b := by unfold a b; ring
    linarith only [h,hd,hx.1,hz.2,hb]
theorem strict_cap_other_exterior {z : ℝ} {k : ℤ}
    (hx : z-(k : ℝ)*(2*π) ∈ Ioo a b) {j : ℤ} (hj : j ≠ k) :
    z-(j : ℝ)*(2*π) ∉ Icc a b := by
  intro hz
  have he : b - 2*π < a := by unfold a b; linarith only [Real.pi_gt_d2]
  let d : ℝ := ((k-j : ℤ) : ℝ)*(2*π)
  have h : z-(j : ℝ)*(2*π) = z-(k : ℝ)*(2*π)+d := by unfold d; push_cast; ring
  rcases lt_or_gt_of_ne hj with hjk | hkj
  · have hd : 2*π ≤ d := by
      have hd' : (1 : ℝ) ≤ ((k-j : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ k-j by omega)
      simpa only [d,one_mul] using mul_le_mul_of_nonneg_right hd' Real.two_pi_pos.le
    linarith only [h,hd,hx.1,hz.2,he]
  · have hd : d ≤ -(2*π) := by
      have hd' : ((k-j : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show k-j ≤ -1 by omega)
      simpa only [d,neg_one_mul] using mul_le_mul_of_nonneg_right hd' Real.two_pi_pos.le
    linarith only [h,hd,hx.2,hz.1,he]
theorem strict_contact_periodic_residual (n : ℕ) (hn : 0 < n) {z : ℝ}
    (hz : z ∉ endpointLattice) (k : ℤ) (hx : z-(k : ℝ)*(2*π) ∈ Ioo (-a) a) :
    2*Real.cos z - weldedTraceOperator (n : ℝ) canonicalTrace (fun _ => 0) z =
      bound*ReferenceProfile.contact (ReferenceResidual.latticeDistance z) := by
  let x := z-(k : ℝ)*(2*π)
  rw [ReferenceCapTraces.weldedTraceOperator_period_multiple oneRootGrid_trace_support.2.1
    n hn z (canonical_hasSum_lineTrace hz).2,canonical_contact_distance k hx]
  have hP (s : ℝ) : symmetricDeficit canonicalTrace x s = symmetricDeficit canonicalTrace z s := by
    simpa only [x,Int.cast_neg,neg_mul,sub_eq_add_neg] using symDeficit_canonical_shift z (-k) s
  have hW : weldedTraceOperator 1 canonicalTrace (fun _ => 0) x =
      weldedTraceOperator 1 canonicalTrace (fun _ => 0) z := by
    unfold weldedTraceOperator
    simp_rw [hP]
    simp only [symmetricDeficit,mul_zero,sub_zero,zero_div,integral_zero,add_zero]
  have hCos : Real.cos x = Real.cos z := by
    simpa only [x,Int.cast_neg,neg_mul,sub_eq_add_neg] using Real.cos_add_int_mul_two_pi z (-k)
  have h := oneRootGrid_contact_operator_eq_profile (y := x) hx
  change 2*Real.cos x - weldedTraceOperator 1 canonicalTrace (fun _ => 0) x =
    bound*ReferenceProfile.contact |x| at h
  simpa only [hW,hCos] using h
theorem open_cap_distance_ge_contactRadius {z : ℝ} (k : ℤ)
    (hx : z-(k : ℝ)*(2*π) ∈ Ioo a b) :
    a ≤ ReferenceResidual.latticeDistance z := by
  let x := z-(k : ℝ)*(2*π)
  have ha : 0 < a := by unfold a; linarith only [Real.pi_gt_d2]
  have he : 2*π-b = a := by unfold a b; ring
  have hShift : ReferenceResidual.latticeDistance x = ReferenceResidual.latticeDistance z := by
    simpa only [x,Int.cast_neg,neg_mul,sub_eq_add_neg] using
      ReferenceResidual.latticeDistance_periodic.int_mul (-k) z
  rw [← hShift]
  by_cases hp : x ≤ π
  · rw [ReferenceResidual.latticeDistance_eq_self_of_nonneg_of_le_pi (ha.le.trans hx.1.le) hp]
    exact hx.1.le
  · have hReflect : ReferenceResidual.latticeDistance (2*π-x) = ReferenceResidual.latticeDistance x := by
      rw [show 2*π-x = -x+2*π by ring,ReferenceResidual.latticeDistance_periodic,
        ReferenceResidual.latticeDistance_even]
    rw [← hReflect,ReferenceResidual.latticeDistance_eq_self_of_nonneg_of_le_pi
      (by linarith only [hx.2,ha,he]) (by linarith only [lt_of_not_ge hp])]
    linarith only [hx.2,he]
theorem open_cap_index_assigned {m : ℕ} {z : ℝ} (k : ℤ)
    (hWindow : -a ≤ z ∧ -a ≤ ReferenceResidual.opposite m z)
    (hx : z-(k : ℝ)*(2*π) ∈ Ioo a b) :
    ∃ j ∈ Finset.range m, k = (j : ℤ) := by
  have h₀ : 0 ≤ k := by
    by_contra! hk
    have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hc := mul_le_mul_of_nonneg_right hk' Real.two_pi_pos.le
    have he : b-2*π = -a := by unfold a b; ring
    linarith only [hx.2,hWindow.1,hc,he]
  have hk : k < (m : ℤ) := by
    by_contra! h
    have h' : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    have hc := mul_le_mul_of_nonneg_right h' Real.two_pi_pos.le
    have hW := hWindow.2
    unfold ReferenceResidual.opposite at hW
    linarith only [hx.1,hc,hW]
  have hCast := Int.toNat_of_nonneg h₀
  exact ⟨k.toNat,Finset.mem_range.mpr (by omega),hCast.symm⟩
theorem active_canonical_residual (n : ℕ) (hn : 0 < n) {m : ℕ} {z : ℝ}
    (hz : z ∉ endpointLattice) (hWindow : -a ≤ z ∧ -a ≤ ReferenceResidual.opposite m z) :
    let P := weldedTraceOperator (n : ℝ) canonicalTrace (fun _ => 0) z
    let B := fun j : ℕ => lineTraceOperator (indexedCut (j : ℤ)) z
    let R := P+(∑ j ∈ Finset.range m, B j)-2*Real.cos z
    R = bound*ReferenceResidual.spanLoad m z ∧
      (m = 1 → z ∉ Icc a b → R < 0) := by
  dsimp only
  let P := weldedTraceOperator (n : ℝ) canonicalTrace (fun _ => 0) z
  let B := fun j : ℕ => lineTraceOperator (indexedCut (j : ℤ)) z
  obtain ⟨k,hk | hk⟩ := canonical_shift_contact_or_open_cap hz
  · have hEq := ReferenceResidual.residual_eq_spanLoad_at_contact B hWindow
      (fun j _ => indexedCut_line_eq_exterior j (strict_contact_other_exterior k hk j))
      (strict_contact_periodic_residual n hn hz k hk)
    refine ⟨hEq,?_⟩
    intro hm _
    rw [hEq,hm]
    have hK : 0 < bound := by unfold bound; positivity
    apply mul_neg_of_pos_of_neg hK
    apply ReferenceResidual.span_one_strict_at_contact (hm ▸ hWindow)
    rw [canonical_contact_distance k hk]
    exact ⟨abs_nonneg _,abs_lt.mpr hk⟩
  · obtain ⟨i,hi,hKi⟩ := open_cap_index_assigned k hWindow hk
    have hiSeam : z-(i : ℝ)*(2*π) ∈ Ioo a b := by
      rw [hKi] at hk
      simpa only [Int.cast_natCast] using hk
    have hW : P+B i = 2*Real.cos z := by
      simpa only [P,B,weldedTraceOperator,lineTraceOperator,symmetricDeficit,mul_zero,
        sub_zero,zero_div,integral_zero,add_zero] using
        indexed_welded_variation n hn (i : ℤ) hz (by simpa only [Int.cast_natCast] using hiSeam)
    have hE : ReferenceProfile.exterior (ReferenceResidual.rayDistance z i) = 1 := by
      apply ReferenceProfile.exterior_eq_one_of_le_capRadius
      unfold ReferenceResidual.rayDistance ReferenceProfile.capRadius
      rw [show z-(2*((i : ℤ) : ℝ)+1)*π = (z-(i : ℝ)*(2*π))-π by push_cast; ring]
      apply abs_le.mpr
      have hL := hiSeam.1
      have hR := hiSeam.2
      dsimp [a,b] at hL hR
      exact ⟨by linarith only [hL],by linarith only [hR]⟩
    have hC : ReferenceProfile.contact (ReferenceResidual.latticeDistance z) = 1 :=
      ReferenceProfile.contact_eq_one_of_contactRadius_le (open_cap_distance_ge_contactRadius k hk)
    refine ⟨ReferenceResidual.residual_eq_spanLoad_on_assigned_cap B hi hWindow ?_ hW hE hC,?_⟩
    · intro j hj
      apply indexedCut_line_eq_exterior j
      apply strict_cap_other_exterior hk
      rw [hKi]
      exact_mod_cast (Finset.mem_erase.mp hj).1
    · intro hm hOutside
      have hi0 : i = 0 := by have h := Finset.mem_range.mp hi; omega
      rw [hi0,Nat.cast_zero,zero_mul,sub_zero] at hiSeam
      exact (hOutside (Ioo_subset_Icc_self hiSeam)).elim
theorem indexedCut_dividedDifference_integrable {y : ℝ} (hy : y ∉ endpointLattice) (j : ℤ) :
    Integrable (fun s : ℝ => symmetricDeficit (indexedCut j) y s/s^2) := by
  classical
  let d := (j : ℝ)*(2*π)
  let x := y-d
  have hxA : x ≠ a := by
    intro h
    apply hy
    left
    exact ⟨j,by change a+d = y; dsimp [x] at h; linarith only [h]⟩
  have hxB : x ≠ b := by
    intro h
    apply hy
    right
    exact ⟨j,by change b+d = y; dsimp [x] at h; linarith only [h]⟩
  have hv : Continuous canonicalTrace :=
    continuous_variationTrace 1 Nat.one_pos oneRootGrid (fun _ => zero_lt_one)
  have hPer : Function.Periodic canonicalTrace (2*π) := oneRootGrid_trace_support.2.1
  obtain ⟨M,hM⟩ := (hPer.isBounded_of_continuous Real.two_pi_pos.ne' hv).exists_norm_le
  have hV (t : ℝ) : ‖canonicalTrace t‖ ≤ M := hM _ (mem_range_self t)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hV x)
  have hVm : Measurable canonicalCut := hv.measurable.indicator measurableSet_Ico
  have hVC (t : ℝ) : ‖canonicalCut t‖ ≤ M := by
    unfold canonicalCut
    by_cases ht : t ∈ Ico 0 (2*π)
    · rw [indicator_of_mem ht]
      exact hV t
    · simpa only [indicator_of_notMem ht,norm_zero] using hM0
  have hClosed (t : ℝ) :
      canonicalCut t = if t ∈ Icc a b then canonicalTrace t else 0 := by
    by_cases hSeam : t ∈ Icc a b
    · have hP : t ∈ Ico 0 (2*π) := by
        have hL := hSeam.1
        have hR := hSeam.2
        dsimp [a,b] at hL hR
        exact ⟨by linarith only [hL,Real.pi_gt_d2],by linarith only [hR,Real.pi_gt_d2]⟩
      rw [canonicalCut,indicator_of_mem hP,if_pos hSeam]
    · rw [canonicalCut,if_neg hSeam]
      by_cases hP : t ∈ Ico 0 (2*π)
      · rw [indicator_of_mem hP]
        exact ((oneRootGrid_trace_support.2.2 t hP).2
          (fun h => hSeam (Ioo_subset_Icc_self h))).2
      · exact indicator_of_notMem hP _
  have hC : ContDiffAt ℝ 2 canonicalCut x := by
    by_cases hx : x ∈ Ioo a b
    · apply (canonical_regular_seam hx).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      rw [hClosed,if_pos (Ioo_subset_Icc_self ht)]
    · have hx' : x ∉ Icc a b := by
        intro ht
        exact hx ⟨lt_of_le_of_ne ht.1 hxA.symm,lt_of_le_of_ne ht.2 hxB⟩
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx'] with t ht
      rw [hClosed,if_neg ht]
  obtain ⟨ρ,B,hρ,hB,hQ⟩ := exists_local_symmetric_quadratic_of_contDiffAt hC
  have hDiff (s : ℝ) : symmetricDeficit (indexedCut j) y s = symmetricDeficit canonicalCut x s := by
    unfold symmetricDeficit indexedCut
    rw [show y+s-(j : ℝ)*(2*π) = x+s by unfold x d; ring,
      show y-s-(j : ℝ)*(2*π) = x-s by unfold x d; ring]
  simp_rw [hDiff]
  exact integrable_line_dividedDifference (measurable_symmetricDeficit hVm x)
    hρ hB (by positivity : 0 ≤ 4*M) hQ (abs_symmetricDeficit_le hVC x)
theorem ae_nominal_group_cap_major_and_strict {N n : ℕ} (hn : 0 < n) (hN : 0 < N)
    (k l : Fin N → ℤ) (hPos : ∀ i, k i < l i)
    (hAdj : ∀ (i : Fin N) (hi : i.val+1 < N), l i = k ⟨i.val+1,hi⟩)
    (hWrap : l ⟨N-1,Nat.sub_lt hN Nat.zero_lt_one⟩ = k ⟨0,hN⟩+(n : ℤ))
    (i : Fin N) (m : ℕ) (hm : l i = k i+(m : ℤ))
    (A B : ℝ)
    (hA : |A-(k i : ℝ)*(2*π)| ≤ 881/1000)
    (hB : |(k i : ℝ)*(2*π)+2*(m : ℝ)*π-B| ≤ 881/1000) :
    let d := (k i : ℝ)*(2*π)
    let g := group (owner hN k l hPos hAdj hWrap) canonicalCut (k ⟨0,hN⟩) i
    ∀ᵐ y ∂(volume.restrict (Ioo A B)),
      let R := weldedTraceOperator (n : ℝ) canonicalTrace g y - 2*Real.cos y
      R ≤ bound*ReferenceResidual.spanLoad m (y-d) ∧
        (m = 1 → y ∉ Icc (d+a) (d+b) → R < 0) := by
  dsimp only
  let d := (k i : ℝ)*(2*π)
  let g := group (owner hN k l hPos hAdj hWrap) canonicalCut (k ⟨0,hN⟩) i
  have hSub : Function.Injective (fun y : ℝ => y-d) := fun _ _ h => by linarith only [h]
  have hRegular : ∀ᵐ y : ℝ, y-d ∉ endpointLattice := by
    rw [ae_iff]
    simp only [not_not]
    change volume ((fun y : ℝ => y-d) ⁻¹' endpointLattice) = 0
    exact (endpointLattice_countable.preimage hSub).measure_zero volume
  filter_upwards [ae_restrict_of_ae hRegular,ae_restrict_mem measurableSet_Ioo] with y hy hyI
  have hWithin := CosineContactLobes.reference_window_subset_turn hN k l hPos hAdj hWrap i
  let z := y-d
  have hInt (j : ℕ) (_ : j ∈ Finset.range m) :
      Integrable (fun s : ℝ => symmetricDeficit (indexedCut (j : ℤ)) z s/s^2) :=
    indexedCut_dividedDifference_integrable hy j
  have hG (t : ℝ) : g t = ∑ j ∈ Finset.range m, indexedCut (j : ℤ) (t-d) :=
    (group_eq_nominal_window hN k l hPos hAdj hWrap i hWithin canonicalCut t).trans
      (nominal_window_eq_centered (k i) (l i) m hm canonicalCut t)
  change weldedTraceOperator (n : ℝ) canonicalTrace g y - 2*Real.cos y ≤
      bound*ReferenceResidual.spanLoad m z ∧ _
  rw [grouped_welded_residual_eq_centered (n : ℝ) (k i) m g y hG hInt]
  by_cases hW : -a ≤ z ∧ -a ≤ ReferenceResidual.opposite m z
  · obtain ⟨hEq,hStrict⟩ := active_canonical_residual n hn hy hW
    refine ⟨hEq.le,fun hm hOutside => hStrict hm ?_⟩
    intro hIn
    have h1 : a ≤ y-d := hIn.1
    have h2 : y-d ≤ b := hIn.2
    exact hOutside ⟨by linarith only [h1],by linarith only [h2]⟩
  · have hLo : -(881/1000 : ℝ) ≤ z := by
      have h := (abs_le.mp hA).1
      dsimp [z,d]
      linarith only [h,hyI.1]
    have hHi : -(881/1000 : ℝ) ≤ 2*(m : ℝ)*π-z := by
      have h := (abs_le.mp hB).1
      dsimp [z,d]
      linarith only [h,hyI.2]
    have hR : weldedTraceOperator (n : ℝ) canonicalTrace (fun _ => 0) z +
        (∑ j ∈ Finset.range m, lineTraceOperator (indexedCut (j : ℤ)) z) - 2*Real.cos z < 0 := by
      by_cases hz : z < -a
      · exact left_overlap_canonical_residual_neg n hn m hLo hz hy
      · have hw : 2*(m : ℝ)*π-z < -a := lt_of_not_ge fun h => hW ⟨le_of_not_gt hz,h⟩
        exact right_overlap_canonical_residual_neg n hn m hHi hw hy
    refine ⟨?_,fun _ _ => hR⟩
    rw [ReferenceResidual.spanLoad,if_neg (show
      ¬ (-ReferenceProfile.contactRadius ≤ z ∧ -ReferenceProfile.contactRadius ≤ ReferenceResidual.opposite m z) from hW),
      mul_zero]
    exact hR.le
end Krzyz.Proofs.CanonicalReferenceFlux
end Replay_CanonicalReferenceFlux
noncomputable section Replay_ReferenceVariationMass
namespace Krzyz.Proofs.ReferenceVariationMass
open Complex Set AtomMotion BoundaryClosed BoundaryCoefficient BoundaryTrace BoundaryVariation
  BoundaryRadial SpatialCoefficientSplit ContourReflection ReferenceCapTraces WeldedVariationMean
open scoped ComplexConjugate Real
abbrev elementaryTrace : ℝ → ℝ :=
  variationTrace 1 Nat.one_pos oneRootGrid (fun _ => zero_lt_one)
theorem elementary_sourcePotential (z : ℂ) :
    sourcePotential 1 (diskFunction oneRootGrid) z =
      (Real.exp (-1) : ℂ)*(z⁻¹-z) := by
  have hCoeff : Krzyz.coeff 0 (diskFunction oneRootGrid) = (Real.exp (-1) : ℂ) := by
    rw [oneRootGrid_diskFunction_eq_model]
    simp [Krzyz.coeff,Krzyz.model]
  have hLower (w : ℂ) : lowerPart 1 (diskFunction oneRootGrid) w =
      (Real.exp (-1) : ℂ)*w⁻¹ := by simp [lowerPart,hCoeff]
  simp only [sourcePotential,FourierDefectMotion.sharp,hLower,reflect,inv_inv,map_mul,conj_conj,conj_ofReal]
  ring
theorem elementaryTrace_nonpos (y : ℝ) : elementaryTrace y ≤ 0 := by
  obtain ⟨_,hPer,hSupport⟩ := oneRootGrid_trace_support
  have hp : Function.Periodic elementaryTrace (2*π) := hPer
  obtain ⟨j,hj,_⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos y (0 : ℝ)
  let x := y+j*(2*π)
  have hx : x ∈ Ico 0 (2*π) := by simpa only [x,zsmul_eq_mul,zero_add] using hj
  have hShift : elementaryTrace x = elementaryTrace y := hp.int_mul j y
  rw [← hShift]
  by_cases hOutside : x ∉ Ioo (π/2-1) (3*π/2+1)
  · exact le_of_eq (((hSupport x hx).2 hOutside).2)
  have hx' : x ∈ Ioo (π/2-1) (3*π/2+1) := not_not.mp hOutside
  obtain ⟨hl,hr⟩ := oneRootGrid_physical_endpoints
  have hImage := image_scaledBoundaryAngle_Ioo (q := 1) zero_lt_one oneRootGrid
    (fun _ => zero_lt_one) (π/2) (3*π/2)
  simp only [one_mul,hl,hr] at hImage
  rw [← hImage] at hx'
  obtain ⟨θ,hθ,hAngle⟩ := hx'
  change boundaryAngle 1 oneRootGrid θ = x at hAngle
  rw [← hAngle]
  have hTrace := variationTrace_at_boundaryAngle 1 Nat.one_pos oneRootGrid (fun _ => zero_lt_one) θ
  simp only [Nat.cast_one,one_mul] at hTrace
  change elementaryTrace (boundaryAngle 1 oneRootGrid θ) =
    (sourcePotential 1 (diskFunction oneRootGrid) (boundaryPoint 1 oneRootGrid θ)).re at hTrace
  rw [hTrace]
  let ρ := zeroRadius 1 oneRootGrid θ
  let z := boundaryPoint 1 oneRootGrid θ
  have hN : ‖z‖ = Real.exp (-ρ) := BoundaryRadial.norm_point (norm_site θ) _
  have hρ : 0 ≤ ρ := zeroRadius_nonneg _ _ _
  change (sourcePotential 1 (diskFunction oneRootGrid) z).re ≤ 0
  have hzRe : z.re ≤ 0 := by
    change ((Real.exp (-ρ) : ℂ)*site θ).re ≤ 0
    rw [Complex.re_ofReal_mul]
    change Real.exp (-ρ) * (Complex.exp ((θ:ℂ)*I)).re ≤ 0
    rw [Complex.exp_ofReal_mul_I_re]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith only [hθ.2])).le
  have hNormPos : 0 < normSq z := by
    rw [normSq_eq_norm_sq,hN]
    positivity
  have hNormLe : normSq z ≤ 1 := by
    rw [normSq_eq_norm_sq,hN]
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hρ)
    nlinarith [Real.exp_pos (-ρ)]
  have hInv : 0 ≤ (normSq z)⁻¹ - 1 :=
    sub_nonneg.mpr ((one_le_inv₀ hNormPos).mpr hNormLe)
  rw [elementary_sourcePotential,Complex.re_ofReal_mul,Complex.sub_re,Complex.inv_re]
  apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
  rw [div_eq_mul_inv,show z.re*(normSq z)⁻¹-z.re = z.re*((normSq z)⁻¹-1) by ring]
  exact mul_nonpos_of_nonpos_of_nonneg hzRe hInv
end Krzyz.Proofs.ReferenceVariationMass
end Replay_ReferenceVariationMass
noncomputable section Replay_OrderedCapConclusion
namespace Krzyz.Proofs.OrderedCapConclusion
open Set Filter MeasureTheory AtomMotion BoundaryClosed BoundaryTrace BoundaryCapMap
  BoundaryCapSupportPeriodization ActualSourceCapChart CosineContactLobes
  ReferenceResidual ReferenceFiniteAngular ActualCapConclusion ActualCapSupport
  ActualMixedPairing NominalReferenceGrouping CanonicalReferenceFlux ReferenceVariationMass
open scoped BigOperators Real
theorem atomic_canonical_of_uniform_moments {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    (hMoments : ∀ {j : ℕ} {α β s : ℝ}, 2 ≤ j → |α| ≤ 881/1000 → |β| ≤ 881/1000 →
      s ∈ Icc 0 1 → momentPlus j α β s < 0 ∧ momentMinus j α β s < 0) :
    IsCanonical n (diskFunction p) := by
  classical
  let N := Fintype.card ι
  let hN : 0 < N := Fintype.card_pos
  let q := (n : ℝ)
  let T := 2*π*q
  let A := fun t => q*boundaryAngle q p t
  let u := scaledTrace (Nat.cast_pos.mpr hn) p hp
  obtain ⟨cut,L,R,c,e,k,l,m,hSigns,hInside,hOrder,hContact,hSpans,hAdj,hWrap,_,_⟩ :=
    exists_ordered_contact_cycle n hn p hMax hp hSite
  let E := e.symm
  let L' := L ∘ E
  let R' := R ∘ E
  let c' := c ∘ E
  let I (i : ι) := Ioo (A (L' i)) (A (R' i))
  have hSigns' (i : ι) : Signs n p i (L' i) (R' i) (c' i) := by
    simpa only [L',R',c',E,Function.comp_apply,Equiv.apply_symm_apply] using hSigns (E i)
  have hInside' (i : ι) : A cut < A (L' i) ∧ A (R' i) < A cut+T := hInside (E i)
  have hIn : ∀ i, I i ⊆ Ico (A cut) (A cut+T) :=
    fun i _ ht => ⟨((hInside' i).1.trans ht.1).le,ht.2.trans (hInside' i).2⟩
  have hSep (i j : ι) (hij : i ≠ j) :
      A (R' i) < A (L' j) ∨ A (R' j) < A (L' i) := by
    rcases lt_or_gt_of_ne (E.injective.ne hij) with h | h
    · exact Or.inl (hOrder (E i) (E j) h)
    · exact Or.inr (hOrder (E j) (E i) h)
  have hDisj : Pairwise fun i j => Disjoint (I i) (I j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro t hi hj
    rcases hSep i j hij with h | h
    · exact (hj.1.trans (hi.2.trans h)).false
    · exact (hi.1.trans (hj.2.trans h)).false
  have hZero (t : ℝ) (ht : t ∈ Ico (A cut) (A cut+T))
      (h : ∀ i, t ∉ I i) : u t = 0 := by
    apply (hContact t ht ?_).1
    intro j
    simpa only [I,L',R',E,Function.comp_apply,Equiv.symm_apply_apply] using h (e j)
  have hCenter (j : Fin N) : center (l j) = center (k j)+2*(m j : ℝ)*π := by
    rw [(hSpans j).2.1]
    unfold CosineContactLobes.center
    push_cast
    ring
  have hOffset (j : Fin N) : |A (L j)-center (k j)| ≤ 881/1000 ∧
      |center (k j)+2*(m j : ℝ)*π-A (R j)| ≤ 881/1000 := by
    obtain ⟨_,_,ha,hb⟩ := hSpans j
    rw [← hCenter j,abs_sub_comm (center (l j)) (A (R j))]
    exact ⟨ha.le,hb.le⟩
  have hPos (j : Fin N) : k j < l j := by
    have hj : (0 : ℤ) < (m j : ℤ) := by exact_mod_cast (hSpans j).1
    rw [(hSpans j).2.1]
    omega
  let own := owner hN k l hPos hAdj hWrap
  let first := k ⟨0,hN⟩
  let vOrdered := group own canonicalCut first
  let v := vOrdered ∘ E
  have hNeg : ∀ t, canonicalTrace t ≤ 0 := elementaryTrace_nonpos
  obtain ⟨hVInt,hVNeg,hVMean,_⟩ := canonical_group_periodization_and_mass hn own first hNeg
  have hMean : (∑ i : ι, ∫ t : ℝ, v i t) = -T*bound :=
    (E.sum_comp (fun j => ∫ t : ℝ, vOrdered j t)).trans hVMean
  obtain ⟨hUV,hVU,hSym⟩ := actual_nominal_welded_mixed_inputs hn p e hMax hp hSite
    (cut := cut) (L := L') (R := R') (c := c') hSigns' hIn hDisj hZero own first hNeg
  have hReference (i : ι) :=
    ae_nominal_group_cap_major_and_strict hn hN k l hPos hAdj hWrap (E i) (m (E i))
      (hSpans (E i)).2.1 (A (L' i)) (A (R' i)) (hOffset (E i)).1 (hOffset (E i)).2
  refine canonical_of_compared_caps n hn p hMax hp hSite (cut := cut)
    (L := L') (R := R') (c := c') hSigns' hInside' hSep hZero
    (k ∘ E) (m ∘ E) (fun i => (hSpans (E i)).1) (fun i => hOffset (E i)) hMoments
    canonicalTrace v (fun i => Eventually.of_forall (hVNeg (E i))) (fun i => hVInt (E i)) hMean
    hUV hVU hSym ?_ ?_
  · intro i
    exact (hReference i).mono (fun _ h => h.1)
  · intro i hi
    exact (hReference i).mono (fun _ h => h.2 hi)
theorem conjecture_of_uniform_span_moments
    (hMoments : ∀ {m : ℕ} {α β s : ℝ}, 2 ≤ m → |α| ≤ 881/1000 → |β| ≤ 881/1000 →
      s ∈ Icc 0 1 → momentPlus m α β s < 0 ∧ momentMinus m α β s < 0) : Conjecture := by
  apply conjecture_of_normalized_maximizers
  intro n hn f hf
  by_cases hOne : n = 1
  · subst n
    have hModel : ‖coeff 1 (model 1 1 1)‖ = bound :=
      norm_coeff_model Nat.one_pos (by simp) (by simp)
    have hLower : bound ≤ ‖coeff 1 f‖ := by
      rw [← hModel]
      exact hf.1.2 _ (model_admissible Nat.one_pos (by simp) (by simp))
    have hFirst := coeff_one_le_and_eq_imp_canonical hf.1.1
    exact hFirst.2 (le_antisymm hFirst.1 hLower)
  obtain ⟨_,support,p,_,hne,_,hp,hSite,_,hRep,hMax,_,_,_⟩ :=
    hf.exists_atom_shape_with_phase_zeros hn
  letI : Nonempty support := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨⟨i,hi⟩⟩
  obtain ⟨η,ξ,hη,hξ,hEq⟩ := atomic_canonical_of_uniform_moments n hn p hMax hp hSite hMoments
  exact ⟨η,ξ,hη,hξ,hRep.trans hEq⟩
end Krzyz.Proofs.OrderedCapConclusion
end Replay_OrderedCapConclusion
noncomputable section Replay_ReferenceInverseBounds
namespace Krzyz.ReferenceProfile
open Set ReferencePrimitives
theorem contact_ge_of_arctan_lower {p t d : ℝ} (hp : p ∈ Icc 0 1)
    (ht : t ≤ Real.arctan p) (hd : d ≤ 2 * t - p) :
    2 / (1 + p ^ 2) ≤ contact d := by
  have hdist : d ≤ contactDistance p := by unfold contactDistance; linarith only [ht, hd]
  calc
    _ = contact (contactDistance p) := by rw [contact, contactParameter_leftInverse hp]
    _ ≤ _ := contact_antitone hdist
def arctanPartial (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / (2 * j + 1 : ℕ)
def arctanPartialSlope (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * x ^ (2 * j)
theorem hasDerivAt_arctanPartial (n : ℕ) (x : ℝ) :
    HasDerivAt (arctanPartial n) (arctanPartialSlope n x) x := by
  unfold arctanPartial arctanPartialSlope
  refine HasDerivAt.fun_sum ?_
  intro j _
  have hpow := (hasDerivAt_id' x).fun_pow (2 * j + 1)
  apply ((hpow.const_mul ((-1 : ℝ) ^ j)).div_const ((2 * j + 1 : ℕ) : ℝ)).congr_deriv
  have hden : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  apply (div_eq_iff hden).2
  simp only [Nat.add_sub_cancel, mul_one]
  ring
theorem geom_slope (n : ℕ) (x : ℝ) :
    (1 + x ^ 2) * arctanPartialSlope n x = 1 - (-1 : ℝ) ^ n * x ^ (2 * n) := by
  induction n with
  | zero => simp [arctanPartialSlope]
  | succ n ih =>
    unfold arctanPartialSlope at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ (-1 : ℝ),
      show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    ring
theorem hasDerivAt_arctan_error (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => Real.arctan y - arctanPartial n y)
      (((-1 : ℝ) ^ n * x ^ (2 * n)) / (1 + x ^ 2)) x := by
  apply ((Real.hasDerivAt_arctan x).sub (hasDerivAt_arctanPartial n x)).congr_deriv
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  calc
    _ = (1 - (1 + x ^ 2) * arctanPartialSlope n x) / (1 + x ^ 2) := by
      field_simp [hden]
    _ = _ := by rw [geom_slope, sub_sub_cancel]
theorem arctanPartial_bounds {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    arctanPartial (2 * k) x ≤ Real.arctan x ∧
      Real.arctan x ≤ arctanPartial (2 * k + 1) x := by
  let E (n : ℕ) := fun y => Real.arctan y - arctanPartial n y
  have hE₀ (n : ℕ) : E n 0 = 0 := by
    unfold E arctanPartial
    rw [Real.arctan_zero, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro j _
    have h : 2 * j + 1 ≠ 0 := by omega
    simp only [zero_pow h, mul_zero, zero_div]
  have hEven : (-1 : ℝ) ^ (2 * k) = 1 := by
    rw [pow_mul]
    norm_num
  have hOdd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, hEven, one_mul]
  have hmon : Monotone (E (2 * k)) := by
    apply monotone_of_deriv_nonneg (fun y => (hasDerivAt_arctan_error (2 * k) y).differentiableAt)
    intro y
    rw [(hasDerivAt_arctan_error (2 * k) y).deriv, hEven, one_mul, pow_mul]
    positivity
  have hanti : Antitone (E (2 * k + 1)) := by
    apply antitone_of_deriv_nonpos (fun y => (hasDerivAt_arctan_error (2 * k + 1) y).differentiableAt)
    intro y
    rw [(hasDerivAt_arctan_error (2 * k + 1) y).deriv, hOdd, neg_one_mul, pow_mul]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have h₀ := hmon hx
  have h₁ := hanti hx
  rw [hE₀] at h₀ h₁
  exact ⟨sub_nonneg.mp h₀, sub_nonpos.mp h₁⟩
end Krzyz.ReferenceProfile
end Replay_ReferenceInverseBounds
noncomputable section Replay_ReferenceTangentCert
namespace Krzyz.ReferenceTangentCert
open Set ReferenceProfile ReferencePrimitives
open scoped Real
def lower (x : ℝ) : ℝ := x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7
def upper (x : ℝ) : ℝ := lower x + x ^ 9 / 9
theorem hasDerivAt_lower (x : ℝ) :
    HasDerivAt lower (1 - x ^ 2 + x ^ 4 - x ^ 6) x := by
  have h := hasDerivAt_id' x
  unfold lower
  apply (((h.sub ((h.fun_pow 3).div_const 3)).add ((h.fun_pow 5).div_const 5)).sub
    ((h.fun_pow 7).div_const 7)).congr_deriv
  norm_num
theorem hasDerivAt_upper (x : ℝ) :
    HasDerivAt upper (1 - x ^ 2 + x ^ 4 - x ^ 6 + x ^ 8) x := by
  unfold upper
  apply ((hasDerivAt_lower x).add (((hasDerivAt_id' x).fun_pow 9).div_const 9)).congr_deriv
  norm_num
theorem arctan_bounds {x : ℝ} (hx : 0 ≤ x) :
    lower x ≤ Real.arctan x ∧ Real.arctan x ≤ upper x := by
  let f := fun y : ℝ => Real.arctan y - lower y
  let g := fun y : ℝ => upper y - Real.arctan y
  have hf (y : ℝ) : HasDerivAt f (y ^ 8 / (1 + y ^ 2)) y := by
    apply ((Real.hasDerivAt_arctan y).sub (hasDerivAt_lower y)).congr_deriv
    have hne : 1 + y ^ 2 ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hg (y : ℝ) : HasDerivAt g (y ^ 10 / (1 + y ^ 2)) y := by
    apply ((hasDerivAt_upper y).sub (Real.hasDerivAt_arctan y)).congr_deriv
    have hne : 1 + y ^ 2 ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hfm := monotone_of_deriv_nonneg (fun y => (hf y).differentiableAt) fun y => by
    rw [(hf y).deriv]
    positivity
  have hgm := monotone_of_deriv_nonneg (fun y => (hg y).differentiableAt) fun y => by
    rw [(hg y).deriv]
    positivity
  have hfx := hfm hx
  have hgx := hgm hx
  have hf0 : f 0 = 0 := by norm_num [f, lower]
  have hg0 : g 0 = 0 := by norm_num [g, upper, lower]
  rw [hf0] at hfx
  rw [hg0] at hgx
  exact ⟨sub_nonneg.mp hfx, sub_nonneg.mp hgx⟩
theorem arctan_lower_bound {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 ≤ Real.arctan x :=
  (arctan_bounds hx).1
theorem arctan_reduce {p : ℝ} (hp : 0 ≤ p) :
    Real.arctan p = π / 4 - Real.arctan ((1 - p) / (1 + p)) := by
  have hd : 0 < 1 + p := by positivity
  have hu : p * ((1 - p) / (1 + p)) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ hd]
    nlinarith [sq_nonneg p]
  have he : (p + (1 - p) / (1 + p)) / (1 - p * ((1 - p) / (1 + p))) = 1 := by
    apply (div_eq_iff (sub_pos.mpr hu).ne').mpr
    field_simp [hd.ne']
    ring
  have h := Real.arctan_add hu
  rw [he, Real.arctan_one] at h
  linarith only [h]
theorem exteriorParameter_bracket {d a b : ℝ} (hd : capRadius ≤ d)
    (ha : a ∈ Ioc 0 1) (hb : b ∈ Ioc 0 1)
    (hl : d < exteriorDistance a) (hr : exteriorDistance b < d) :
    exteriorParameter d ∈ Ioo a b := by
  have he := exteriorParameter_eq_distance hd
  have hp := exteriorParameter_mem d
  refine ⟨?_, ?_⟩
  · by_contra! h
    have h' := strictAntiOn_exteriorDistance.antitoneOn hp ha h
    rw [he] at h'
    exact (not_le_of_gt hl) h'
  · by_contra! h
    have h' := strictAntiOn_exteriorDistance.antitoneOn hb hp h
    rw [he] at h'
    exact (not_le_of_gt hr) h'
theorem left_bracket :
    exteriorParameter (π - 14 / 25) ∈ Ioo (8689 / 10000) (8691 / 10000) := by
  apply exteriorParameter_bracket (by unfold capRadius; linarith only [Real.pi_gt_d6])
    (by norm_num) (by norm_num)
  · unfold exteriorDistance
    rw [arctan_reduce (by norm_num)]
    have h := (arctan_bounds (x := (1 - 8689 / 10000) / (1 + 8689 / 10000)) (by norm_num)).2
    norm_num [upper, lower] at h ⊢
    linarith only [h, Real.pi_lt_d6]
  · unfold exteriorDistance
    rw [arctan_reduce (by norm_num)]
    have h := (arctan_bounds (x := (1 - 8691 / 10000) / (1 + 8691 / 10000)) (by norm_num)).1
    norm_num [upper, lower] at h ⊢
    linarith only [h, Real.pi_gt_d6]
theorem right_bracket :
    exteriorParameter (π + 14 / 25) ∈ Ioo (3254 / 10000) (3256 / 10000) := by
  apply exteriorParameter_bracket (by unfold capRadius; linarith only [Real.pi_gt_d6])
    (by norm_num) (by norm_num)
  · unfold exteriorDistance
    have h := (arctan_bounds (x := 3254 / 10000) (by norm_num)).1
    norm_num [lower] at h ⊢
    linarith only [h, Real.pi_lt_d6]
  · unfold exteriorDistance
    have h := (arctan_bounds (x := 3256 / 10000) (by norm_num)).2
    norm_num [upper, lower] at h ⊢
    linarith only [h, Real.pi_gt_d6]
theorem center_bracket :
    contactParameter (14 / 25) ∈ Ioo (8564 / 10000) (8565 / 10000) := by
  have hd : (14 / 25 : ℝ) ∈ Icc 0 contactRadius := by
    exact ⟨by norm_num, by unfold contactRadius; linarith only [Real.pi_gt_d6]⟩
  have hp := contactParameter_mem (14 / 25)
  have he := contactParameter_eq_distance hd
  have hl : contactDistance (8564 / 10000) < 14 / 25 := by
    unfold contactDistance
    rw [arctan_reduce (by norm_num)]
    have h := (arctan_bounds (x := (1 - 8564 / 10000) / (1 + 8564 / 10000)) (by norm_num)).1
    norm_num [upper, lower] at h ⊢
    linarith only [h, Real.pi_lt_d6]
  have hr : (14 / 25 : ℝ) < contactDistance (8565 / 10000) := by
    unfold contactDistance
    rw [arctan_reduce (by norm_num)]
    have h := (arctan_bounds (x := (1 - 8565 / 10000) / (1 + 8565 / 10000)) (by norm_num)).2
    norm_num [upper, lower] at h ⊢
    linarith only [h, Real.pi_gt_d6]
  constructor
  · by_contra! h
    have h' := strictMonoOn_contactDistance.monotoneOn hp (by norm_num) h
    rw [he] at h'
    exact (not_le_of_gt hl) h'
  · by_contra! h
    have h' := strictMonoOn_contactDistance.monotoneOn (by norm_num) hp h
    rw [he] at h'
    exact (not_le_of_gt hr) h'
theorem primitiveParameter_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : primitiveParameter a ≤ primitiveParameter b := by
  have ha' := hab.trans hb
  have hprod : a * b ≤ 1 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hb)]
  unfold primitiveParameter
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply sub_nonneg.mp
  rw [show 2 * b * (1 + a ^ 2) - 2 * a * (1 + b ^ 2) =
    2 * (b - a) * (1 - a * b) by ring]
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hab)) (sub_nonneg.mpr hprod)
theorem value_gt :
    -(537 / 1000 : ℝ) <
      -primitiveParameter (contactParameter (14 / 25)) +
      primitiveParameter (exteriorParameter (π - 14 / 25)) -
      primitiveParameter (exteriorParameter (π + 14 / 25)) + (9 / 100) * (14 / 25) := by
  have hc := primitiveParameter_le (contactParameter_mem (14 / 25)).1 center_bracket.2.le
    (by norm_num)
  have hl := primitiveParameter_le (by norm_num) left_bracket.1.le
    (exteriorParameter_mem (π - 14 / 25)).2
  have hr := primitiveParameter_le (exteriorParameter_mem (π + 14 / 25)).1.le
    right_bracket.2.le (by norm_num)
  norm_num [primitiveParameter] at hc hl hr ⊢
  linarith only [hc, hl, hr]
theorem exteriorValue_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    2 * a ^ 2 / (1 + a ^ 2) ≤ 2 * b ^ 2 / (1 + b ^ 2) := by
  have hs : a ^ 2 ≤ b ^ 2 := by gcongr
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hs]
theorem contactValue_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    2 / (1 + b ^ 2) ≤ 2 / (1 + a ^ 2) := by
  have hs : a ^ 2 ≤ b ^ 2 := by gcongr
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [hs]
theorem slope_bounds :
    -contact (14 / 25) + exterior (π - 14 / 25) + exterior (π + 14 / 25) +
      9 / 100 ∈ Ioo (-1 / 50) 0 := by
  have hc := (contactParameter_mem (14 / 25)).1
  have hl := (exteriorParameter_mem (π - 14 / 25)).1.le
  have hr := (exteriorParameter_mem (π + 14 / 25)).1.le
  constructor
  · have hc₁ := contactValue_le (by norm_num) center_bracket.1.le
    have hl₁ := exteriorValue_le (by norm_num) left_bracket.1.le
    have hr₁ := exteriorValue_le (by norm_num) right_bracket.1.le
    norm_num [contact, exterior] at hc₁ hl₁ hr₁ ⊢
    linarith only [hc₁, hl₁, hr₁]
  · have hc₁ := contactValue_le hc center_bracket.2.le
    have hl₁ := exteriorValue_le hl left_bracket.2.le
    have hr₁ := exteriorValue_le hr right_bracket.2.le
    norm_num [contact, exterior] at hc₁ hl₁ hr₁ ⊢
    linarith only [hc₁, hl₁, hr₁]
end Krzyz.ReferenceTangentCert
end Replay_ReferenceTangentCert
section Replay_ReferenceRationalProfiles
namespace Krzyz.ReferenceProfile
open Set
open scoped Real
def rationalArctanPartial (n : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range n, (-1 : ℚ) ^ j * x ^ (2 * j + 1) / (2 * j + 1 : ℕ)
@[simp] theorem cast_rationalArctanPartial (n : ℕ) (x : ℚ) :
    (rationalArctanPartial n x : ℝ) = arctanPartial n (x : ℝ) := by
  simp [rationalArctanPartial, arctanPartial]
end Krzyz.ReferenceProfile
end Replay_ReferenceRationalProfiles
section Replay_ReferenceInverseGrid
namespace Krzyz.ReferenceProfile
end Krzyz.ReferenceProfile
end Replay_ReferenceInverseGrid
noncomputable section Replay_ReferenceNearDensityBound
namespace Krzyz.ReferenceNear
open ReferenceProfile ReferenceResidual ReferenceTail RayTail
open scoped Real
end Krzyz.ReferenceNear
end Replay_ReferenceNearDensityBound
noncomputable section Replay_ReferenceNearGrid
namespace Krzyz.ReferenceNear
open Set ReferenceProfile ReferenceResidual
open scoped Real
end Krzyz.ReferenceNear
end Replay_ReferenceNearGrid
noncomputable section Replay_ReferenceNearGridDensity
namespace Krzyz.ReferenceNear
open Set ReferenceProfile ReferenceResidual
open scoped Real
end Krzyz.ReferenceNear
end Replay_ReferenceNearGridDensity
noncomputable section Replay_ReferenceIntegerEnclosures
namespace Krzyz.ReferenceNear
end Krzyz.ReferenceNear
end Replay_ReferenceIntegerEnclosures
noncomputable section Replay_ReferenceNearPanelWeights
namespace Krzyz.ReferenceNear
open Set MeasureTheory
def quadraturePoint (N i : ℕ) : ℚ := (i : ℚ) / N
@[simp] theorem cast_quadraturePoint (N i : ℕ) :
    (quadraturePoint N i : ℝ) = (i : ℝ) / N := by simp [quadraturePoint]
end Krzyz.ReferenceNear
end Replay_ReferenceNearPanelWeights
section Replay_ReferenceRangeMaximum
namespace Krzyz.ReferenceRangeMaximum
end Krzyz.ReferenceRangeMaximum
end Replay_ReferenceRangeMaximum
noncomputable section Replay_ReferenceNearCover
namespace Krzyz.ReferenceNear
open Set MeasureTheory
inductive EndpointPartition
  | leaf
  | branch (middle : ℤ) (left right : EndpointPartition)
end Krzyz.ReferenceNear
end Replay_ReferenceNearCover
section Replay_ReferenceNearKernelWeights
namespace Krzyz.ReferenceNear
end Krzyz.ReferenceNear
end Replay_ReferenceNearKernelWeights
noncomputable section Replay_ReferenceNearCheckedRow
namespace Krzyz.ReferenceNear
open Set ReferenceProfile
end Krzyz.ReferenceNear
end Replay_ReferenceNearCheckedRow
noncomputable section Replay_ReferenceFarCert
namespace Krzyz.ReferenceFarCert
open scoped Real
def farScale (d : ℝ) : ℝ := √(d / (1 - d / 54))
def farUpper : ℝ :=
  (538 / 1000) * (farScale ((ReferenceProfile.contactRadius + π) / 2) +
    farScale (2 * π + (ReferenceProfile.contactRadius + π) / 2 - 881 / 1000) -
    farScale (2 * π - 881 / 1000))
def farLower : ℝ :=
  (2 * (1 + (12 / 5) / 100) *
    (√(292 / 25) - √(12 / 5) * Real.arctan (√((292 / 25) / (12 / 5)))) -
    ((292 / 25) * √(292 / 25)) / 150) / π
theorem pi_lower : (3.1415926 : ℝ) < π := by
  linarith only [Real.pi_gt_d20]
theorem pi_upper : π < (3.1415927 : ℝ) := by
  linarith only [Real.pi_lt_d20]
theorem farScale_lt {d b : ℝ} (hd : 0 ≤ d) (hd' : d < 54) (hb : 0 < b)
    (h : d < b ^ 2 * (1 - d / 54)) : farScale d < b := by
  unfold farScale
  have hden : 0 < 1 - d / 54 := by linarith only [hd']
  exact (Real.sqrt_lt (div_nonneg hd hden.le) hb.le).mpr ((div_lt_iff₀ hden).mpr h)
theorem lt_farScale {d b : ℝ} (hd : d < 54) (hb : 0 ≤ b)
    (h : b ^ 2 * (1 - d / 54) < d) : b < farScale d := by
  unfold farScale
  have hden : 0 < 1 - d / 54 := by linarith only [hd]
  exact (Real.lt_sqrt hb).mpr ((lt_div_iff₀ hden).mpr h)
theorem farUpper_lt_cut : farUpper < 493 / 500 := by
  have h₁ : farScale ((ReferenceProfile.contactRadius + π) / 2) < 1.38647 := by
    unfold ReferenceProfile.contactRadius
    apply farScale_lt
    · linarith only [pi_lower]
    · linarith only [pi_upper]
    · norm_num
    · norm_num
      linarith only [pi_upper]
  have h₂ : farScale (2 * π + (ReferenceProfile.contactRadius + π) / 2 -
      881 / 1000) < 2.89578 := by
    unfold ReferenceProfile.contactRadius
    apply farScale_lt
    · linarith only [pi_lower]
    · linarith only [pi_upper]
    · norm_num
    · norm_num
      linarith only [pi_upper]
  have h₃ : (2.45004 : ℝ) < farScale (2 * π - 881 / 1000) := by
    apply lt_farScale
    · linarith only [pi_upper]
    · norm_num
    · norm_num
      linarith only [pi_lower]
  unfold farUpper
  linarith only [h₁, h₂, h₃]
theorem arctan_lt :
    Real.arctan (√(((292 / 25) / (12 / 5)) : ℝ)) < 1.14529 := by
  let x : ℝ := √(((12 / 5) / (292 / 25)) : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hrec : x⁻¹ = √(((292 / 25) / (12 / 5)) : ℝ) := by
    dsimp [x]
    rw [← Real.sqrt_inv]
    norm_num
  have hs : (0.45329 : ℝ) < x := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num
  have hbound := ReferenceTangentCert.arctan_lower_bound
    (x := 0.45329) (by norm_num)
  have hmono := Real.arctan_strictMono hs
  rw [← hrec, Real.arctan_inv_of_pos hx]
  norm_num at hbound
  linarith only [hbound, hmono, pi_upper]
theorem cut_lt_farLower : (493 / 500 : ℝ) < farLower := by
  have hl : (3.41760 : ℝ) < √(292 / 25) := by
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hu : √(292 / 25 : ℝ) < 3.41761 := by
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hk : √(12 / 5 : ℝ) < 1.54920 := by
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 0 ≤ Real.arctan (√(((292 / 25) / (12 / 5)) : ℝ)) :=
    Real.arctan_nonneg.mpr (Real.sqrt_nonneg _)
  have hmul : √(12 / 5 : ℝ) * Real.arctan (√(((292 / 25) / (12 / 5)) : ℝ)) <
      1.54920 * 1.14529 := by
    calc
      _ ≤ (1.54920 : ℝ) * Real.arctan (√(((292 / 25) / (12 / 5)) : ℝ)) :=
        mul_le_mul_of_nonneg_right hk.le hp
      _ < _ := mul_lt_mul_of_pos_left arctan_lt (by norm_num)
  unfold farLower
  apply (lt_div_iff₀ Real.pi_pos).mpr
  linarith only [hl, hu, hmul, pi_upper]
end Krzyz.ReferenceFarCert
end Replay_ReferenceFarCert
noncomputable section Replay_ReferenceFarIntegral
namespace Krzyz.ReferenceFarIntegral
open Set MeasureTheory
open scoped Real
def length : ℝ := 292 / 25
def shift : ℝ := 12 / 5
def s : ℝ := √shift
theorem shift_pos : 0 < shift := by norm_num [shift]
theorem s_pos : 0 < s := Real.sqrt_pos_of_pos shift_pos
theorem sq_s : s ^ 2 = shift := Real.sq_sqrt shift_pos.le
def retained (d : ℝ) : ℝ := √d * (1 - d / 100) / (d + shift)
def transformed (u : ℝ) : ℝ :=
  u * (1 - u ^ 2 / 100) / (u ^ 2 + shift) * (2 * u)
def antiderivative (u : ℝ) : ℝ :=
  2 * (1 + shift / 100) * (u - s * Real.arctan (u / s)) - u ^ 3 / 150
theorem hasDerivAt_antiderivative (u : ℝ) :
    HasDerivAt antiderivative (transformed u) u := by
  have ht := ((hasDerivAt_id' u).div_const s).arctan
  have h := (((hasDerivAt_id' u).sub (ht.const_mul s)).const_mul
    (2 * (1 + shift / 100))).sub (((hasDerivAt_id' u).fun_pow 3).div_const 150)
  apply h.congr_deriv
  change 2 * (1 + shift / 100) * (1 - s * (1 / (1 + (u / s) ^ 2) * (1 / s))) -
    (3 * u ^ 2 * 1) / 150 = transformed u
  have hb : u ^ 2 + shift ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg u) shift_pos).ne'
  have hd : 1 / (1 + (u / s) ^ 2) = shift / (u ^ 2 + shift) := by
    rw [div_pow, sq_s]
    rw [add_comm 1, div_add_one shift_pos.ne', one_div_div]
  rw [show s * (1 / (1 + (u / s) ^ 2) * (1 / s)) = 1 / (1 + (u / s) ^ 2) by
    rw [mul_comm (1 / (1 + (u / s) ^ 2)) (1 / s), ← mul_assoc,
      mul_one_div_cancel s_pos.ne', one_mul]]
  rw [hd]
  unfold transformed
  field_simp [hb]
  ring
theorem continuous_transformed : Continuous transformed := by
  unfold transformed
  have hden : Continuous (fun u : ℝ => u ^ 2 + shift) := (continuous_id.pow 2).add continuous_const
  exact (Continuous.div (continuous_id.mul (continuous_const.sub ((continuous_id.pow 2).div_const 100)))
    hden (fun u => (add_pos_of_nonneg_of_pos (sq_nonneg u) shift_pos).ne')).mul
    (continuous_const.mul continuous_id)
theorem integral_retained :
    (∫ d in 0..length, retained d) = antiderivative (√length) := by
  have hlength : 0 ≤ length := by norm_num [length]
  have hsqrt := Real.sqrt_nonneg length
  have hder (u : ℝ) (_ : u ∈ Ioo (min 0 (√length)) (max 0 (√length))) :
      HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_id' u).fun_pow 2
  have hsign (u : ℝ) (hu : u ∈ Ioo (min 0 (√length)) (max 0 (√length))) : 0 ≤ 2 * u := by
    rw [min_eq_left hsqrt] at hu
    exact mul_nonneg (by norm_num) hu.1.le
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := retained)
    (continuous_id.pow 2).continuousOn hder hsign
  change (∫ u in 0..√length, (retained ∘ fun t : ℝ => t ^ 2) u * (2 * u)) =
    ∫ d in (0 : ℝ) ^ 2..(√length) ^ 2, retained d at hsub
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), Real.sq_sqrt hlength] at hsub
  have hpoint (u : ℝ) (hu : u ∈ uIcc 0 (√length)) :
      (retained ∘ fun t : ℝ => t ^ 2) u * (2 * u) = transformed u := by
    rw [uIcc_of_le hsqrt] at hu
    simp only [Function.comp_apply, retained, transformed, Real.sqrt_sq hu.1]
  calc
    _ = ∫ u in 0..√length, (retained ∘ fun t : ℝ => t ^ 2) u * (2 * u) := hsub.symm
    _ = ∫ u in 0..√length, transformed u := intervalIntegral.integral_congr hpoint
    _ = antiderivative (√length) - antiderivative 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => hasDerivAt_antiderivative u) (continuous_transformed.intervalIntegrable 0 (√length))
    _ = _ := by simp [antiderivative]
theorem farLower_eq_integral :
    ReferenceFarCert.farLower =
      (1 / π) * ∫ d in 0..(292 / 25 : ℝ), √d * (1 - d / 100) / (d + 12 / 5) := by
  change ReferenceFarCert.farLower = (1 / π) * ∫ d in 0..length, retained d
  rw [integral_retained]
  unfold ReferenceFarCert.farLower antiderivative
  have hlength : 0 ≤ length := by norm_num [length]
  have hcube : (√length) ^ 3 = length * √length := by
    rw [pow_succ, Real.sq_sqrt hlength]
  rw [hcube, show √length / s = √(length / shift) from (Real.sqrt_div hlength shift).symm]
  unfold s length shift
  ring
theorem retainedRay_lower {d : ℝ} (hd : 0 ≤ d) :
    1 / (π * (d + 12 / 5)) ≤ ReferenceTail.missingRay (881 / 1000 + d) := by
  let z : ℝ := 881 / 1000 + d
  have hz : 0 < z := by dsimp [z]; positivity
  have hzdom : -ReferenceProfile.contactRadius ≤ z :=
    (neg_nonpos.mpr ReferenceProfile.contactRadius_pos.le).trans hz.le
  have hden : 0 < z + 2 * π := by positivity
  have hfrac : (π ^ 2 + 1) / (z + 2 * π) ≤ 1519 / 1000 := by
    apply (div_le_iff₀ hden).mpr
    have hsq : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 :=
      pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
    dsimp [z]
    norm_num at hsq ⊢
    linarith only [hsq, hd, Real.pi_gt_d6]
  have hsum : z + (π ^ 2 + 1) / (z + 2 * π) ≤ d + 12 / 5 := by
    dsimp [z] at hfrac ⊢
    linarith only [hfrac]
  have hp : 0 < π * (z + (π ^ 2 + 1) / (z + 2 * π)) := by positivity
  exact (one_div_le_one_div_of_le hp (mul_le_mul_of_nonneg_left hsum Real.pi_pos.le)).trans
    (ReferenceTail.missingRay_reciprocal_lower hzdom)
end Krzyz.ReferenceFarIntegral
end Replay_ReferenceFarIntegral
noncomputable section Replay_ReferenceFarWeight
namespace Krzyz.ReferenceFarIntegral
def farWeight (p q d : ℝ) : ℝ := Real.sqrt (d * (1 - q * d)) / (1 - p * d)
def farWeightSlope (p q d : ℝ) : ℝ :=
  (1 + (p - 2 * q) * d) / (2 * Real.sqrt (d * (1 - q * d)) * (1 - p * d) ^ 2)
theorem middleWeight_reflect {ℓ s d : ℝ} (hℓ : 0 < ℓ) (hdℓ : d ≤ ℓ) (hs : 0 ≤ s) :
    MiddleBlock.weight ℓ s (ℓ - d) =
      farWeight (2 * s / (ℓ * (1 + s))) (1 / ℓ) d / (ℓ * (1 + s)) := by
  have hscale : (ℓ * (1 + s) : ℝ) ≠ 0 := mul_ne_zero hℓ.ne' (by positivity)
  have hrad : (ℓ - d) * (1 - (ℓ - d) / ℓ) = d * (1 - (1 / ℓ) * d) := by
    field_simp [hℓ.ne']
    ring
  have hden : ℓ * (1 - s) + 2 * s * (ℓ - d) =
      (1 - (2 * s / (ℓ * (1 + s))) * d) * (ℓ * (1 + s)) := by
    have hmul : (2 * s / (ℓ * (1 + s))) * (ℓ * (1 + s)) = 2 * s :=
      div_mul_cancel₀ _ hscale
    rw [sub_mul, one_mul, mul_right_comm (2 * s / (ℓ * (1 + s))) d (ℓ * (1 + s)), hmul]
    ring
  rw [MiddleBlock.weight, ← Real.sqrt_mul (sub_nonneg.mpr hdℓ), hrad, hden, farWeight, div_div]
theorem restructure_slope (x S b p : ℝ) (hS : S ≠ 0) (hb : b ≠ 0) :
    (x / (2 * S) * b - S * -p) / b ^ 2 = (x * b + 2 * p * S ^ 2) / (2 * S * b ^ 2) := by
  field_simp [hS, hb]
  ring
theorem hasDerivAt_farWeight {p q d : ℝ} (hd : 0 < d) (hq : q * d < 1) (hp : p * d < 1) :
    HasDerivAt (farWeight p q) (farWeightSlope p q d) d := by
  have hq₀ : 0 < 1 - q * d := sub_pos.mpr hq
  have hb : 0 < 1 - p * d := sub_pos.mpr hp
  have hrad : 0 < d * (1 - q * d) := mul_pos hd hq₀
  have hquad : HasDerivAt (fun z : ℝ => z * (1 - q * z)) (1 - 2 * q * d) d :=
    ((hasDerivAt_id' d).fun_mul (((hasDerivAt_id' d).const_mul q).const_sub 1)).congr_deriv (by ring)
  have hlin : HasDerivAt (fun z : ℝ => 1 - p * z) (-p) d := by
    simpa only [mul_one] using (((hasDerivAt_id' d).const_mul p).const_sub 1)
  apply ((hquad.sqrt hrad.ne').fun_div hlin hb.ne').congr_deriv
  let S := Real.sqrt (d * (1 - q * d))
  have hS := Real.sqrt_pos.mpr hrad
  have hnum : (1 - 2 * q * d) * (1 - p * d) + 2 * p * S ^ 2 = 1 + (p - 2 * q) * d := by
    rw [show S ^ 2 = d * (1 - q * d) from Real.sq_sqrt hrad.le]
    ring
  change ((1 - 2 * q * d) / (2 * S) * (1 - p * d) - S * -p) / (1 - p * d) ^ 2 =
    (1 + (p - 2 * q) * d) / (2 * S * (1 - p * d) ^ 2)
  rw [restructure_slope _ _ _ _ hS.ne' hb.ne', hnum]
theorem farWeightSlope_pos {p q d : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hd : 0 < d) (hq : 2 * q * d < 1) : 0 < farWeightSlope p q d := by
  have hqt : 0 ≤ q * d := mul_nonneg (hp.trans hpq) hd.le
  have hpt : p * d ≤ q * d := mul_le_mul_of_nonneg_right hpq hd.le
  have hS : 0 < Real.sqrt (d * (1 - q * d)) := Real.sqrt_pos.mpr
    (mul_pos hd (by linarith only [hq, hqt]))
  unfold farWeightSlope
  apply div_pos _ (mul_pos (mul_pos (by norm_num) hS) (sq_pos_of_ne_zero (by linarith only [hpt, hq, hqt])))
  nlinarith only [hq, mul_nonneg hp hd.le]
theorem farWeightSlope_le_comparison {p q d : ℝ} (hpq : p ≤ q) (hq : q ≤ 1 / 54)
    (hd : 0 < d) (hd₁ : d < 54) :
    farWeightSlope p q d ≤ 1 / (2 * Real.sqrt d * Real.sqrt (1 - d / 54) * (1 - d / 54)) := by
  let a := 1 - q * d
  let b := 1 - p * d
  let c := 1 - d / 54
  have hc : 0 < c := by unfold c; linarith only [hd₁]
  have hca : c ≤ a := by
    unfold c a
    have h := mul_le_mul_of_nonneg_right hq hd.le
    linarith only [h]
  have hab : a ≤ b := by
    unfold a b
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hpq hd.le) 1
  have ha := hc.trans_le hca
  have hb := ha.trans_le hab
  let S := Real.sqrt (d * a)
  have hS : 0 < S := Real.sqrt_pos.mpr (mul_pos hd ha)
  have hDen : 2 * S * a ^ 2 ≤ 2 * S * b ^ 2 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab 2) (by positivity)
  have hnum : 1 + (p - 2 * q) * d ≤ a := by
    unfold a
    nlinarith only [mul_le_mul_of_nonneg_right hpq hd.le]
  have hSa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hSc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hSd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hScaleDen : 2 * Real.sqrt d * Real.sqrt c * c ≤ 2 * Real.sqrt d * Real.sqrt a * a := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hca) (by positivity)) hca hc.le
      (by positivity)
  change (1 + (p - 2 * q) * d) / (2 * S * b ^ 2) ≤
    1 / (2 * Real.sqrt d * Real.sqrt c * c)
  calc
    _ ≤ a / (2 * S * b ^ 2) := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ a / (2 * S * a ^ 2) := div_le_div_of_nonneg_left ha.le (by positivity) hDen
    _ = 1 / (2 * Real.sqrt d * Real.sqrt a * a) := by
      unfold S
      rw [Real.sqrt_mul hd.le]
      field_simp [ha.ne', hSa.ne', hSd.ne']
    _ ≤ _ := one_div_le_one_div_of_le (by positivity : 0 < 2 * Real.sqrt d * Real.sqrt c * c) hScaleDen
end Krzyz.ReferenceFarIntegral
end Replay_ReferenceFarWeight
noncomputable section Replay_ReferenceFarNegative
namespace Krzyz.ReferenceFarIntegral
open Set MeasureTheory ReferenceProfile ReferenceTail
open scoped Real
theorem denominator_pos {p q x : ℝ} (hpq : p ≤ q) (hq : q ≤ 1 / 54)
    (hx : 0 ≤ x) (hx' : x ≤ 14) : 0 < 1 - p * x := by
  have hpx := mul_le_mul_of_nonneg_right (hpq.trans hq) hx
  linarith only [hpx, hx']
theorem retainedWeight_le {p q d x : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 1 / 54) (hd : 0 ≤ d) (hd' : d ≤ 292 / 25) (hdx : d ≤ x)
    (hx : x ≤ 14) : √d * (1 - d / 100) ≤ farWeight p q x := by
  have hx0 := hd.trans hdx
  have hqd := mul_le_mul_of_nonneg_right hq hd
  have hqx := mul_le_mul_of_nonneg_right hq hx0
  have hbound : 0 ≤ 1 - q * (x + d) := by
    rw [mul_add]
    linarith only [hqd, hqx, hd', hx]
  have hrad : d * (1 - d / 54) ≤ x * (1 - q * x) := calc
    _ ≤ d * (1 - q * d) := mul_le_mul_of_nonneg_left (by linarith only [hqd]) hd
    _ ≤ _ := by
      apply sub_nonneg.mp
      rw [show x * (1 - q * x) - d * (1 - q * d) = (x - d) * (1 - q * (x + d)) by ring]
      exact mul_nonneg (sub_nonneg.mpr hdx) hbound
  have hpoly : (1 - d / 100) ^ 2 ≤ 1 - d / 54 := by
    have hsq : d ^ 2 ≤ (292 / 25) * d := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hd' hd
    nlinarith only [hsq, hd]
  have hlin : 0 ≤ 1 - d / 100 := by linarith only [hd']
  have hquadr : 0 ≤ 1 - d / 54 := by linarith only [hd']
  have hsqrt := (Real.le_sqrt hlin hquadr).mpr hpoly
  have hden := denominator_pos hpq hq hx0 hx
  have hden' : 1 - p * x ≤ 1 := sub_le_self _ (mul_nonneg hp hx0)
  calc
    _ ≤ √d * √(1 - d / 54) := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    _ = √(d * (1 - d / 54)) := (Real.sqrt_mul hd _).symm
    _ ≤ √(x * (1 - q * x)) := Real.sqrt_le_sqrt hrad
    _ ≤ farWeight p q x := by
      unfold farWeight
      apply (le_div_iff₀ hden).mpr
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hden' (Real.sqrt_nonneg (x * (1 - q * x)))
theorem farLower_le_integral_missingRay {β p q : ℝ} (hβ : |β| ≤ 881 / 1000)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 54) :
    ReferenceFarCert.farLower ≤
      ∫ w in max β (-contactRadius)..4 * π, missingRay w * farWeight p q (w - β) := by
  let a := max β (-contactRadius)
  let B : ℝ := 881 / 1000
  let L : ℝ := 292 / 25
  let f := fun w : ℝ => missingRay w * farWeight p q (w - β)
  let g := fun d : ℝ => (1 / π) * (√d * (1 - d / 100) / (d + 12 / 5))
  have hβ' := abs_le.mp hβ
  have haB : a ≤ B := max_le hβ'.2
    ((neg_nonpos.mpr contactRadius_pos.le).trans (by norm_num [B]))
  have hBL : B ≤ B + L := by dsimp [L]; linarith
  have hLast : B + L ≤ 4 * π := by dsimp [B, L]; linarith only [Real.pi_gt_d6]
  have haLast := haB.trans (hBL.trans hLast)
  have hdom {w : ℝ} (hw : w ∈ Icc a (4 * π)) :
      0 ≤ w - β ∧ w - β ≤ 14 := by
    refine ⟨sub_nonneg.mpr ((le_max_left β (-contactRadius)).trans hw.1), ?_⟩
    linarith only [hw.2, hβ'.1, Real.pi_lt_d6]
  have hf : ContinuousOn f (Icc a (4 * π)) := by
    have hμ := ReferenceResidual.continuousOn_missingRay.mono
      (fun _ (hw : _ ∈ Icc a (4 * π)) => (le_max_right β (-contactRadius)).trans hw.1)
    unfold f farWeight
    apply hμ.mul
    apply ContinuousOn.div
    · exact (Real.continuous_sqrt.comp
        ((continuous_id.sub continuous_const).mul
          (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))))).continuousOn
    · exact (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    · exact fun w hw => (denominator_pos hpq hq (hdom (w := w) hw).1 (hdom (w := w) hw).2).ne'
  have hi : IntervalIntegrable f volume a (4 * π) := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le haLast]
  have hsubIcc (d : ℝ) (hd : d ∈ Icc 0 L) : B + d ∈ Icc a (4 * π) :=
    ⟨haB.trans (le_add_of_nonneg_right hd.1), (add_le_add_right hd.2 B).trans hLast⟩
  have hi' : IntervalIntegrable (fun d => f (B + d)) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num [L])]
    exact hf.comp ((continuous_const.add continuous_id).continuousOn) hsubIcc
  have hg : IntervalIntegrable g volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num [L])]
    unfold g
    apply ContinuousOn.const_mul
    apply ContinuousOn.div
    · exact (Real.continuous_sqrt.mul
        (continuous_const.sub (continuous_id.div_const 100))).continuousOn
    · exact (continuous_id.add continuous_const).continuousOn
    · exact fun d hd => (add_pos_of_nonneg_of_pos hd.1 (by norm_num : 0 < (12 / 5 : ℝ))).ne'
  have hpoint (d : ℝ) (hd : d ∈ Icc 0 L) : g d ≤ f (B + d) := by
    have h := hdom (hsubIcc d hd)
    have hweight := retainedWeight_le hp hpq hq hd.1 hd.2
      (show d ≤ (B + d) - β by dsimp [B]; linarith only [hβ'.2]) h.2
    have hray := retainedRay_lower hd.1
    have hbase : 0 ≤ √d * (1 - d / 100) :=
      mul_nonneg (Real.sqrt_nonneg _) (by dsimp [L] at hd; linarith only [hd.2])
    have hnonneg : 0 ≤ missingRay (B + d) :=
      tsum_nonneg fun _ => exterior_nonneg _
    calc
      g d = (1 / (π * (d + 12 / 5))) * (√d * (1 - d / 100)) := by
        unfold g
        simp only [div_eq_mul_inv, one_mul, mul_inv_rev]
        ring
      _ ≤ missingRay (B + d) * farWeight p q (B + d - β) :=
        mul_le_mul hray hweight hbase hnonneg
      _ = f (B + d) := rfl
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc a (4 * π))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have h := hdom (Ioc_subset_Icc_self hw)
    have hμ : 0 ≤ missingRay w := tsum_nonneg fun _ => exterior_nonneg _
    exact mul_nonneg hμ (div_nonneg (Real.sqrt_nonneg _) (denominator_pos hpq hq h.1 h.2).le)
  change ReferenceFarCert.farLower ≤ ∫ w in a..4 * π, f w
  calc
    _ = ∫ d in 0..L, g d := by
      rw [farLower_eq_integral]
      exact (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ d in 0..L, f (B + d) :=
      intervalIntegral.integral_mono_on (by norm_num [L]) hg hi' hpoint
    _ = ∫ w in B..B + L, f w := by
      simpa only [add_comm B, zero_add] using
        (intervalIntegral.integral_comp_add_right (f := f) (a := 0) (b := L) B)
    _ ≤ _ := intervalIntegral.integral_mono_interval haB hBL hLast hnonneg hi
end Krzyz.ReferenceFarIntegral
end Replay_ReferenceFarNegative
noncomputable section Replay_ReferencePeriodMean
namespace Krzyz.ReferenceResidual
open Filter MeasureTheory Set ReferenceProfile
open scoped Real Topology
theorem exterior_abs_integrable : Integrable (fun x : ℝ => exterior |x|) := by
  have hAbs : IntegrableOn (fun x : ℝ => exterior |x|) (Ioi 0) := by
    apply exterior_integrableOn_Ioi_zero.congr_fun _ measurableSet_Ioi
    intro x hx
    change exterior x = exterior |x|
    rw [abs_of_nonneg (mem_Ioi.mp hx).le]
  have hNeg : IntegrableOn (fun x : ℝ => exterior |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let e : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [e.integrableOn_map_iff]
    simp only [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hAbs
  simpa only [Iic_union_Ioi, integrableOn_univ] using hNeg.union hAbs
theorem integral_periodic_rays :
    (∫ x in 0..2 * π, ∑' j : ℤ, exterior (rayDistance x j)) = π + 4 := by
  let T := 2 * π
  let s := Ioc (0 : ℝ) T
  let F (x : ℝ) := exterior |x - π|
  let G (j : ℤ) (x : ℝ) := exterior (rayDistance x j)
  have hT : 0 < T := Real.two_pi_pos
  have hF : Integrable F := by
    simpa only [F, sub_eq_add_neg] using exterior_abs_integrable.comp_add_right (-π)
  have hWhole : (∫ x, F x) = π + 4 := calc
    _ = ∫ x : ℝ, exterior |x| := by
      simpa only [F, sub_eq_add_neg] using
        (integral_add_right_eq_self (μ := volume) (fun x : ℝ => exterior |x|) (-π))
    _ = π + 4 := by
      rw [integral_comp_abs, integral_exterior_Ioi_zero, capRadius]
      ring
  let e : ℤ ≃ AddSubgroup.zmultiples T :=
    Equiv.ofInjective (fun j : ℤ => j • T) (zsmul_left_strictMono hT).injective
  letI : Countable (AddSubgroup.zmultiples T) := e.surjective.countable
  letI : VAddInvariantMeasure (AddSubgroup.zmultiples T) ℝ volume :=
    ⟨fun c S _ => measure_preimage_add _ _ _⟩
  have hDomain : IsAddFundamentalDomain (AddSubgroup.zmultiples T) s volume := by
    simpa only [s, zero_add] using isAddFundamentalDomain_Ioc hT 0 (volume : Measure ℝ)
  have hTranslate (j : ℤ) (x : ℝ) : F (e (-j) +ᵥ x) = G j x := by
    unfold F G rayDistance
    have h : ((e (-j) : AddSubgroup.zmultiples T) : ℝ) + x - π = x - (2 * (j : ℝ) + 1) * π := by
      change (-j : ℤ) • T + x - π = x - (2 * (j : ℝ) + 1) * π
      rw [zsmul_eq_mul]
      push_cast
      unfold T
      ring
    change exterior |((e (-j) : AddSubgroup.zmultiples T) : ℝ) + x - π| = _
    rw [h]
  have hTiling : (∫ x, F x) = ∑' j : ℤ, ∫ x in s, G j x := calc
    _ = ∑' g : AddSubgroup.zmultiples T, ∫ x in s, F (g +ᵥ x) := hDomain.integral_eq_tsum'' F hF
    _ = ∑' j : ℤ, ∫ x in s, F (e (-j) +ᵥ x) :=
      (((Equiv.neg ℤ).trans e).tsum_eq _).symm
    _ = _ := tsum_congr fun j => setIntegral_congr_fun measurableSet_Ioc (fun x _ => hTranslate j x)
  have hContin (j : ℤ) : Continuous (G j) :=
    continuous_exterior.comp (continuous_abs.comp (continuous_id.sub continuous_const))
  have hInt (j : ℤ) : IntegrableOn (G j) s :=
    ((hContin j).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hSum : Summable (fun j : ℤ => ∫ x in s, ‖G j x‖) := by
    apply Summable.of_nonneg_of_le (f := fun j => volume.real s * rayMajorant T j)
    · intro j
      exact integral_nonneg fun _ => norm_nonneg _
    · intro j
      have hConst : IntegrableOn (fun _ : ℝ => rayMajorant T j) s :=
        (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      calc
        _ ≤ ∫ _ in s, rayMajorant T j := by
          apply setIntegral_mono_on (hInt j).norm hConst measurableSet_Ioc
          intro x hx
          exact norm_ray_le_rayMajorant (by simpa only [abs_of_nonneg hx.1.le] using hx.2) j
        _ = _ := by rw [setIntegral_const, smul_eq_mul]
    · exact (summable_rayMajorant hT.le).mul_left _
  have hInterchange : (∑' j : ℤ, ∫ x in s, G j x) = ∫ x in s, ∑' j : ℤ, G j x :=
    (hasSum_integral_of_summable_integral_norm hInt hSum).tsum_eq
  rw [intervalIntegral.integral_of_le hT.le]
  exact (hTiling.trans hInterchange).symm.trans hWhole
theorem integral_periodicLoad_zero : (∫ x in 0..2 * π, periodicLoad x) = 0 := by
  have hcontact : IntervalIntegrable (fun x => contact (latticeDistance x)) volume 0 (2 * π) :=
    (continuous_contact.comp continuous_latticeDistance).intervalIntegrable 0 (2 * π)
  have hplus : Continuous (fun x => ∑' j : ℤ, exterior (rayDistance x j)) := by
    have h := continuous_periodicLoad.add (continuous_contact.comp continuous_latticeDistance)
    refine h.congr fun x => ?_
    simp [periodicLoad]
  unfold periodicLoad
  rw [intervalIntegral.integral_sub (hplus.intervalIntegrable 0 (2 * π)) hcontact,
    integral_periodic_rays, integral_periodic_contact, sub_self]
def referencePrimitive (y : ℝ) : ℝ := ∫ x in 0..y, periodicLoad x
theorem hasDerivAt_referencePrimitive (x : ℝ) :
    HasDerivAt referencePrimitive (periodicLoad x) x :=
  (continuous_periodicLoad.integral_hasStrictDerivAt 0 x).hasDerivAt
@[simp] theorem referencePrimitive_zero : referencePrimitive 0 = 0 := by simp [referencePrimitive]
theorem referencePrimitive_periodic : Function.Periodic referencePrimitive (2 * π) := by
  intro x
  unfold referencePrimitive
  rw [periodicLoad_periodic.intervalIntegral_add_eq_add 0 x continuous_periodicLoad.intervalIntegrable,
    zero_add, integral_periodicLoad_zero, add_zero]
theorem referencePrimitive_nat_mul_period (k : ℕ) : referencePrimitive ((k : ℝ) * (2 * π)) = 0 :=
  (referencePrimitive_periodic.nat_mul_eq k).trans referencePrimitive_zero
theorem referencePrimitive_odd : Function.Odd referencePrimitive := by
  intro x
  unfold referencePrimitive
  calc
    _ = -(∫ t in -x..0, periodicLoad t) := intervalIntegral.integral_symm _ _
    _ = -(∫ t in 0..x, periodicLoad (-t)) := by rw [intervalIntegral.integral_comp_neg, neg_zero]
    _ = _ := by
      congr 1
      exact intervalIntegral.integral_congr fun t _ => periodicLoad_even t
theorem referencePrimitive_pi : referencePrimitive π = 0 := by
  have h := referencePrimitive_periodic (-π)
  rw [show -π + 2 * π = π by ring, referencePrimitive_odd] at h
  linarith only [h]
end Krzyz.ReferenceResidual
end Replay_ReferencePeriodMean
noncomputable section Replay_ReferenceMiddle
namespace Krzyz.ReferenceMiddle
open MeasureTheory Set ReferenceResidual
open scoped Real
theorem middle_integral_of_periodic_primitive {m : ℕ} (hm : 9 ≤ m)
    {α β s : ℝ} (hα : |α| ≤ 881 / 1000) (hβ : |β| ≤ 881 / 1000)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (B : ℝ → ℝ)
    (hBder : ∀ z ∈ uIcc (14 * π) (2 * (m : ℝ) * π - 4 * π), HasDerivAt B (periodicLoad z) z)
    (hB₁ : B (14 * π) = 0) (hB₂ : B (2 * (m : ℝ) * π - 4 * π) = 0)
    (hBound : ∀ z ∈ Icc (14 * π) (2 * (m : ℝ) * π - 4 * π), |B z| ≤ 538 / 1000) :
    (∫ z in 14 * π..2 * (m : ℝ) * π - 4 * π,
      spanLoad m z * MiddleBlock.weight (2 * (m : ℝ) * π - α - β) s (z - α)) ≤ 0 := by
  let a := 14 * π
  let b := 2 * (m : ℝ) * π - 4 * π
  let ell := 2 * (m : ℝ) * π - α - β
  let D (z : ℝ) := z - α
  let E (z : ℝ) := ell - D z
  let W (z : ℝ) := MiddleBlock.weight ell s (D z)
  let Q (z : ℝ) := 1 / D z + 1 / E z
  let den (z : ℝ) := ell * (1 - s) + 2 * s * D z
  let W' (z : ℝ) := W z * (1 / (2 * D z) - 1 / (2 * E z) - 2 * s / den z)
  have hmul : (9 : ℝ) * π ≤ (m : ℝ) * π :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) Real.pi_pos.le
  have hab : a ≤ b := by unfold a b; linarith only [hmul]
  have hell : 0 < ell := by
    unfold ell
    linarith only [hmul, (abs_le.mp hα).2, (abs_le.mp hβ).2, Real.pi_gt_d2]
  have hleft (z : ℝ) (hz : z ∈ Icc a b) : 4 * π ≤ z := by
    have h := hz.1
    change 14 * π ≤ z at h
    linarith only [h, Real.pi_pos]
  have hright (z : ℝ) (hz : z ∈ Icc a b) : 4 * π ≤ opposite m z := by
    have h := hz.2
    change z ≤ 2 * (m : ℝ) * π - 4 * π at h
    unfold opposite
    linarith only [h]
  have hE (z : ℝ) : E z = opposite m z - β := by unfold E D ell opposite; ring
  have hDpos (z : ℝ) (hz : z ∈ Icc a b) : 0 < D z := by
    unfold D
    linarith only [hleft z hz, (abs_le.mp hα).2, Real.pi_gt_d2]
  have hEpos (z : ℝ) (hz : z ∈ Icc a b) : 0 < E z := by
    rw [hE]
    linarith only [hright z hz, (abs_le.mp hβ).2, Real.pi_gt_d2]
  have hDlt (z : ℝ) (hz : z ∈ Icc a b) : D z < ell := sub_pos.mp (hEpos z hz)
  have hden (z : ℝ) (hz : z ∈ Icc a b) : 0 < den z := by
    rcases lt_or_eq_of_le hs₀ with hs | hz₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hell.le (sub_nonneg.mpr hs₁))
        (mul_pos (mul_pos (by norm_num) hs) (hDpos z hz))
    · simp only [den, ← hz₀, sub_zero, mul_one, mul_zero, zero_mul, add_zero]
      exact hell
  have hWder (z : ℝ) (hz : z ∈ uIcc a b) : HasDerivAt W (W' z) z := by
    rw [uIcc_of_le hab] at hz
    have hw := MiddleBlock.hasDerivAt_weight (hDpos z hz) (hDlt z hz) hs₀ hs₁
    simpa [W, W', den, E, D, Function.comp_def] using hw.comp z ((hasDerivAt_id' z).sub_const α)
  have hWcont : ContinuousOn W (uIcc a b) := fun z hz => (hWder z hz).continuousAt.continuousWithinAt
  have hDcont : Continuous D := continuous_id.sub continuous_const
  have hEcont : Continuous E := continuous_const.sub hDcont
  have hDenCont : Continuous den := continuous_const.add (hDcont.const_mul _)
  have hDne (z : ℝ) (hz : z ∈ uIcc a b) : D z ≠ 0 :=
    (hDpos z (by simpa only [uIcc_of_le hab] using hz)).ne'
  have hEne (z : ℝ) (hz : z ∈ uIcc a b) : E z ≠ 0 :=
    (hEpos z (by simpa only [uIcc_of_le hab] using hz)).ne'
  have hDenNe (z : ℝ) (hz : z ∈ uIcc a b) : den z ≠ 0 :=
    (hden z (by simpa only [uIcc_of_le hab] using hz)).ne'
  have hQcont : ContinuousOn Q (uIcc a b) :=
    (continuousOn_const.div hDcont.continuousOn hDne).add
      (continuousOn_const.div hEcont.continuousOn hEne)
  have hW'cont : ContinuousOn W' (uIcc a b) := by
    apply hWcont.mul
    apply ContinuousOn.sub
    · apply ContinuousOn.sub
      · exact continuousOn_const.div (hDcont.const_mul 2).continuousOn
          (fun z hz => mul_ne_zero (by norm_num) (hDne z hz))
      · exact continuousOn_const.div (hEcont.const_mul 2).continuousOn
          (fun z hz => mul_ne_zero (by norm_num) (hEne z hz))
    · exact continuousOn_const.div hDenCont.continuousOn hDenNe
  have hW₀ (z : ℝ) (hz : z ∈ Icc a b) : 0 ≤ W z :=
    (MiddleBlock.weight_pos (hDpos z hz) (hDlt z hz) hs₀ hs₁).le
  have hW'slope (z : ℝ) (hz : z ∈ Icc a b) : |W' z| ≤ W z * Q z / 2 := by
    have he := MiddleBlock.abs_deriv_weight_le (hDpos z hz) (hDlt z hz) hs₀ hs₁
    rw [(MiddleBlock.hasDerivAt_weight (hDpos z hz) (hDlt z hz) hs₀ hs₁).deriv] at he
    exact he
  have hprim (z : ℝ) (hz : z ∈ Icc a b) : |B z| ≤ 543 / 1000 :=
    (hBound z hz).trans (by norm_num)
  have hP : ContinuousOn periodicLoad (uIcc a b) := continuous_periodicLoad.continuousOn
  have hAct : ContinuousOn (spanLoad m) (uIcc a b) := by
    apply (continuousOn_spanLoad_active m).mono
    intro z hz
    rw [uIcc_of_le hab] at hz
    have hc : -ReferenceProfile.contactRadius ≤ 4 * π :=
      (neg_nonpos.mpr ReferenceProfile.contactRadius_pos.le).trans (by positivity)
    exact ⟨hc.trans (hleft z hz), hc.trans (hright z hz)⟩
  have hLoad : IntervalIntegrable (fun z => spanLoad m z * W z) volume a b :=
    (hAct.mul hWcont).intervalIntegrable
  have hMid := MiddleBlock.middle_integral_bound (B := B) (P := periodicLoad) (W := W)
    (W' := W') (M := fun z => (7 / 25) * Q z) (Q := Q) hab hBder hWder hP hW'cont
    (hQcont.const_mul _) hQcont hB₁ hB₂ hprim hW₀ hW'slope (fun _ _ => le_rfl)
  have hPositive : 0 ≤ ∫ z in a..b, W z * Q z := by
    apply intervalIntegral.integral_nonneg hab
    intro z hz
    exact mul_nonneg (hW₀ z hz) (add_nonneg (one_div_nonneg.mpr (hDpos z hz).le)
      (one_div_nonneg.mpr (hEpos z hz).le))
  have hCompare : (∫ z in a..b, spanLoad m z * W z) ≤
      ∫ z in a..b, (periodicLoad z - (7 / 25) * Q z) * W z := by
    apply intervalIntegral.integral_mono_on hab hLoad
      ((hP.sub (hQcont.const_mul _)).mul hWcont).intervalIntegrable
    intro z hz
    have h := middle_pointwise_control (hleft z hz) (hright z hz) (abs_le.mp hα).2 (abs_le.mp hβ).2
    rw [← hE z] at h
    exact mul_le_mul_of_nonneg_right h (hW₀ z hz)
  exact hCompare.trans (hMid.trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hPositive))
theorem middle_integral_of_primitive_bound {m : ℕ} (hm : 9 ≤ m)
    {α β s : ℝ} (hα : |α| ≤ 881 / 1000) (hβ : |β| ≤ 881 / 1000) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hBound : ∀ z : ℝ, |referencePrimitive z| ≤ 538 / 1000) :
    (∫ z in 14 * π..2 * (m : ℝ) * π - 4 * π,
      spanLoad m z * MiddleBlock.weight (2 * (m : ℝ) * π - α - β) s (z - α)) ≤ 0 := by
  have hLeft : referencePrimitive (14 * π) = 0 := by
    rw [show 14 * π = (7 : ℝ) * (2 * π) by ring]
    exact referencePrimitive_nat_mul_period 7
  have hRight : referencePrimitive (2 * (m : ℝ) * π - 4 * π) = 0 := by
    have hcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub (by omega)
    rw [show 2 * (m : ℝ) * π - 4 * π = ((m - 2 : ℕ) : ℝ) * (2 * π) by rw [hcast]; ring]
    exact referencePrimitive_nat_mul_period (m - 2)
  exact middle_integral_of_periodic_primitive hm hα hβ hs₀ hs₁ referencePrimitive
    (fun z _ => hasDerivAt_referencePrimitive z) hLeft hRight (fun z _ => hBound z)
end Krzyz.ReferenceMiddle
end Replay_ReferenceMiddle
noncomputable section Replay_ReferenceProfileConvex
namespace Krzyz.ReferenceProfile
open Filter Set ReferencePrimitives
open scoped Topology
def distanceSlope (p : ℝ) : ℝ := (p ^ 2 - 1) / (p ^ 2 * (1 + p ^ 2))
theorem hasStrictDerivAt_exteriorDistance {p : ℝ} (hp : p ≠ 0) :
    HasStrictDerivAt exteriorDistance (distanceSlope p) p := by
  have h : HasStrictDerivAt exteriorDistance (-(p ^ 2)⁻¹ + 2 * (1 / (1 + p ^ 2))) p :=
    (hasStrictDerivAt_inv hp).fun_add ((Real.hasStrictDerivAt_arctan p).const_mul 2)
  have he := h.hasDerivAt.unique (hasDerivAt_exteriorDistance hp)
  rw [he] at h
  exact h
theorem exteriorParameter_lt_one {d : ℝ} (hd : capRadius < d) : exteriorParameter d < 1 := by
  apply lt_of_le_of_ne (exteriorParameter_mem d).2
  intro he
  have hn := exteriorParameter_eq_distance hd.le
  rw [he, exteriorDistance_one] at hn
  exact (ne_of_lt hd) hn
theorem hasDerivAt_exteriorParameter {d : ℝ} (hd : capRadius < d) :
    HasDerivAt exteriorParameter (distanceSlope (exteriorParameter d))⁻¹ d := by
  let p := exteriorParameter d
  have hp₀ : 0 < p := (exteriorParameter_mem d).1
  have hp₁ : p < 1 := exteriorParameter_lt_one hd
  have hSlope : distanceSlope p < 0 := by
    unfold distanceSlope
    exact div_neg_of_neg_of_pos (sub_neg.mpr (pow_lt_one₀ hp₀.le hp₁ (by decide : 2 ≠ 0)))
      (mul_pos (pow_pos hp₀ 2) (by positivity))
  have hInv : ∀ᶠ x in 𝓝 p, exteriorParameter (exteriorDistance x) = x := by
    filter_upwards [Ioo_mem_nhds hp₀ hp₁] with x hx
    exact exteriorParameter_leftInverse ⟨hx.1, hx.2.le⟩
  have h := (hasStrictDerivAt_exteriorDistance hp₀.ne').to_local_left_inverse hSlope.ne hInv
  rw [show exteriorDistance p = d from exteriorParameter_eq_distance hd.le] at h
  exact h.hasDerivAt
theorem hasDerivAt_exteriorKernel (p : ℝ) :
    HasDerivAt (fun u : ℝ => 2 * u ^ 2 / (1 + u ^ 2)) (4 * p / (1 + p ^ 2) ^ 2) p := by
  have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * p) p := by
    simpa using (hasDerivAt_id' p).fun_pow 2
  have hne : 1 + p ^ 2 ≠ 0 := by positivity
  apply ((hp.const_mul 2).fun_div (hp.const_add 1) hne).congr_deriv
  field_simp [hne]
  ring
theorem hasDerivAt_exterior {d : ℝ} (hd : capRadius < d) :
    HasDerivAt exterior (-(4 * exteriorParameter d ^ 3 / (1 - exteriorParameter d ^ 4))) d := by
  let p := exteriorParameter d
  have h := (hasDerivAt_exteriorKernel p).comp d (hasDerivAt_exteriorParameter hd)
  apply h.congr_deriv
  have hp₀ : 0 < p := (exteriorParameter_mem d).1
  have hp₁ : p < 1 := exteriorParameter_lt_one hd
  have hp₂ := pow_lt_one₀ hp₀.le hp₁ (by decide : 2 ≠ 0)
  have hp₄ := pow_lt_one₀ hp₀.le hp₁ (by decide : 4 ≠ 0)
  have h₁ : 1 + p ^ 2 ≠ 0 := by positivity
  have h₂ : p ^ 2 - 1 ≠ 0 := (sub_neg.mpr hp₂).ne
  have h₄ : 1 - p ^ 4 ≠ 0 := (sub_pos.mpr hp₄).ne'
  change (4 * p / (1 + p ^ 2) ^ 2) * (distanceSlope p)⁻¹ = -(4 * p ^ 3 / (1 - p ^ 4))
  unfold distanceSlope
  field_simp [hp₀.ne', h₁, h₂, h₄]
  ring
theorem convexOn_exterior : ConvexOn ℝ (Ici capRadius) exterior := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ici capRadius) continuous_exterior.continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_exterior hx).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ici] at hx hy
    rw [(hasDerivAt_exterior hx).deriv, (hasDerivAt_exterior hy).deriv]
    apply neg_le_neg
    have hp₀ := (exteriorParameter_mem x).1
    have hq₀ := (exteriorParameter_mem y).1
    have hp₁ := exteriorParameter_lt_one hx
    have hq₁ := exteriorParameter_lt_one hy
    have hqp := exteriorParameter_antitone hxy
    have hdp := sub_pos.mpr (pow_lt_one₀ hp₀.le hp₁ (by decide : 4 ≠ 0))
    have hdq := sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by decide : 4 ≠ 0))
    apply (div_le_div_iff₀ hdq hdp).mpr
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₀.le hqp 3) (by norm_num))
      (sub_le_sub_left (pow_le_pow_left₀ hq₀.le hqp 4) _) hdp.le (by positivity)
end Krzyz.ReferenceProfile
end Replay_ReferenceProfileConvex
noncomputable section Replay_ReferencePrimitiveBound
namespace Krzyz.ReferenceResidual
open MeasureTheory Set ReferenceProfile ReferencePrimitives ReferenceTail RayTail
open scoped Real
def rayCenter (j : ℕ) : ℝ := (2 * (j : ℝ) + 1) * π
def rayPair (c x : ℝ) : ℝ := exterior (c - x) + exterior (c + x)
theorem pi_le_rayCenter (j : ℕ) : π ≤ rayCenter j := by
  unfold rayCenter
  nlinarith only [mul_nonneg (Nat.cast_nonneg j : 0 ≤ (j : ℝ)) Real.pi_pos.le]
theorem contactRadius_le_pi : contactRadius ≤ π := by
  unfold contactRadius
  linarith only [Real.pi_pos]
theorem capRadius_le_pi_sub {x : ℝ} (hx : x ≤ contactRadius) : capRadius ≤ π - x := by
  unfold capRadius contactRadius at *
  linarith only [hx]
theorem rayPair_mono {c x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hc : capRadius ≤ c - y) : rayPair c x ≤ rayPair c y := by
  rcases le_or_gt y 0 with hy | hy
  · have e : x = y := le_antisymm hxy (hy.trans hx)
    rw [e]
  · let a : ℝ := (y + x) / (2 * y)
    let b : ℝ := (y - x) / (2 * y)
    have ha : 0 ≤ a := div_nonneg (add_nonneg hy.le hx) (by positivity)
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxy) (by positivity)
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp [hy.ne']
      ring
    have hba : b + a = 1 := (add_comm _ _).trans hab
    have hu : capRadius ≤ c + y := by linarith only [hc, hy]
    have hleft : a * (c - y) + b * (c + y) = c - x := by
      dsimp [a, b]
      field_simp [hy.ne']
      ring
    have hright : b * (c - y) + a * (c + y) = c + x := by
      dsimp [a, b]
      field_simp [hy.ne']
      ring
    have h₁ := convexOn_exterior.2 hc hu ha hb hab
    have h₂ := convexOn_exterior.2 hc hu hb ha hba
    simp only [smul_eq_mul, hleft, hright] at h₁ h₂
    calc
      rayPair c x ≤ (a * exterior (c - y) + b * exterior (c + y)) +
          (b * exterior (c - y) + a * exterior (c + y)) := add_le_add h₁ h₂
      _ = (a + b) * rayPair c y := by unfold rayPair; ring
      _ = rayPair c y := by rw [hab, one_mul]
theorem rayDistance_pair_pos {x : ℝ} (hx : x ≤ contactRadius) (j : ℕ) :
    rayDistance x (j : ℤ) = rayCenter j - x := by
  have he : 0 ≤ rayCenter j - x := sub_nonneg.mpr
    (hx.trans (contactRadius_le_pi.trans (pi_le_rayCenter j)))
  change |x - (2 * ((j : ℤ) : ℝ) + 1) * π| = rayCenter j - x
  rw [Int.cast_natCast]
  change |x - rayCenter j| = rayCenter j - x
  exact (abs_sub_comm x _).trans (abs_of_nonneg he)
theorem rayDistance_pair_neg {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    rayDistance x (-((j : ℤ) + 1)) = rayCenter j + x := by
  have hbase := (neg_nonpos.mpr contactRadius_pos.le).trans hx
  rw [rayDistance_neg hbase j]
  unfold location rayCenter
  ring
theorem pairedRays {x : ℝ} (hx : x ∈ Icc 0 contactRadius) :
    Summable (fun j : ℕ => rayPair (rayCenter j) x) ∧
    (∑' j : ℤ, exterior (rayDistance x j)) = ∑' j : ℕ, rayPair (rayCenter j) x := by
  let f : ℤ → ℝ := fun j => exterior (rayDistance x j)
  let pos : ℕ → ℝ := fun j => f (j : ℤ)
  let neg : ℕ → ℝ := fun j => f (-((j : ℤ) + 1))
  have hi : Function.Injective (fun j : ℕ => (j : ℤ)) := fun _ _ h => Int.ofNat_inj.mp h
  have hp : Summable pos := (summable_periodic_exterior x).comp_injective hi
  have hxbase := (neg_nonpos.mpr contactRadius_pos.le).trans hx.1
  have hn : Summable neg := by
    apply (missingRay_summable hxbase).congr
    intro j
    change exterior (location (x + π) (2 * π) j) = exterior (rayDistance x (-((j : ℤ) + 1)))
    rw [rayDistance_neg hxbase j]
  have hpair (j : ℕ) : pos j + neg j = rayPair (rayCenter j) x := by
    change exterior (rayDistance x (j : ℤ)) + exterior (rayDistance x (-((j : ℤ) + 1))) =
      exterior (rayCenter j - x) + exterior (rayCenter j + x)
    rw [rayDistance_pair_pos hx.2 j, rayDistance_pair_neg hx.1 j]
  refine ⟨(hp.add hn).congr hpair, ?_⟩
  change (∑' j : ℤ, f j) = _
  calc
    _ = (∑' j, pos j) + (∑' j, neg j) := tsum_of_nat_of_neg_add_one (f := f) hp hn
    _ = ∑' j, (pos j + neg j) := (hp.tsum_add hn).symm
    _ = ∑' j, rayPair (rayCenter j) x := tsum_congr hpair
theorem periodicLoad_eq_rayPairs {x : ℝ} (hx : x ∈ Icc 0 contactRadius) :
    periodicLoad x = (∑' j : ℕ, rayPair (rayCenter j) x) - contact x := by
  rw [periodicLoad, (pairedRays hx).2,
    latticeDistance_eq_self_of_nonneg_of_le_pi hx.1 (hx.2.trans contactRadius_le_pi)]
theorem monotoneOn_periodicLoad_core : MonotoneOn periodicLoad (Icc 0 contactRadius) := by
  intro x hx y hy hxy
  rw [periodicLoad_eq_rayPairs hx, periodicLoad_eq_rayPairs hy]
  apply sub_le_sub _ (contact_antitone hxy)
  apply (pairedRays hx).1.tsum_le_tsum _ (pairedRays hy).1
  intro j
  exact rayPair_mono hx.1 hxy (by linarith only [capRadius_le_pi_sub hy.2, pi_le_rayCenter j])
theorem periodicLoad_nonneg_outer {x : ℝ} (hx : x ∈ Icc contactRadius π) :
    0 ≤ periodicLoad x := by
  have hx₀ := contactRadius_pos.le.trans hx.1
  have hj₀ : exterior (rayDistance x 0) = 1 := by
    have hd : rayDistance x 0 = π - x := by
      simp [rayDistance, abs_sub_comm x π, abs_of_nonneg (sub_nonneg.mpr hx.2)]
    rw [hd]
    apply exterior_eq_one_of_le_capRadius
    unfold contactRadius at hx
    unfold capRadius
    linarith only [hx.1]
  have hsum : Summable (fun j : ℤ => exterior (rayDistance x j)) := by
    apply Summable.of_nonneg_of_le (f := rayMajorant π)
      (fun j => exterior_nonneg _) _ (summable_rayMajorant Real.pi_pos.le)
    intro j
    simpa only [Real.norm_of_nonneg (exterior_nonneg _)] using
      norm_ray_le_rayMajorant (by simpa only [abs_of_nonneg hx₀] using hx.2) j
  rw [periodicLoad, latticeDistance_eq_self_of_nonneg_of_le_pi hx₀ hx.2,
    contact_eq_one_of_contactRadius_le hx.1]
  exact sub_nonneg.mpr (hj₀ ▸ hsum.le_tsum 0 (fun j _ => exterior_nonneg _))
theorem monotoneOn_referencePrimitive_outer :
    MonotoneOn referencePrimitive (Icc contactRadius π) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ => (hasDerivAt_referencePrimitive x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_referencePrimitive x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(hasDerivAt_referencePrimitive x).deriv]
  exact periodicLoad_nonneg_outer (interior_subset hx)
theorem convexOn_referencePrimitive_core : ConvexOn ℝ (Icc 0 contactRadius) referencePrimitive := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (fun x _ => (hasDerivAt_referencePrimitive x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_referencePrimitive x).differentiableAt.differentiableWithinAt)
  intro x hx y hy hxy
  rw [(hasDerivAt_referencePrimitive x).deriv, (hasDerivAt_referencePrimitive y).deriv]
  exact monotoneOn_periodicLoad_core (interior_subset hx) (interior_subset hy) hxy
theorem referencePrimitive_nonpos_of_mem_halfPeriod {x : ℝ} (hx : x ∈ Icc 0 π) :
    referencePrimitive x ≤ 0 := by
  have hπ : π ∈ Icc contactRadius π := ⟨contactRadius_le_pi, le_rfl⟩
  rcases le_or_gt contactRadius x with hcx | hxc
  · exact (monotoneOn_referencePrimitive_outer ⟨hcx, hx.2⟩ hπ hx.2).trans_eq referencePrimitive_pi
  · have hC : referencePrimitive contactRadius ≤ 0 :=
      (monotoneOn_referencePrimitive_outer ⟨le_rfl, contactRadius_le_pi⟩ hπ
        contactRadius_le_pi).trans_eq referencePrimitive_pi
    have h := convexOn_referencePrimitive_core.le_on_segment
      (x := 0) (y := contactRadius) ⟨le_rfl, contactRadius_pos.le⟩
      ⟨contactRadius_pos.le, le_rfl⟩ (z := x)
    rw [segment_eq_Icc contactRadius_pos.le] at h
    exact (h ⟨hx.1, hxc.le⟩).trans (max_le referencePrimitive_zero.le hC)
theorem split_missingRay_at_two_pi :
    missingRay (2 * π) = exterior (3 * π) + missingRay (4 * π) := by
  have hd : -contactRadius ≤ 2 * π :=
    (neg_nonpos.mpr contactRadius_pos.le).trans Real.two_pi_pos.le
  have h := (missingRay_summable hd).sum_add_tsum_nat_add 1
  have h0 : location (2 * π + π) (2 * π) 0 = 3 * π := by unfold location; push_cast; ring
  have hs (j : ℕ) : location (2 * π + π) (2 * π) (j + 1) = location (4 * π + π) (2 * π) j := by
    unfold location
    push_cast
    ring
  simpa only [missingRay, Finset.sum_range_one, h0, hs] using h.symm
theorem missingRay_two_pi_lower : (9 / 100 : ℝ) < 2 * missingRay (2 * π) := by
  have h3 : capRadius ≤ 3 * π := by unfold capRadius; linarith only [Real.pi_gt_three]
  have h4 : -contactRadius ≤ 4 * π :=
    (neg_nonpos.mpr contactRadius_pos.le).trans (by positivity)
  have hπ2 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide : 2 ≠ 0)
  have hFirst : (44 / 1000 : ℝ) < 4 / (9 * π ^ 2 + 1) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [hπ2]
  have hTail : (48 / 1000 : ℝ) < 12 / (25 * π ^ 2 + 1) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [hπ2]
  have hL := (exterior_rational_bounds h3).1
  have hR := missingRay_lower h4
  have hLE : 4 / (9 * π ^ 2 + 1) ≤ 2 * exterior (3 * π) := by
    rw [show 9 * π ^ 2 + 1 = (3 * π) ^ 2 + 1 by ring, show (4 : ℝ) = 2 * 2 by norm_num, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hL (by norm_num)
  have hRE : 12 / (25 * π ^ 2 + 1) ≤ 2 * missingRay (4 * π) := by
    have he : (4 * π + 2 * π) / (π * ((4 * π + π) ^ 2 + 1)) = 6 / (25 * π ^ 2 + 1) := by
      have hd : (25 * π ^ 2 + 1 : ℝ) ≠ 0 := by positivity
      rw [show 4 * π + π = 5 * π by ring, show (5 * π) ^ 2 + 1 = 25 * π ^ 2 + 1 by ring]
      field_simp [hd, Real.pi_pos.ne']
      ring
    rw [he] at hR
    rw [show (12 : ℝ) = 2 * 6 by norm_num, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hR (by norm_num)
  rw [split_missingRay_at_two_pi]
  linarith only [hFirst, hTail, hLE, hRE]
theorem sum_rayPairs_tail_zero :
    (∑' j : ℕ, rayPair (rayCenter (j + 1)) 0) = 2 * missingRay (2 * π) := by
  unfold missingRay
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  have he : rayCenter (j + 1) = location (2 * π + π) (2 * π) j := by
    unfold rayCenter location
    push_cast
    ring
  rw [rayPair, he, sub_zero, add_zero]
  exact (two_mul _).symm
def tangentDensity (x : ℝ) : ℝ := rayPair π x - contact x + 9 / 100
def tangentPrimitive (x : ℝ) : ℝ := ∫ d in 0..x, tangentDensity d
theorem continuous_tangentDensity : Continuous tangentDensity := by
  unfold tangentDensity rayPair
  exact (((continuous_exterior.comp (continuous_const.sub continuous_id)).add
    (continuous_exterior.comp (continuous_const.add continuous_id))).sub continuous_contact).add
      continuous_const
theorem monotoneOn_tangentDensity : MonotoneOn tangentDensity (Icc 0 contactRadius) := by
  intro x hx y hy hxy
  unfold tangentDensity
  exact add_le_add (sub_le_sub (rayPair_mono hx.1 hxy (capRadius_le_pi_sub hy.2))
    (contact_antitone hxy)) le_rfl
theorem tangentDensity_le_periodicLoad {x : ℝ} (hx : x ∈ Icc 0 contactRadius) :
    tangentDensity x ≤ periodicLoad x := by
  rw [periodicLoad_eq_rayPairs hx]
  have h0 : (0 : ℝ) ∈ Icc 0 contactRadius := ⟨le_rfl, contactRadius_pos.le⟩
  have hSX := (pairedRays hx).1
  have hS0 := (pairedRays h0).1
  have hXtail := (summable_nat_add_iff (f := fun j : ℕ => rayPair (rayCenter j) x) 1).mpr hSX
  have h0tail := (summable_nat_add_iff (f := fun j : ℕ => rayPair (rayCenter j) 0) 1).mpr hS0
  have hTails := h0tail.tsum_le_tsum (fun j => rayPair_mono le_rfl hx.1
    (by linarith only [capRadius_le_pi_sub hx.2, pi_le_rayCenter (j + 1)])) hXtail
  have hSplit := hSX.sum_add_tsum_nat_add 1
  have hCenterZero : rayCenter 0 = π := by simp [rayCenter]
  simp only [Finset.sum_range_one, hCenterZero] at hSplit
  rw [sum_rayPairs_tail_zero] at hTails
  have hLower := missingRay_two_pi_lower
  unfold tangentDensity
  linarith only [hSplit, hTails, hLower]
theorem tangentPrimitive_le_referencePrimitive {x : ℝ} (hx : x ∈ Icc 0 contactRadius) :
    tangentPrimitive x ≤ referencePrimitive x := by
  exact intervalIntegral.integral_mono_on hx.1 (continuous_tangentDensity.intervalIntegrable _ _)
    (continuous_periodicLoad.intervalIntegrable _ _) (fun y hy =>
      tangentDensity_le_periodicLoad ⟨hy.1, hy.2.trans hx.2⟩)
theorem integral_exterior_of_le {a b : ℝ} (ha : capRadius ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, exterior x) = primitiveParameter (exteriorParameter a) -
      primitiveParameter (exteriorParameter b) := by
  have h := integral_exterior (exteriorParameter_mem b).1 (exteriorParameter_antitone hab)
    (exteriorParameter_mem a).2
  rw [exteriorParameter_eq_distance ha, exteriorParameter_eq_distance (ha.trans hab)] at h
  exact h
theorem tangentPrimitive_eq_parameters {x : ℝ} (hx : x ∈ Icc 0 contactRadius) :
    tangentPrimitive x = -primitiveParameter (contactParameter x) +
      primitiveParameter (exteriorParameter (π - x)) - primitiveParameter (exteriorParameter (π + x)) +
      9 / 100 * x := by
  have hc := integral_contact (p := 0) (q := contactParameter x) le_rfl
    (contactParameter_mem x).1 (contactParameter_mem x).2
  rw [contactDistance_zero, contactParameter_eq_distance hx] at hc
  have hc₀ : primitiveParameter 0 = 0 := by norm_num [primitiveParameter]
  rw [hc₀, sub_zero] at hc
  have hL : (∫ t in 0..x, exterior (π - t)) =
      primitiveParameter (exteriorParameter (π - x)) - primitiveParameter (exteriorParameter π) := by
    rw [intervalIntegral.integral_comp_sub_left, sub_zero]
    exact integral_exterior_of_le (capRadius_le_pi_sub hx.2) (sub_le_self _ hx.1)
  have hR : (∫ t in 0..x, exterior (π + t)) =
      primitiveParameter (exteriorParameter π) - primitiveParameter (exteriorParameter (π + x)) := by
    rw [intervalIntegral.integral_comp_add_left, add_zero]
    exact integral_exterior_of_le ((capRadius_le_pi_sub hx.2).trans (sub_le_self _ hx.1)) (le_add_of_nonneg_right hx.1)
  have he₁ : IntervalIntegrable (fun t : ℝ => exterior (π - t)) volume 0 x :=
    (continuous_exterior.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have he₂ : IntervalIntegrable (fun t : ℝ => exterior (π + t)) volume 0 x :=
    (continuous_exterior.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hec := continuous_contact.intervalIntegrable (μ := volume) 0 x
  unfold tangentPrimitive tangentDensity rayPair
  rw [intervalIntegral.integral_add ((he₁.add he₂).sub hec) intervalIntegrable_const,
    intervalIntegral.integral_sub (he₁.add he₂) hec, intervalIntegral.integral_add he₁ he₂,
    hL, hR, hc, intervalIntegral.integral_const, smul_eq_mul]
  ring
theorem tangentPrimitive_tangent {x c : ℝ} (hx : x ∈ Icc 0 contactRadius)
    (hc : c ∈ Icc 0 contactRadius) :
    tangentPrimitive c + (x - c) * tangentDensity c ≤ tangentPrimitive x := by
  have hInc := intervalIntegral.integral_add_adjacent_intervals
    (continuous_tangentDensity.intervalIntegrable (μ := volume) 0 c)
    (continuous_tangentDensity.intervalIntegrable (μ := volume) c x)
  change tangentPrimitive c + (∫ z in c..x, tangentDensity z) = tangentPrimitive x at hInc
  rcases le_or_gt c x with hcx | hxc
  · have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ : ℝ => tangentDensity c)
      hcx intervalIntegrable_const (continuous_tangentDensity.intervalIntegrable _ _)
      (fun z hz => monotoneOn_tangentDensity hc ⟨hc.1.trans hz.1, hz.2.trans hx.2⟩ hz.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith only [h, hInc]
  · have h := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ : ℝ => tangentDensity c)
      hxc.le (continuous_tangentDensity.intervalIntegrable _ _) intervalIntegrable_const
      (fun z hz => monotoneOn_tangentDensity ⟨hx.1.trans hz.1, hz.2.trans hc.2⟩ hc hz.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    rw [intervalIntegral.integral_symm c x] at h
    linarith only [h, hInc]
theorem referencePrimitive_bound_of_tangent
    (hValue : -(537 / 1000 : ℝ) < -primitiveParameter (contactParameter (14 / 25)) +
      primitiveParameter (exteriorParameter (π - 14 / 25)) -
      primitiveParameter (exteriorParameter (π + 14 / 25)) + (9 / 100) * (14 / 25))
    (hSlope : -contact (14 / 25) + exterior (π - 14 / 25) + exterior (π + 14 / 25) + 9 / 100 ∈
      Ioo (-1 / 50) 0) (x : ℝ) : |referencePrimitive x| < 538 / 1000 := by
  let w : ℝ := 14 / 25
  have hw : w ∈ Icc 0 contactRadius := by
    refine ⟨by norm_num [w], ?_⟩
    unfold w contactRadius
    linarith only [Real.pi_gt_d4]
  have hwidth : contactRadius - w < 11 / 1000 := by
    unfold w contactRadius
    linarith only [Real.pi_lt_d4]
  have hVal : -(537 / 1000 : ℝ) < tangentPrimitive w := by
    rw [tangentPrimitive_eq_parameters hw]
    exact hValue
  have hSlope' : tangentDensity w ∈ Ioo (-1 / 50) 0 := by
    have he : tangentDensity w = -contact w + exterior (π - w) + exterior (π + w) + 9 / 100 := by
      unfold tangentDensity rayPair
      ring
    rw [he]
    exact hSlope
  have hCore (y : ℝ) (hy : y ∈ Icc 0 contactRadius) : -(538 / 1000 : ℝ) < referencePrimitive y := by
    have hTan := (tangentPrimitive_tangent hy hw).trans (tangentPrimitive_le_referencePrimitive hy)
    rcases le_or_gt y w with hyw | hwy
    · have hp := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hyw) hSlope'.2.le
      linarith only [hVal, hp, hTan]
    · have hb : y - w ≤ 11 / 1000 := by linarith only [hy.2, hwidth]
      have hScaled : (y - w) * (-(1 / 50 : ℝ)) ≤ (y - w) * tangentDensity w :=
        mul_le_mul_of_nonneg_left (by simpa only [neg_div] using hSlope'.1.le) (sub_nonneg.mpr hwy.le)
      have hp := (mul_le_mul_of_nonpos_right hb (by norm_num : -(1 / 50 : ℝ) ≤ 0)).trans hScaled
      calc
        -(538 / 1000 : ℝ) < -(537 / 1000 : ℝ) + (11 / 1000) * (-(1 / 50 : ℝ)) := by norm_num
        _ < tangentPrimitive w + (y - w) * tangentDensity w := add_lt_add_of_lt_of_le hVal hp
        _ ≤ referencePrimitive y := hTan
  have hHalf (y : ℝ) (hy : y ∈ Icc 0 π) : |referencePrimitive y| < 538 / 1000 := by
    rw [abs_of_nonpos (referencePrimitive_nonpos_of_mem_halfPeriod hy)]
    apply neg_lt.mpr
    rcases le_or_gt y contactRadius with hyc | hcy
    · exact hCore y ⟨hy.1, hyc⟩
    · exact (hCore contactRadius ⟨contactRadius_pos.le, le_rfl⟩).trans_le
        (monotoneOn_referencePrimitive_outer ⟨le_rfl, contactRadius_le_pi⟩ ⟨hcy.le, hy.2⟩ hcy.le)
  let T : ℝ := 2 * π
  let y : ℝ := Int.fract (x / T) * T
  have hy : y ∈ Ico 0 T := Int.fract_div_mul_self_mem_Ico T x Real.two_pi_pos
  have he : y + ⌊x / T⌋ • T = x := Int.fract_div_mul_self_add_zsmul_eq T x Real.two_pi_pos.ne'
  have hsame : referencePrimitive x = referencePrimitive y := by
    rw [eq_sub_of_add_eq he]
    exact (Function.Periodic.sub_zsmul_eq referencePrimitive_periodic _ (x := x)).symm
  rw [hsame]
  rcases le_or_gt y π with hyπ | hπy
  · exact hHalf y ⟨hy.1, hyπ⟩
  · have hy' : T - y ∈ Icc 0 π := by
      refine ⟨sub_nonneg.mpr hy.2.le, ?_⟩
      unfold T
      linarith only [hπy]
    have hreflect : referencePrimitive (T - y) = -referencePrimitive y := by
      rw [show T - y = -y + 2 * π by unfold T; ring,
        referencePrimitive_periodic, referencePrimitive_odd]
    simpa only [hreflect, abs_neg] using hHalf (T - y) hy'
end Krzyz.ReferenceResidual
end Replay_ReferencePrimitiveBound
noncomputable section Replay_ReferenceMiddleCertified
namespace Krzyz.ReferenceMiddle
open Krzyz.ReferenceResidual
open scoped Real
theorem referencePrimitive_bound (z : ℝ) : |referencePrimitive z| < 538 / 1000 :=
  referencePrimitive_bound_of_tangent ReferenceTangentCert.value_gt ReferenceTangentCert.slope_bounds z
end Krzyz.ReferenceMiddle
end Replay_ReferenceMiddleCertified
noncomputable section Replay_ReferenceFarEnvelope
namespace Krzyz.ReferenceResidual
open Set ReferenceProfile
open scoped Real
def farPairCenter (j : ℕ) : ℝ := 2 * ((j : ℝ) + 1) * π
theorem two_pi_le_farPairCenter (j : ℕ) : 2 * π ≤ farPairCenter j := by
  unfold farPairCenter
  nlinarith only [mul_nonneg (Nat.cast_nonneg j : 0 ≤ (j : ℝ)) Real.pi_pos.le]
theorem farPairDistance_pos {v : ℝ} (hv : 0 ≤ v) (j : ℕ) :
    rayDistance (π - v) (((j + 1 : ℕ) : ℤ)) = farPairCenter j + v := by
  have he : π - v - (2 * (((j + 1 : ℕ) : ℤ) : ℝ) + 1) * π = -(farPairCenter j + v) := by
    unfold farPairCenter
    push_cast
    ring
  have hc := Real.two_pi_pos.le.trans (two_pi_le_farPairCenter j)
  rw [rayDistance, he, abs_neg, abs_of_nonneg (add_nonneg hc hv)]
theorem farPairDistance_neg {v : ℝ} (hv : v ≤ capRadius) (j : ℕ) :
    rayDistance (π - v) (-((j : ℤ) + 1)) = farPairCenter j - v := by
  have he : π - v - (2 * ((-((j : ℤ) + 1) : ℤ) : ℝ) + 1) * π = farPairCenter j - v := by
    unfold farPairCenter
    push_cast
    ring
  have hc : 0 ≤ farPairCenter j - v := by
    have hp : capRadius ≤ 2 * π := by unfold capRadius; linarith only [Real.pi_gt_three]
    exact sub_nonneg.mpr (hv.trans (hp.trans (two_pi_le_farPairCenter j)))
  rw [rayDistance, he, abs_of_nonneg hc]
theorem periodicLoad_eq_farPairs {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ capRadius) :
    Summable (fun j : ℕ => rayPair (farPairCenter j) v) ∧
    periodicLoad (π - v) = ∑' j : ℕ, rayPair (farPairCenter j) v := by
  let f : ℤ → ℝ := fun j => exterior (rayDistance (π - v) j)
  let pos : ℕ → ℝ := fun j => f (j : ℤ)
  let neg : ℕ → ℝ := fun j => f (-((j : ℤ) + 1))
  have hipos : Function.Injective (fun j : ℕ => (j : ℤ)) := fun _ _ h => Int.ofNat_inj.mp h
  have hineg : Function.Injective (fun j : ℕ => -((j : ℤ) + 1)) := by
    intro i j h
    change -((i : ℤ) + 1) = -((j : ℤ) + 1) at h
    exact Int.ofNat_inj.mp (add_right_cancel (neg_injective h))
  have hf : Summable f := summable_periodic_exterior (π - v)
  have hp : Summable pos := hf.comp_injective hipos
  have hn : Summable neg := hf.comp_injective hineg
  have hs := (summable_nat_add_iff (f := pos) 1).mpr hp
  have hpair (j : ℕ) : pos (j + 1) + neg j = rayPair (farPairCenter j) v := by
    change exterior (rayDistance (π - v) ((j + 1 : ℕ) : ℤ)) +
      exterior (rayDistance (π - v) (-((j : ℤ) + 1))) =
      exterior (farPairCenter j - v) + exterior (farPairCenter j + v)
    rw [farPairDistance_pos hv₀ j, farPairDistance_neg hv₁ j, add_comm]
  have hPosSplit := hp.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hPosSplit
  have hSum : (∑' j : ℤ, f j) = pos 0 + ∑' j : ℕ, rayPair (farPairCenter j) v := calc
    _ = (∑' j, pos j) + (∑' j, neg j) := tsum_of_nat_of_neg_add_one (f := f) hp hn
    _ = pos 0 + ((∑' j, pos (j + 1)) + (∑' j, neg j)) := by rw [← hPosSplit, add_assoc]
    _ = pos 0 + (∑' j, (pos (j + 1) + neg j)) := by rw [hs.tsum_add hn]
    _ = _ := congrArg (fun q => pos 0 + q) (tsum_congr hpair)
  have hzero : pos 0 = 1 := by
    change exterior (rayDistance (π - v) 0) = 1
    have ht : rayDistance (π - v) 0 = v := by
      have he : π - v - (2 * ((0 : ℤ) : ℝ) + 1) * π = -v := by
        simp only [Int.cast_zero, mul_zero, zero_add, one_mul]
        ring
      rw [rayDistance, he, abs_neg, abs_of_nonneg hv₀]
    rw [ht]
    exact exterior_eq_one_of_le_capRadius hv₁
  have hc : contactRadius ≤ π - v := by
    unfold capRadius at hv₁
    unfold contactRadius
    linarith only [hv₁]
  have hd : 0 ≤ π - v := contactRadius_pos.le.trans hc
  have hContact := contact_eq_one_of_contactRadius_le hc
  refine ⟨(hs.add hn).congr hpair, ?_⟩
  unfold periodicLoad
  change (∑' j : ℤ, f j) - contact (latticeDistance (π - v)) = _
  rw [latticeDistance_eq_self_of_nonneg_of_le_pi hd (sub_le_self _ hv₀), hContact, hSum, hzero]
  ring
theorem antitoneOn_periodicLoad_outer : AntitoneOn periodicLoad (Icc contactRadius π) := by
  intro x hx y hy hxy
  let v := π - y
  let w := π - x
  have hv₀ : 0 ≤ v := sub_nonneg.mpr hy.2
  have hw₀ : 0 ≤ w := sub_nonneg.mpr hx.2
  have hvw : v ≤ w := by unfold v w; linarith only [hxy]
  have hw₁ : w ≤ capRadius := by
    have hxc := hx.1
    unfold contactRadius at hxc
    unfold w capRadius
    linarith only [hxc]
  have hv := periodicLoad_eq_farPairs hv₀ (hvw.trans hw₁)
  have hw := periodicLoad_eq_farPairs hw₀ hw₁
  have hv_eq : π - v = y := sub_sub_cancel _ _
  have hw_eq : π - w = x := sub_sub_cancel _ _
  rw [← hv_eq, ← hw_eq, hv.2, hw.2]
  apply hv.1.tsum_le_tsum _ hw.1
  intro j
  apply rayPair_mono hv₀ hvw
  have hC := two_pi_le_farPairCenter j
  unfold capRadius at *
  linarith only [hw₁, hC, Real.pi_gt_three]
theorem concaveOn_referencePrimitive_outer : ConcaveOn ℝ (Icc contactRadius π) referencePrimitive := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun x _ => (hasDerivAt_referencePrimitive x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_referencePrimitive x).differentiableAt.differentiableWithinAt)
  intro x hx y hy hxy
  rw [(hasDerivAt_referencePrimitive x).deriv, (hasDerivAt_referencePrimitive y).deriv]
  exact antitoneOn_periodicLoad_outer (interior_subset hx) (interior_subset hy) hxy
theorem neg_referencePrimitive_le_chord {z : ℝ} (hz : z ∈ Icc contactRadius π) :
    -referencePrimitive z ≤ (538 / 1000) * ((π - z) / (π - contactRadius)) := by
  have hd : 0 < π - contactRadius := by unfold contactRadius; linarith only [Real.pi_pos]
  let a := (π - z) / (π - contactRadius)
  let b := (z - contactRadius) / (π - contactRadius)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hz.2) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hz.1) hd.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [hd.ne']
    ring
  have hcomb : a * contactRadius + b * π = z := by
    dsimp [a, b]
    field_simp [hd.ne']
    ring
  have h := concaveOn_referencePrimitive_outer.2 ⟨le_rfl, hz.1.trans hz.2⟩
    ⟨hz.1.trans hz.2, le_rfl⟩ ha hb hab
  simp only [smul_eq_mul, hcomb, referencePrimitive_pi, mul_zero, add_zero] at h
  have hBound := ((abs_lt.mp (ReferenceMiddle.referencePrimitive_bound contactRadius)).1).le
  have hLower := (mul_le_mul_of_nonneg_left hBound ha).trans h
  change -referencePrimitive z ≤ (538 / 1000) * a
  linarith only [hLower]
end Krzyz.ReferenceResidual
end Replay_ReferenceFarEnvelope
noncomputable section Replay_ReferenceFarScale
namespace Krzyz.ReferenceFarIntegral
open MeasureTheory Set ReferenceFarCert
open scoped Real
def farScaleSlope (d : ℝ) : ℝ :=
  1 / (2 * Real.sqrt d * Real.sqrt (1 - d / 54) * (1 - d / 54))
theorem four_pi_add_endpoint_lt : 4 * π + (881 : ℝ) / 1000 < 27 / 2 := by
  linarith only [Real.pi_lt_d4]
theorem far_parameter_product_le {q d : ℝ} (hq : q ≤ 1 / 54) (hd : d ∈ Icc 0 (27 / 2)) :
    q * d ≤ 1 / 4 := by
  have h := mul_le_mul_of_nonneg_right hq hd.1
  linarith only [h, hd.2]
theorem scale_den_pos {d : ℝ} (hd : d ≤ 27 / 2) : 0 < 1 - d / 54 := by
  linarith only [hd]
theorem continuousOn_farWeight {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ 1 / 54) :
    ContinuousOn (farWeight p q) (Icc 0 (27 / 2)) := by
  unfold farWeight
  have h₀ : Continuous (fun d : ℝ => 1 - q * d) := continuous_const.sub (continuous_id.const_mul q)
  have h₁ : Continuous (fun d : ℝ => 1 - p * d) := continuous_const.sub (continuous_id.const_mul p)
  refine (Real.continuous_sqrt.comp (continuous_id.mul h₀)).continuousOn.div h₁.continuousOn ?_
  intro d hd
  exact (show 0 < 1 - p * d by linarith only [far_parameter_product_le (hpq.trans hq) hd]).ne'
theorem continuousOn_farScale : ContinuousOn farScale (Icc 0 (27 / 2)) := by
  unfold farScale
  have h : Continuous (fun d : ℝ => 1 - d / 54) := continuous_const.sub (continuous_id.div_const 54)
  exact Real.continuous_sqrt.comp_continuousOn
    (continuousOn_id.div h.continuousOn (fun _ hx => (scale_den_pos hx.2).ne'))
@[simp] theorem farWeight_zero (p q : ℝ) : farWeight p q 0 = 0 := by simp [farWeight]
@[simp] theorem farScale_zero : farScale 0 = 0 := by simp [farScale]
theorem farScaleSlope_nonneg {d : ℝ} (hd : d ≤ 27 / 2) : 0 ≤ farScaleSlope d := by
  have hc := scale_den_pos hd
  unfold farScaleSlope
  positivity
theorem hasDerivAt_farScale {d : ℝ} (hd : 0 < d) (hd' : d ≤ 27 / 2) :
    HasDerivAt farScale (farScaleSlope d) d := by
  let c := 1 - d / 54
  have hc : 0 < c := scale_den_pos hd'
  have hlin : HasDerivAt (fun x : ℝ => 1 - x / 54) (-(1 / 54)) d :=
    ((hasDerivAt_id' d).div_const 54).const_sub 1
  have hratio : HasDerivAt (fun x : ℝ => x / (1 - x / 54)) (1 / c ^ 2) d := by
    apply ((hasDerivAt_id' d).fun_div hlin hc.ne').congr_deriv
    have hnum : c - d * -(1 / 54) = 1 := by dsimp [c]; ring
    change (1 * c - d * -(1 / 54)) / c ^ 2 = _
    rw [one_mul, hnum]
  apply (hratio.sqrt (div_pos hd hc).ne').congr_deriv
  have hs₀ : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hs₁ : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  change (1 / c ^ 2) / (2 * Real.sqrt (d / c)) = 1 / (2 * Real.sqrt d * Real.sqrt c * c)
  rw [Real.sqrt_div hd.le]
  calc
    _ = Real.sqrt c / (2 * Real.sqrt d * c ^ 2) := by
      field_simp [hc.ne', hs₀.ne', hs₁.ne']
    _ = _ := by
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      calc
        _ = 2 * Real.sqrt d * c * (Real.sqrt c) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hc.le]; ring
theorem radicand_deriv (d : ℝ) :
    HasDerivAt (fun x : ℝ => x * (1 - x / 54) ^ 3)
      ((1 - d / 54) ^ 2 * (1 - 4 * d / 54)) d := by
  have hlin : HasDerivAt (fun x : ℝ => 1 - x / 54) (-(1 / 54)) d :=
    ((hasDerivAt_id' d).div_const 54).const_sub 1
  exact ((hasDerivAt_id' d).fun_mul (hlin.fun_pow 3)).congr_deriv (by ring)
theorem radicand_monotone :
    MonotoneOn (fun x : ℝ => x * (1 - x / 54) ^ 3) (Icc 0 (27 / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun d _ => (radicand_deriv d).continuousAt.continuousWithinAt)
    (fun d _ => (radicand_deriv d).differentiableAt.differentiableWithinAt) ?_
  intro d hd
  rw [(radicand_deriv d).deriv]
  have h := (interior_subset hd : d ∈ Icc 0 (27 / 2)).2
  exact mul_nonneg (sq_nonneg _) (by linarith only [h])
theorem farScaleSlope_eq_radicand {d : ℝ} (hd : d ∈ Ioc 0 (27 / 2)) :
    farScaleSlope d = 1 / (2 * Real.sqrt (d * (1 - d / 54) ^ 3)) := by
  let c := 1 - d / 54
  have hc : 0 ≤ c := (scale_den_pos hd.2).le
  change 1 / (2 * Real.sqrt d * Real.sqrt c * c) = 1 / (2 * Real.sqrt (d * c ^ 3))
  rw [Real.sqrt_mul hd.1.le, show c ^ 3 = c * (c * c) by ring, Real.sqrt_mul hc, Real.sqrt_mul_self hc]
  congr 1
  ring
theorem farScaleSlope_antitone : AntitoneOn farScaleSlope (Ioc 0 (27 / 2)) := by
  intro x hx y hy hxy
  rw [farScaleSlope_eq_radicand hx, farScaleSlope_eq_radicand hy]
  have hd : 0 < x * (1 - x / 54) ^ 3 := mul_pos hx.1 (pow_pos (scale_den_pos hx.2) _)
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (radicand_monotone ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy)) (by norm_num))
theorem farScale_concave : ConcaveOn ℝ (Icc 0 (27 / 2)) farScale := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) continuousOn_farScale ?_ ?_
  · intro d hd
    rw [interior_Icc] at hd
    exact (hasDerivAt_farScale hd.1 hd.2.le).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Icc] at hx hy
    rw [(hasDerivAt_farScale hx.1 hx.2.le).deriv, (hasDerivAt_farScale hy.1 hy.2.le).deriv]
    exact farScaleSlope_antitone ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩ hxy
theorem intervalIntegrable_sqrt_factor {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (uIcc a b)) :
    IntervalIntegrable (fun d => (Real.sqrt d)⁻¹ * g d) volume a b := by
  have hpow : IntervalIntegrable (fun d : ℝ => d ^ (-(1 / 2 : ℝ))) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine (hpow.mul_continuousOn hg).congr_uIoo ?_
  intro d hd
  rw [uIoo_of_le hab] at hd
  dsimp only
  rw [Real.rpow_neg (ha.trans hd.1.le), ← Real.sqrt_eq_rpow]
theorem intervalIntegrable_farScaleSlope {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 27 / 2) : IntervalIntegrable farScaleSlope volume a b := by
  let c (d : ℝ) := 1 - d / 54
  let g (d : ℝ) := 1 / (2 * Real.sqrt (c d) * c d)
  have hc : Continuous c := continuous_const.sub (continuous_id.div_const 54)
  have hden : Continuous (fun d : ℝ => 2 * Real.sqrt (c d) * c d) :=
    ((Real.continuous_sqrt.comp hc).const_mul 2).mul hc
  have hg : ContinuousOn g (uIcc a b) := by
    refine continuousOn_const.div hden.continuousOn ?_
    intro d hd
    rw [uIcc_of_le hab] at hd
    have hcd : 0 < c d := scale_den_pos (hd.2.trans hb)
    exact (show 0 < 2 * Real.sqrt (c d) * c d by positivity).ne'
  refine (intervalIntegrable_sqrt_factor ha hab hg).congr_uIoo ?_
  intro d _
  change (Real.sqrt d)⁻¹ * (1 / (2 * Real.sqrt (c d) * c d)) =
    1 / (2 * Real.sqrt d * Real.sqrt (c d) * c d)
  rw [← one_div, div_mul_div_comm, one_mul]
  congr 1
  ring
theorem intervalIntegrable_farWeightSlope {p q a b : ℝ} (hpq : p ≤ q) (hq : q ≤ 1 / 54)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 27 / 2) :
    IntervalIntegrable (farWeightSlope p q) volume a b := by
  let c (d : ℝ) := 1 - q * d
  let r (d : ℝ) := 1 - p * d
  let g (d : ℝ) := (1 + (p - 2 * q) * d) / (2 * Real.sqrt (c d) * (r d) ^ 2)
  have hc : Continuous c := continuous_const.sub (continuous_id.const_mul q)
  have hr : Continuous r := continuous_const.sub (continuous_id.const_mul p)
  have hnum : Continuous (fun d : ℝ => 1 + (p - 2 * q) * d) :=
    continuous_const.add (continuous_id.const_mul _)
  have hden : Continuous (fun d : ℝ => 2 * Real.sqrt (c d) * (r d) ^ 2) :=
    ((Real.continuous_sqrt.comp hc).const_mul 2).mul (hr.pow 2)
  have hg : ContinuousOn g (uIcc a b) := by
    refine hnum.continuousOn.div hden.continuousOn ?_
    intro d hd
    rw [uIcc_of_le hab] at hd
    have hdom : d ∈ Icc 0 (27 / 2) := ⟨ha.trans hd.1, hd.2.trans hb⟩
    have hc₀ : 0 < c d := by dsimp [c]; linarith only [far_parameter_product_le hq hdom]
    have hr₀ : 0 < r d := by dsimp [r]; linarith only [far_parameter_product_le (hpq.trans hq) hdom]
    exact (show 0 < 2 * Real.sqrt (c d) * (r d) ^ 2 by positivity).ne'
  refine (intervalIntegrable_sqrt_factor ha hab hg).congr_uIoo ?_
  intro d hd
  rw [uIoo_of_le hab] at hd
  change (Real.sqrt d)⁻¹ * ((1 + (p - 2 * q) * d) / (2 * Real.sqrt (c d) * (r d) ^ 2)) =
    (1 + (p - 2 * q) * d) / (2 * Real.sqrt (d * c d) * (r d) ^ 2)
  rw [Real.sqrt_mul (ha.trans hd.1.le), ← one_div, div_mul_div_comm, one_mul]
  congr 1
  ring
end Krzyz.ReferenceFarIntegral
end Replay_ReferenceFarScale
noncomputable section Replay_ReferenceFarPositive
namespace Krzyz.ReferenceFarIntegral
open MeasureTheory Set ReferenceProfile ReferenceResidual ReferenceFarCert
open scoped Real
theorem contact_lt_pi : contactRadius < π := by
  unfold contactRadius
  linarith only [Real.pi_pos]
def contactLine (w : ℝ) : ℝ := (π - w) / (π - contactRadius)
def contactEnvelope (w : ℝ) : ℝ := min 1 (contactLine w)
theorem contactLine_continuous : Continuous contactLine :=
  (continuous_const.sub continuous_id).div_const _
theorem contactEnvelope_continuous : Continuous contactEnvelope :=
  continuous_const.min contactLine_continuous
theorem contactEnvelope_antitone : Antitone contactEnvelope := by
  intro x y h
  exact min_le_min le_rfl (div_le_div_of_nonneg_right (sub_le_sub_left h π) (sub_nonneg.mpr contact_lt_pi.le))
theorem contactEnvelope_nonneg {w : ℝ} (hw : w ≤ π) : 0 ≤ contactEnvelope w :=
  le_min zero_le_one (div_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr contact_lt_pi.le))
theorem contactEnvelope_eq_one {w : ℝ} (hw : w ≤ contactRadius) : contactEnvelope w = 1 := by
  apply min_eq_left
  exact (le_div_iff₀ (sub_pos.mpr contact_lt_pi)).2 (by linarith only [hw])
theorem contactEnvelope_eq_line {w : ℝ} (hw : contactRadius ≤ w) :
    contactEnvelope w = contactLine w := by
  apply min_eq_right
  exact (div_le_iff₀ (sub_pos.mpr contact_lt_pi)).2 (by linarith only [hw])
theorem primitive_le_envelope {w : ℝ} (hw : w ∈ Icc 0 π) :
    -referencePrimitive w ≤ (538 / 1000) * contactEnvelope w := by
  rcases le_or_gt w contactRadius with h | h
  · rw [contactEnvelope_eq_one h, mul_one]
    have hp := (abs_lt.mp (ReferenceMiddle.referencePrimitive_bound w)).1
    linarith only [hp]
  · rw [contactEnvelope_eq_line h.le]
    exact neg_referencePrimitive_le_chord ⟨h.le, hw.2⟩
theorem referencePrimitive_nonneg_of_mem_negHalfPeriod {w : ℝ} (hw : w ∈ Icc (-π) 0) :
    0 ≤ referencePrimitive w := by
  have h := referencePrimitive_nonpos_of_mem_halfPeriod (x := -w)
    ⟨neg_nonneg.mpr hw.2, neg_le.mp hw.1⟩
  rw [referencePrimitive_odd] at h
  exact neg_nonpos.mp h
theorem primitive_nonneg_of_second_half {w : ℝ} (hw : w ∈ Icc π (2 * π)) :
    0 ≤ referencePrimitive w := by
  have h := referencePrimitive_nonneg_of_mem_negHalfPeriod (w := w - 2 * π)
    ⟨by linarith only [hw.1], sub_nonpos.mpr hw.2⟩
  have heq : referencePrimitive (w - 2 * π) = referencePrimitive w := by
    rw [← referencePrimitive_periodic (w - 2 * π), sub_add_cancel]
  rwa [heq] at h
theorem intervalIntegrable_shifted_scale {a b y : ℝ} (hab : a ≤ b)
    (h₀ : 0 ≤ a + y) (h₁ : b + y ≤ 27 / 2) :
    IntervalIntegrable (fun w => farScaleSlope (w + y)) volume a b := by
  have h := intervalIntegrable_farScaleSlope h₀ (add_le_add_left hab y) h₁
  simpa only [add_sub_cancel_right] using h.comp_add_right y
theorem hasDerivAt_shifted_scale {w y : ℝ} (h₀ : 0 < w + y) (h₁ : w + y ≤ 27 / 2) :
    HasDerivAt (fun x => farScale (x + y)) (farScaleSlope (w + y)) w := by
  simpa only [Function.comp_def, mul_one] using
    (hasDerivAt_farScale h₀ h₁).comp w ((hasDerivAt_id' w).add_const y)
theorem continuousOn_shifted_scale {a b y : ℝ} (h₀ : 0 ≤ a + y) (h₁ : b + y ≤ 27 / 2) :
    ContinuousOn (fun w => farScale (w + y)) (Icc a b) := by
  exact continuousOn_farScale.comp (continuous_id.add continuous_const).continuousOn
    (fun _ hw => ⟨h₀.trans (add_le_add_left hw.1 y), (add_le_add_left hw.2 y).trans h₁⟩)
theorem integral_scale_slope {a b y : ℝ} (hab : a ≤ b)
    (h₀ : 0 ≤ a + y) (h₁ : b + y ≤ 27 / 2) :
    (∫ w in a..b, farScaleSlope (w + y)) = farScale (b + y) - farScale (a + y) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (continuousOn_shifted_scale h₀ h₁) _
    (intervalIntegrable_shifted_scale hab h₀ h₁)
  intro w hw
  exact hasDerivAt_shifted_scale (h₀.trans_lt (add_lt_add_left hw.1 y))
    ((add_le_add_left hw.2.le y).trans h₁)
theorem integral_scale_le_midpoint {y : ℝ} (hy : 0 ≤ y) (hπ : π + y ≤ 27 / 2) :
    (∫ w in contactRadius..π, farScale (w + y)) ≤
      (π - contactRadius) * farScale ((contactRadius + π) / 2 + y) := by
  let F : ℝ → ℝ := fun w => farScale (w + y)
  let G : ℝ → ℝ := fun w => F (contactRadius + π - w)
  let h := (contactRadius + π) / 2
  have hc := contact_lt_pi.le
  have h₀ : 0 ≤ contactRadius + y := add_nonneg contactRadius_pos.le hy
  have hF : ContinuousOn F (Icc contactRadius π) := continuousOn_shifted_scale h₀ hπ
  have hReflect : ∀ w ∈ Icc contactRadius π, contactRadius + π - w ∈ Icc contactRadius π :=
    fun w hw => ⟨by linarith only [hw.2], by linarith only [hw.1]⟩
  have hG : ContinuousOn G (Icc contactRadius π) :=
    hF.comp (continuous_const.sub continuous_id).continuousOn hReflect
  have hFi : IntervalIntegrable F volume contactRadius π := by
    rw [← uIcc_of_le hc] at hF
    exact hF.intervalIntegrable
  have hGi : IntervalIntegrable G volume contactRadius π := by
    rw [← uIcc_of_le hc] at hG
    exact hG.intervalIntegrable
  have hEq : (∫ w in contactRadius..π, G w) = ∫ w in contactRadius..π, F w := by
    unfold G
    rw [intervalIntegral.integral_comp_sub_left, add_sub_cancel_right, add_sub_cancel_left]
  have H : (∫ w in contactRadius..π, (F w + G w)) ≤ ∫ _ in contactRadius..π, (2 * F h) := by
    apply intervalIntegral.integral_mono_on hc (hFi.add hGi) (continuous_const.intervalIntegrable _ _)
    intro w hw
    have hw' := hReflect w hw
    have hd₁ : w + y ∈ Icc 0 (27 / 2) :=
      ⟨h₀.trans (add_le_add_left hw.1 y), (add_le_add_left hw.2 y).trans hπ⟩
    have hd₂ : contactRadius + π - w + y ∈ Icc 0 (27 / 2) :=
      ⟨h₀.trans (add_le_add_left hw'.1 y), (add_le_add_left hw'.2 y).trans hπ⟩
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have htotal : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hJ := farScale_concave.2 hd₁ hd₂ hhalf hhalf htotal
    change (1 / 2) * F w + (1 / 2) * G w ≤
      farScale ((1 / 2) * (w + y) + (1 / 2) * (contactRadius + π - w + y)) at hJ
    rw [show (1 / 2 : ℝ) * (w + y) + (1 / 2) * (contactRadius + π - w + y) = h + y by
      unfold h; ring] at hJ
    change F w + G w ≤ 2 * farScale (h + y)
    linarith only [hJ]
  rw [intervalIntegral.integral_add hFi hGi, hEq, intervalIntegral.integral_const, smul_eq_mul] at H
  change (∫ w in contactRadius..π, F w) ≤ (π - contactRadius) * F h
  nlinarith only [H]
theorem envelope_integral_le_midpoint {y : ℝ} (hy : 0 ≤ y) (hR : π + y ≤ 27 / 2) :
    (∫ w in 0..π, contactEnvelope w * farScaleSlope (w + y)) ≤
      farScale ((contactRadius + π) / 2 + y) - farScale y := by
  let S : ℝ → ℝ := fun w => farScaleSlope (w + y)
  let F : ℝ → ℝ := fun w => farScale (w + y)
  let C := contactRadius
  have hCπ : C ≤ π := contact_lt_pi.le
  have hC₀ : 0 ≤ C := contactRadius_pos.le
  have hSC : IntervalIntegrable S volume 0 C :=
    intervalIntegrable_shifted_scale hC₀ (by simpa only [zero_add] using hy)
      ((add_le_add_left hCπ y).trans hR)
  have hSP : IntervalIntegrable S volume C π :=
    intervalIntegrable_shifted_scale hCπ (add_nonneg hC₀ hy) hR
  have hFirst : (∫ w in 0..C, contactEnvelope w * S w) = F C - farScale y := by
    calc
      _ = ∫ w in 0..C, S w := by
        apply intervalIntegral.integral_congr
        intro w hw
        rw [uIcc_of_le hC₀] at hw
        change contactEnvelope w * S w = S w
        rw [contactEnvelope_eq_one hw.2, one_mul]
      _ = _ := by
        simpa only [zero_add] using
          integral_scale_slope hC₀ (a := 0) (y := y) (by simpa only [zero_add] using hy)
            ((add_le_add_left hCπ y).trans hR)
  have hFC : ContinuousOn F (uIcc C π) := by
    rw [uIcc_of_le hCπ]
    exact continuousOn_shifted_scale (add_nonneg hC₀ hy) hR
  have hLineDeriv (w : ℝ) : HasDerivAt contactLine (-1 / (π - C)) w :=
    ((hasDerivAt_id' w).const_sub π).div_const _
  have hFD (w : ℝ) (hw : w ∈ Ioo (min C π) (max C π)) : HasDerivAt F (S w) w := by
    rw [min_eq_left hCπ, max_eq_right hCπ] at hw
    exact hasDerivAt_shifted_scale ((add_nonneg hC₀ hy).trans_lt (add_lt_add_left hw.1 y))
      ((add_le_add_left hw.2.le y).trans hR)
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    contactLine_continuous.continuousOn hFC (fun w _ => hLineDeriv w) hFD
    (continuous_const.intervalIntegrable C π) hSP
  have hL₀ : contactLine π = 0 := by simp [contactLine]
  have hL₁ : contactLine C = 1 := div_self (sub_ne_zero.mpr contact_lt_pi.ne')
  rw [hL₀, hL₁, zero_mul, one_mul, intervalIntegral.integral_const_mul] at hParts
  have hSecond : (∫ w in C..π, contactEnvelope w * S w) =
      -F C + (∫ w in C..π, F w) / (π - C) := by
    calc
      _ = ∫ w in C..π, contactLine w * S w := by
        apply intervalIntegral.integral_congr
        intro w hw
        rw [uIcc_of_le hCπ] at hw
        change contactEnvelope w * S w = contactLine w * S w
        rw [contactEnvelope_eq_line hw.1]
      _ = _ := by rw [hParts]; ring
  have hSum := intervalIntegral.integral_add_adjacent_intervals
    (hSC.continuousOn_mul contactEnvelope_continuous.continuousOn)
    (hSP.continuousOn_mul contactEnvelope_continuous.continuousOn)
  rw [hFirst, hSecond] at hSum
  have hMean : (∫ w in C..π, F w) / (π - C) ≤ farScale ((C + π) / 2 + y) := by
    apply (div_le_iff₀ (sub_pos.mpr contact_lt_pi)).2
    have H := integral_scale_le_midpoint hy hR
    simpa only [mul_comm] using H
  change (∫ w in 0..π, contactEnvelope w * S w) ≤ _
  linarith only [hSum, hMean]
theorem intervalIntegrable_subtracted_scale {a b β : ℝ} (hab : a ≤ b)
    (h₀ : β ≤ a) (h₁ : b - β ≤ 27 / 2) :
    IntervalIntegrable (fun w => farScaleSlope (w - β)) volume a b := by
  have h := intervalIntegrable_farScaleSlope (sub_nonneg.mpr h₀) (sub_le_sub_right hab β) h₁
  simpa only [sub_add_cancel] using h.comp_sub_right β
theorem first_envelope_le {β : ℝ} (hβ : |β| ≤ 881 / 1000) :
    (∫ w in max β 0..π, contactEnvelope w * farScaleSlope (w - β)) ≤
      farScale ((contactRadius + π) / 2) := by
  have hπ : π ≤ 27 / 2 := by linarith only [Real.pi_pos, four_pi_add_endpoint_lt]
  have hβπ : β ≤ π := by linarith only [(abs_le.mp hβ).2, Real.pi_gt_three]
  have hR : π - β ≤ 27 / 2 := by
    linarith only [(abs_le.mp hβ).1, Real.pi_pos, four_pi_add_endpoint_lt]
  have hI : IntervalIntegrable (fun w => contactEnvelope w * farScaleSlope w) volume 0 π :=
    (intervalIntegrable_farScaleSlope le_rfl Real.pi_pos.le hπ).continuousOn_mul
      contactEnvelope_continuous.continuousOn
  have hWhole : (∫ w in 0..π, contactEnvelope w * farScaleSlope w) ≤
      farScale ((contactRadius + π) / 2) := by
    simpa only [add_zero, farScale_zero, sub_zero] using
      envelope_integral_le_midpoint (y := 0) le_rfl (by simpa only [add_zero] using hπ)
  rcases le_or_gt β 0 with hβ₀ | h₀β
  · rw [max_eq_right hβ₀]
    refine le_trans ?_ hWhole
    apply intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le
      ((intervalIntegrable_subtracted_scale Real.pi_pos.le hβ₀ hR).continuousOn_mul
        contactEnvelope_continuous.continuousOn) hI
    intro w hw
    have hwb : w ≤ w - β := by linarith only [hβ₀]
    have hwR : w - β ≤ 27 / 2 := (sub_le_sub_right hw.2.le β).trans hR
    exact mul_le_mul_of_nonneg_left (farScaleSlope_antitone
      ⟨hw.1, hwb.trans hwR⟩ ⟨hw.1.trans_le hwb, hwR⟩ hwb) (contactEnvelope_nonneg hw.2.le)
  · rw [max_eq_left h₀β.le]
    let L := π - β
    have hL₀ : 0 ≤ L := sub_nonneg.mpr hβπ
    have hLπ : L ≤ π := sub_le_self _ h₀β.le
    have hE : (∫ w in β..π, contactEnvelope w * farScaleSlope (w - β)) =
        ∫ d in 0..L, contactEnvelope (d + β) * farScaleSlope d := by
      simpa only [sub_add_cancel, sub_self, L] using
        intervalIntegral.integral_comp_sub_right
          (a := β) (b := π) (fun d => contactEnvelope (d + β) * farScaleSlope d) β
    have hShort := hI.mono_set (by
      rw [uIcc_of_le hL₀, uIcc_of_le Real.pi_pos.le]
      exact Icc_subset_Icc_right hLπ)
    have hEcont : Continuous (fun d : ℝ => contactEnvelope (d + β)) :=
      contactEnvelope_continuous.comp (continuous_id.add continuous_const)
    have hShortShift : IntervalIntegrable (fun d => contactEnvelope (d + β) * farScaleSlope d) volume 0 L :=
      (intervalIntegrable_farScaleSlope le_rfl hL₀ (hLπ.trans hπ)).continuousOn_mul hEcont.continuousOn
    rw [hE]
    calc
      _ ≤ ∫ d in 0..L, contactEnvelope d * farScaleSlope d := by
        apply intervalIntegral.integral_mono_on hL₀ hShortShift hShort
        intro d hd
        exact mul_le_mul_of_nonneg_right (contactEnvelope_antitone (le_add_of_nonneg_right h₀β.le))
          (farScaleSlope_nonneg (hd.2.trans (hLπ.trans hπ)))
      _ ≤ ∫ d in 0..π, contactEnvelope d * farScaleSlope d := by
        apply intervalIntegral.integral_mono_interval le_rfl hL₀ hLπ _ hI
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with d hd
        exact mul_nonneg (contactEnvelope_nonneg hd.2) (farScaleSlope_nonneg (hd.2.trans hπ))
      _ ≤ _ := hWhole
theorem second_envelope_le {β : ℝ} (hβ : |β| ≤ 881 / 1000) :
    (∫ w in 2 * π..3 * π, contactEnvelope (w - 2 * π) * farScaleSlope (w - β)) ≤
      farScale (2 * π + (contactRadius + π) / 2 - 881 / 1000) - farScale (2 * π - 881 / 1000) := by
  let B : ℝ := 881 / 1000
  let y := 2 * π - B
  let e : ℝ → ℝ := fun w => contactEnvelope (w - 2 * π)
  have he : Continuous e := contactEnvelope_continuous.comp (continuous_id.sub continuous_const)
  have hβB : β ≤ B := (abs_le.mp hβ).2
  have hB₂ : B < 2 * π := by unfold B; linarith only [Real.pi_gt_three]
  have h₂₃ : 2 * π ≤ 3 * π := by linarith only [Real.pi_pos]
  have hR : 3 * π - β ≤ 27 / 2 := by
    linarith only [(abs_le.mp hβ).1, Real.pi_pos, four_pi_add_endpoint_lt]
  have hRB : 3 * π - B ≤ 27 / 2 := (sub_le_sub_left hβB (3 * π)).trans hR
  have hS := (intervalIntegrable_subtracted_scale h₂₃ (hβB.trans hB₂.le) hR).continuousOn_mul he.continuousOn
  have hSB := (intervalIntegrable_subtracted_scale h₂₃ hB₂.le hRB).continuousOn_mul he.continuousOn
  have hDom : π + y ≤ 27 / 2 := by unfold y; linarith only [hRB]
  have hRewrite : (∫ w in 2 * π..3 * π, e w * farScaleSlope (w - B)) =
      ∫ d in 0..π, contactEnvelope d * farScaleSlope (d + y) := by
    have h := intervalIntegral.integral_comp_sub_right (a := 2 * π) (b := 3 * π)
      (fun d => contactEnvelope d * farScaleSlope (d + y)) (2 * π)
    simp only [show 3 * π - 2 * π = π by ring, sub_self] at h
    have harg (w : ℝ) : w - 2 * π + y = w - B := by unfold y; ring
    simpa only [harg, e] using h
  change (∫ w in 2 * π..3 * π, e w * farScaleSlope (w - β)) ≤ _
  calc
    _ ≤ ∫ w in 2 * π..3 * π, e w * farScaleSlope (w - B) := by
      apply intervalIntegral.integral_mono_on h₂₃ hS hSB
      intro w hw
      have hwb : 0 < w - B := sub_pos.mpr (hB₂.trans_le hw.1)
      have hbβ : w - B ≤ w - β := sub_le_sub_left hβB w
      have hwR : w - β ≤ 27 / 2 := (sub_le_sub_right hw.2 β).trans hR
      exact mul_le_mul_of_nonneg_left (farScaleSlope_antitone
        ⟨hwb, hbβ.trans hwR⟩ ⟨hwb.trans_le hbβ, hwR⟩ hbβ)
        (contactEnvelope_nonneg (by linarith only [hw.2]))
    _ = _ := hRewrite
    _ ≤ farScale ((contactRadius + π) / 2 + y) - farScale y :=
      envelope_integral_le_midpoint (sub_nonneg.mpr hB₂.le) hDom
    _ = _ := by
      rw [show (contactRadius + π) / 2 + y = 2 * π + (contactRadius + π) / 2 - B by unfold y; ring]
theorem shifted_weight_slope_bounds {p q β w : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 1 / 54) (hl : β ≤ w) (hr : w - β ≤ 27 / 2) :
    0 ≤ farWeightSlope p q (w - β) ∧
      farWeightSlope p q (w - β) ≤ farScaleSlope (w - β) := by
  rcases lt_or_eq_of_le hl with h | h
  · have hq' := far_parameter_product_le hq ⟨sub_nonneg.mpr hl, hr⟩
    exact ⟨(farWeightSlope_pos hp hpq (sub_pos.mpr h)
      (by linarith only [hq'] : 2 * q * (w - β) < 1)).le,
      farWeightSlope_le_comparison hpq hq (sub_pos.mpr h) (by linarith only [hr])⟩
  · subst w
    simp [farWeightSlope, farScaleSlope]
theorem integral_nonpos_of_nonpos {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, f x ≤ 0) : (∫ x in a..b, f x) ≤ 0 := by
  have h' := intervalIntegral.integral_nonneg (f := fun x => -f x) (μ := volume) hab
    (fun x hx => neg_nonneg.mpr (h x hx))
  rw [intervalIntegral.integral_neg] at h'
  exact neg_nonneg.mp h'
theorem periodicPrimitiveTerm_le_farUpper {β p q : ℝ} (hβ : |β| ≤ 881 / 1000)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 54) :
    (∫ w in max β (-contactRadius)..4 * π, -referencePrimitive w * farWeightSlope p q (w - β)) ≤
      farUpper := by
  let a := max β (-contactRadius)
  let r := max β 0
  let M : ℝ := 538 / 1000
  let T : ℝ → ℝ := fun w => farWeightSlope p q (w - β)
  let K : ℝ → ℝ := fun w => -referencePrimitive w * T w
  have hb : β ≤ a := le_max_left _ _
  have har : a ≤ r := max_le_max le_rfl (neg_nonpos.mpr contactRadius_pos.le)
  have hrπ : r ≤ π := max_le (by linarith only [(abs_le.mp hβ).2, Real.pi_gt_three]) Real.pi_pos.le
  have hπ₂ : π ≤ 2 * π := by linarith only [Real.pi_pos]
  have h₂₃ : 2 * π ≤ 3 * π := by linarith only [Real.pi_pos]
  have h₃₄ : 3 * π ≤ 4 * π := by linarith only [Real.pi_pos]
  have hπ₄ := hπ₂.trans (h₂₃.trans h₃₄)
  have ha₄ := har.trans (hrπ.trans hπ₄)
  have hR : 4 * π - β ≤ 27 / 2 := by linarith only [(abs_le.mp hβ).1, four_pi_add_endpoint_lt]
  have hKcont : Continuous (fun w => -referencePrimitive w) := by
    apply Continuous.neg
    exact continuous_iff_continuousAt.mpr (fun w => (hasDerivAt_referencePrimitive w).continuousAt)
  have hTI : IntervalIntegrable T volume a (4 * π) := by
    have h := intervalIntegrable_farWeightSlope hpq hq (sub_nonneg.mpr hb) (sub_le_sub_right ha₄ β) hR
    simpa only [sub_add_cancel] using h.comp_sub_right β
  have hKI : IntervalIntegrable K volume a (4 * π) := hTI.continuousOn_mul hKcont.continuousOn
  have hI {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ 4 * π) :
      IntervalIntegrable K volume x y := by
    apply hKI.mono_set
    rw [uIcc_of_le hxy, uIcc_of_le ha₄]
    exact Icc_subset_Icc hx hy
  have hT {w : ℝ} (hw : w ∈ Icc a (4 * π)) :
      0 ≤ T w ∧ T w ≤ farScaleSlope (w - β) :=
    shifted_weight_slope_bounds hp hpq hq (hb.trans hw.1) ((sub_le_sub_right hw.2 β).trans hR)
  have hpre : (∫ w in a..r, K w) ≤ 0 := by
    rcases le_or_gt β 0 with h | h
    · have hr : r = 0 := max_eq_right h
      apply integral_nonpos_of_nonpos har
      intro w hw
      have hdom : w ∈ Icc (-π) 0 :=
        ⟨(neg_le_neg contact_lt_pi.le).trans ((le_max_right β (-contactRadius)).trans hw.1), hr ▸ hw.2⟩
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (referencePrimitive_nonneg_of_mem_negHalfPeriod hdom))
        (hT ⟨hw.1, hw.2.trans (hrπ.trans hπ₄)⟩).1
    · have hra : a = r := (max_eq_left (le_trans (neg_nonpos.mpr contactRadius_pos.le) h.le)).trans
        (max_eq_left h.le).symm
      rw [hra, intervalIntegral.integral_same]
  have hmid : (∫ w in π..2 * π, K w) ≤ 0 := by
    apply integral_nonpos_of_nonpos hπ₂
    intro w hw
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (primitive_nonneg_of_second_half hw))
      (hT ⟨(har.trans hrπ).trans hw.1, hw.2.trans (h₂₃.trans h₃₄)⟩).1
  have hpost : (∫ w in 3 * π..4 * π, K w) ≤ 0 := by
    apply integral_nonpos_of_nonpos h₃₄
    intro w hw
    have hP : 0 ≤ referencePrimitive (w - 2 * π) := primitive_nonneg_of_second_half
      ⟨by linarith only [hw.1], by linarith only [hw.2]⟩
    rw [← referencePrimitive_periodic (w - 2 * π), sub_add_cancel] at hP
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP)
      (hT ⟨(har.trans (hrπ.trans (hπ₂.trans h₂₃))).trans hw.1, hw.2⟩).1
  have hfirst : (∫ w in r..π, K w) ≤ M * farScale ((contactRadius + π) / 2) := by
    let e : ℝ → ℝ := fun w => contactEnvelope w * farScaleSlope (w - β)
    have hEi : IntervalIntegrable e volume r π :=
      (intervalIntegrable_subtracted_scale hrπ (le_max_left _ _) ((sub_le_sub_right hπ₄ β).trans hR)).continuousOn_mul
        contactEnvelope_continuous.continuousOn
    calc
      _ ≤ ∫ w in r..π, M * e w := by
        apply intervalIntegral.integral_mono_on hrπ (hI har hrπ hπ₄) (hEi.const_mul M)
        intro w hw
        have ht := hT ⟨har.trans hw.1, hw.2.trans hπ₄⟩
        have he := contactEnvelope_nonneg hw.2
        have hPw := primitive_le_envelope ⟨(le_max_right β 0).trans hw.1, hw.2⟩
        have hMe : 0 ≤ M * contactEnvelope w := mul_nonneg (by norm_num [M]) he
        change (-referencePrimitive w) * T w ≤ M * (contactEnvelope w * farScaleSlope (w - β))
        calc
          _ ≤ (M * contactEnvelope w) * T w := mul_le_mul_of_nonneg_right hPw ht.1
          _ ≤ (M * contactEnvelope w) * farScaleSlope (w - β) := mul_le_mul_of_nonneg_left ht.2 hMe
          _ = _ := mul_assoc _ _ _
      _ = M * (∫ w in r..π, e w) := intervalIntegral.integral_const_mul M e
      _ ≤ _ := mul_le_mul_of_nonneg_left (first_envelope_le hβ) (by norm_num [M])
  have hsecond : (∫ w in 2 * π..3 * π, K w) ≤
      M * (farScale (2 * π + (contactRadius + π) / 2 - 881 / 1000) - farScale (2 * π - 881 / 1000)) := by
    let e : ℝ → ℝ := fun w => contactEnvelope (w - 2 * π) * farScaleSlope (w - β)
    have hEi : IntervalIntegrable e volume (2 * π) (3 * π) :=
      (intervalIntegrable_subtracted_scale h₂₃ (hb.trans (har.trans (hrπ.trans hπ₂)))
        ((sub_le_sub_right h₃₄ β).trans hR)).continuousOn_mul
        (contactEnvelope_continuous.comp (continuous_id.sub continuous_const)).continuousOn
    calc
      _ ≤ ∫ w in 2 * π..3 * π, M * e w := by
        apply intervalIntegral.integral_mono_on h₂₃ (hI (har.trans (hrπ.trans hπ₂)) h₂₃ h₃₄) (hEi.const_mul M)
        intro w hw
        have ht := hT ⟨(har.trans (hrπ.trans hπ₂)).trans hw.1, hw.2.trans h₃₄⟩
        have hdom : w - 2 * π ∈ Icc 0 π := ⟨sub_nonneg.mpr hw.1, by linarith only [hw.2]⟩
        have hPw := primitive_le_envelope hdom
        rw [← referencePrimitive_periodic (w - 2 * π), sub_add_cancel] at hPw
        have hMe : 0 ≤ M * contactEnvelope (w - 2 * π) :=
          mul_nonneg (by norm_num [M]) (contactEnvelope_nonneg hdom.2)
        change (-referencePrimitive w) * T w ≤ M * (contactEnvelope (w - 2 * π) * farScaleSlope (w - β))
        calc
          _ ≤ (M * contactEnvelope (w - 2 * π)) * T w := mul_le_mul_of_nonneg_right hPw ht.1
          _ ≤ (M * contactEnvelope (w - 2 * π)) * farScaleSlope (w - β) := mul_le_mul_of_nonneg_left ht.2 hMe
          _ = _ := mul_assoc _ _ _
      _ = M * (∫ w in 2 * π..3 * π, e w) := intervalIntegral.integral_const_mul M e
      _ ≤ _ := mul_le_mul_of_nonneg_left (second_envelope_le hβ) (by norm_num [M])
  have hJoin₁ := intervalIntegral.integral_add_adjacent_intervals
    (hI le_rfl har (hrπ.trans hπ₄)) (hI har hrπ hπ₄)
  have hJoin₂ := intervalIntegral.integral_add_adjacent_intervals
    (hI le_rfl (har.trans hrπ) hπ₄) (hI (har.trans hrπ) hπ₂ (h₂₃.trans h₃₄))
  have hJoin₃ := intervalIntegral.integral_add_adjacent_intervals
    (hI le_rfl (har.trans (hrπ.trans hπ₂)) (h₂₃.trans h₃₄))
    (hI (har.trans (hrπ.trans hπ₂)) h₂₃ h₃₄)
  have hJoin₄ := intervalIntegral.integral_add_adjacent_intervals
    (hI le_rfl (har.trans (hrπ.trans (hπ₂.trans h₂₃))) h₃₄)
    (hI (har.trans (hrπ.trans (hπ₂.trans h₂₃))) h₃₄ le_rfl)
  change (∫ w in a..4 * π, K w) ≤ _
  have hUpper : farUpper = M * farScale ((contactRadius + π) / 2) +
      M * (farScale (2 * π + (contactRadius + π) / 2 - 881 / 1000) - farScale (2 * π - 881 / 1000)) := by
    unfold farUpper M
    ring
  rw [hUpper]
  linarith only [hpre, hmid, hpost, hfirst, hsecond, hJoin₁, hJoin₂, hJoin₃, hJoin₄]
end Krzyz.ReferenceFarIntegral
end Replay_ReferenceFarPositive
noncomputable section Replay_ReferenceFarSign
namespace Krzyz.ReferenceFarIntegral
open Set MeasureTheory ReferenceProfile ReferenceTail ReferenceResidual
open scoped Real
theorem integral_clip {a b c : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hzero : EqOn f (fun _ => 0) (Ioo a b))
    (hfg : EqOn f g (Icc b c)) (hg : IntervalIntegrable g volume b c) :
    IntervalIntegrable f volume a c ∧ (∫ x in a..c, f x) = ∫ x in b..c, g x := by
  have hzero' : EqOn f (fun _ => 0) (uIoo a b) := by
    rwa [uIoo_of_le hab]
  have hfg' : EqOn f g (uIoo b c) := by
    rw [uIoo_of_le hbc]
    exact hfg.mono Ioo_subset_Icc_self
  have hi₀ : IntervalIntegrable f volume a b :=
    (intervalIntegrable_congr_uIoo hzero').mpr (intervalIntegrable_const)
  have hi₁ : IntervalIntegrable f volume b c := (intervalIntegrable_congr_uIoo hfg').mpr hg
  have hInt₀ : (∫ x in a..b, f x) = 0 :=
    (intervalIntegral.integral_congr_uIoo hzero').trans (by simp)
  refine ⟨hi₀.trans hi₁, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁, hInt₀, zero_add]
  exact intervalIntegral.integral_congr_uIoo hfg'
theorem active_bounds {β : ℝ} (hβ : |β| ≤ 881 / 1000) :
    β ≤ max β (-contactRadius) ∧ max β (-contactRadius) ≤ 4 * π ∧
      4 * π - β ≤ 27 / 2 := by
  have hβ' := abs_le.mp hβ
  refine ⟨le_max_left _ _, max_le ?_ ?_, ?_⟩
  · linarith only [hβ'.2, Real.pi_gt_d6]
  · linarith only [contactRadius_pos, Real.pi_pos]
  · linarith only [hβ'.1, Real.pi_lt_d6]
theorem continuousOn_shiftedWeight {β p q : ℝ} (hβ : |β| ≤ 881 / 1000)
    (hpq : p ≤ q) (hq : q ≤ 1 / 54) :
    ContinuousOn (fun w => farWeight p q (w - β)) (Icc β (4 * π)) := by
  apply (continuousOn_farWeight hpq hq).comp ((continuous_id.sub continuous_const).continuousOn)
  intro w hw
  exact ⟨sub_nonneg.mpr hw.1, (sub_le_sub_right hw.2 β).trans (active_bounds hβ).2.2⟩
theorem nonneg_shiftedWeight {β p q w : ℝ} (hβ : |β| ≤ 881 / 1000)
    (hpq : p ≤ q) (hq : q ≤ 1 / 54) (hw : w ∈ Icc β (4 * π)) :
    0 ≤ farWeight p q (w - β) := by
  have hd : 0 ≤ w - β := sub_nonneg.mpr hw.1
  have hd' := (sub_le_sub_right hw.2 β).trans (active_bounds hβ).2.2
  have hp := mul_le_mul_of_nonneg_right (hpq.trans hq) hd
  unfold farWeight
  exact div_nonneg (Real.sqrt_nonneg _) (by linarith only [hd', hp])
theorem zero_clip {β w : ℝ} (hw : w ∈ Ioo β (max β (-contactRadius))) :
    w < -contactRadius := by
  by_contra! hn
  exact (not_lt_of_ge (max_le hw.1.le hn)) hw.2
theorem integral_oneSidedLoad_farWeight_neg {β p q : ℝ} (hβ : |β| ≤ 881 / 1000)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 54) :
    (∫ w in β..4 * π, oneSidedLoad w * farWeight p q (w - β)) < 0 := by
  let a := max β (-contactRadius)
  let b : ℝ := 4 * π
  let v := fun w => farWeight p q (w - β)
  let v' := fun w => farWeightSlope p q (w - β)
  have hβa : β ≤ a := (active_bounds hβ).1
  have hab : a ≤ b := (active_bounds hβ).2.1
  have hmax : b - β ≤ 27 / 2 := (active_bounds hβ).2.2
  have hv : ContinuousOn v (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (continuousOn_shiftedWeight hβ hpq hq).mono (Icc_subset_Icc_left hβa)
  have hμ : ContinuousOn missingRay (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_missingRay.mono
      (fun w hw => (le_max_right β (-contactRadius)).trans hw.1)
  have hperiod : IntervalIntegrable periodicLoad volume a b :=
    continuous_periodicLoad.intervalIntegrable a b
  have hprim : ContinuousOn referencePrimitive (uIcc a b) :=
    (continuous_iff_continuousAt.mpr fun w => (hasDerivAt_referencePrimitive w).continuousAt).continuousOn
  have hv' : IntervalIntegrable v' volume a b := by
    have hi := intervalIntegrable_farWeightSlope hpq hq
      (sub_nonneg.mpr hβa) (sub_le_sub_right hab β) hmax
    simpa only [sub_add_cancel] using hi.comp_sub_right β
  have hd (w : ℝ) (hw : w ∈ Ioo (min a b) (max a b)) : HasDerivAt v (v' w) w := by
    rw [min_eq_left hab, max_eq_right hab] at hw
    have hd : 0 < w - β := sub_pos.mpr (hβa.trans_lt hw.1)
    have hq' := mul_le_mul_of_nonneg_right hq hd.le
    have hp' := mul_le_mul_of_nonneg_right hpq hd.le
    have hw' := (sub_le_sub_right hw.2.le β).trans hmax
    exact (hasDerivAt_farWeight (p := p) (q := q) hd (by linarith only [hq', hw'])
      (by linarith only [hq', hp', hw'])).comp w ((hasDerivAt_id' w).sub_const β) |>.congr_deriv (mul_one _)
  have hIBP := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    hprim hv (fun w _ => hasDerivAt_referencePrimitive w) hd hperiod hv'
  rw [intervalIntegral.integral_add (hperiod.mul_continuousOn hv) (hv'.continuousOn_mul hprim)] at hIBP
  have hbzero : referencePrimitive b = 0 := by
    have h := referencePrimitive_nat_mul_period 2
    norm_num [← mul_assoc] at h
    exact h
  have ha_nonneg : 0 ≤ referencePrimitive a * v a := by
    by_cases hc : -contactRadius ≤ β
    · have ha : a = β := max_eq_left hc
      rw [ha]
      simp [v, farWeight]
    · have ha : a = -contactRadius := max_eq_right (le_of_not_ge hc)
      have hC : contactRadius ∈ Icc 0 π :=
        ⟨contactRadius_pos.le, by unfold contactRadius; linarith only [Real.pi_pos]⟩
      have hP : 0 ≤ referencePrimitive a := by
        rw [ha, referencePrimitive_odd]
        exact neg_nonneg.mpr (referencePrimitive_nonpos_of_mem_halfPeriod hC)
      exact mul_nonneg hP (nonneg_shiftedWeight hβ hpq hq ⟨hβa, hab⟩)
  have hupper := periodicPrimitiveTerm_le_farUpper hβ hp hpq hq
  change (∫ x in a..b, (-referencePrimitive x) * v' x) ≤ ReferenceFarCert.farUpper at hupper
  simp_rw [neg_mul] at hupper
  rw [intervalIntegral.integral_neg] at hupper
  have hlower := farLower_le_integral_missingRay hβ hp hpq hq
  change ReferenceFarCert.farLower ≤ ∫ x in a..b, missingRay x * v x at hlower
  have hclip := (integral_clip hβa hab
    (f := fun w => oneSidedLoad w * v w) (g := fun w => (periodicLoad w - missingRay w) * v w)
    (fun w hw => by
      change oneSidedLoad w * v w = 0
      rw [oneSidedLoad, if_neg (not_le.mpr (zero_clip hw)), zero_mul])
    (fun w hw => by
      change oneSidedLoad w * v w = (periodicLoad w - missingRay w) * v w
      rw [oneSidedLoad, if_pos ((le_max_right β (-contactRadius)).trans hw.1)])
    ((continuous_periodicLoad.continuousOn.sub hμ).mul hv).intervalIntegrable).2
  change (∫ w in β..b, oneSidedLoad w * v w) < 0
  rw [hclip]
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (hperiod.mul_continuousOn hv)
    (hμ.intervalIntegrable.mul_continuousOn hv)]
  rw [hbzero, zero_mul, zero_sub] at hIBP
  linarith only [hIBP, ha_nonneg, hupper, hlower,
    ReferenceFarCert.farUpper_lt_cut, ReferenceFarCert.cut_lt_farLower]
theorem integral_spanLoad_farWeight_neg {m : ℕ} (hm : 2 ≤ m) {β p q : ℝ}
    (hβ : |β| ≤ 881 / 1000) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 54) :
    (∫ w in β..4 * π, spanLoad m w * farWeight p q (w - β)) < 0 := by
  let a := max β (-contactRadius)
  let b : ℝ := 4 * π
  let v := fun w => farWeight p q (w - β)
  have hβa : β ≤ a := (active_bounds hβ).1
  have hab : a ≤ b := (active_bounds hβ).2.1
  have hβb := hβa.trans hab
  have hOpp (w : ℝ) (hw : w ≤ b) : -contactRadius ≤ opposite m w := by
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hprod := mul_le_mul_of_nonneg_right hmR Real.pi_pos.le
    unfold b at hw
    unfold opposite
    linarith only [hw, hprod, contactRadius_pos]
  have hμ : ContinuousOn missingRay (Icc a b) := continuousOn_missingRay.mono
    (fun _ (hw : _ ∈ Icc a b) => (le_max_right β (-contactRadius)).trans hw.1)
  have hμ' : ContinuousOn (fun w => missingRay (opposite m w)) (Icc a b) := by
    apply continuousOn_missingRay.comp
      ((continuous_const.sub continuous_id).continuousOn : ContinuousOn (opposite m) (Icc a b))
    exact fun w hw => hOpp w hw.2
  have hv := (continuousOn_shiftedWeight hβ hpq hq).mono (Icc_subset_Icc_left hβa)
  have hcont := continuous_periodicLoad.continuousOn.sub hμ
  have hone : IntervalIntegrable (fun w => (periodicLoad w - missingRay w) * v w) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hcont.mul hv
  have htwo : IntervalIntegrable (fun w => (periodicLoad w - missingRay w - missingRay (opposite m w)) * v w)
      volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (hcont.sub hμ').mul hv
  have hone' := (integral_clip hβa hab (f := fun w => oneSidedLoad w * v w)
    (fun w hw => by
      change oneSidedLoad w * v w = 0
      rw [oneSidedLoad, if_neg (not_le.mpr (zero_clip hw)), zero_mul])
    (fun w hw => by
      change oneSidedLoad w * v w = (periodicLoad w - missingRay w) * v w
      rw [oneSidedLoad, if_pos ((le_max_right β (-contactRadius)).trans hw.1)]) hone).1
  have htwo' := (integral_clip hβa hab (f := fun w => spanLoad m w * v w)
    (fun w hw => by
      change spanLoad m w * v w = 0
      rw [spanLoad, if_neg (fun h => (not_le.mpr (zero_clip hw)) h.1), zero_mul])
    (fun w hw => by
      change spanLoad m w * v w = (periodicLoad w - missingRay w - missingRay (opposite m w)) * v w
      rw [spanLoad_eq_periodic_sub_tails ((le_max_right β (-contactRadius)).trans hw.1)
        (hOpp w hw.2)]) htwo).1
  have hcomp := intervalIntegral.integral_mono_on hβb htwo' hone' (fun w hw =>
    mul_le_mul_of_nonneg_right (spanLoad_le_oneSided (hOpp w hw.2))
      (nonneg_shiftedWeight hβ hpq hq hw))
  exact hcomp.trans_lt (integral_oneSidedLoad_farWeight_neg hβ hp hpq hq)
theorem integral_reflectedSpanLoad_farWeight_neg {m : ℕ} (hm : 2 ≤ m) {β p q : ℝ}
    (hβ : |β| ≤ 881 / 1000) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 54) :
    (∫ w in β..4 * π, spanLoad m (opposite m w) * farWeight p q (w - β)) < 0 := by
  simp_rw [spanLoad_opposite]
  exact integral_spanLoad_farWeight_neg hm hβ hp hpq hq
theorem integral_rightSpanLoad_farWeight_neg {m : ℕ} (hm : 2 ≤ m) {β p q : ℝ}
    (hβ : |β| ≤ 881 / 1000) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 54) :
    (∫ z in opposite m (4 * π)..opposite m β,
      spanLoad m z * farWeight p q (opposite m z - β)) < 0 := by
  let f := fun z => spanLoad m z * farWeight p q (opposite m z - β)
  have h := intervalIntegral.integral_comp_sub_left (a := β) (b := 4 * π) f (2 * (m : ℝ) * π)
  change (∫ w in β..4 * π, spanLoad m (opposite m w) *
    farWeight p q (opposite m (opposite m w) - β)) =
    (∫ z in opposite m (4 * π)..opposite m β, f z) at h
  have hop (w : ℝ) : opposite m (opposite m w) = w := opposite_involution m w
  simp_rw [hop] at h
  rw [← h]
  exact integral_reflectedSpanLoad_farWeight_neg hm hβ hp hpq hq
theorem integral_rightSpanLoad_middleWeight_neg {m : ℕ} (hm : 9 ≤ m) {α β s : ℝ}
    (hα : |α| ≤ 881 / 1000) (hβ : |β| ≤ 881 / 1000) (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    (∫ z in opposite m (4 * π)..opposite m β,
      spanLoad m z * MiddleBlock.weight (2 * (m : ℝ) * π - α - β) s (z - α)) < 0 := by
  let ℓ := 2 * (m : ℝ) * π - α - β
  let S := ℓ * (1 + s)
  let p := 2 * s / S
  let q := 1 / ℓ
  have hmR : (9 : ℝ) ≤ m := by exact_mod_cast hm
  have hmπ := mul_le_mul_of_nonneg_right hmR Real.pi_pos.le
  have hα' := (abs_le.mp hα).2
  have hβ' := (abs_le.mp hβ).2
  have hℓ : 54 < ℓ := by unfold ℓ; linarith only [hmπ, hα', hβ', Real.pi_gt_d6]
  have hℓ₀ : 0 < ℓ := by linarith only [hℓ]
  have hS : 0 < S := by unfold S; positivity
  have hp : 0 ≤ p := by unfold p; positivity
  have hpq : p ≤ q := by
    unfold p q
    apply (div_le_div_iff₀ hS hℓ₀).mpr
    unfold S
    nlinarith only [mul_nonneg hℓ₀.le (sub_nonneg.mpr hs₁)]
  have hq : q ≤ 1 / 54 := one_div_le_one_div_of_le (by norm_num) hℓ.le
  have hneg := integral_rightSpanLoad_farWeight_neg (show 2 ≤ m by omega) hβ hp hpq hq
  have hends : opposite m (4 * π) ≤ opposite m β := by
    unfold opposite
    linarith only [hβ', Real.pi_gt_d6]
  have hcongr : (∫ z in opposite m (4 * π)..opposite m β,
      spanLoad m z * MiddleBlock.weight ℓ s (z - α)) =
      ∫ z in opposite m (4 * π)..opposite m β,
        (spanLoad m z * farWeight p q (opposite m z - β)) / S := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hends] at hz
    have h₁ : opposite m z - β ≤ ℓ := by
      have hz₀ := hz.1
      unfold opposite at hz₀ ⊢
      unfold ℓ
      linarith only [hz₀, hmπ, hα', Real.pi_pos, Real.pi_gt_d6]
    have h₂ : ℓ - (opposite m z - β) = z - α := by unfold ℓ opposite; ring
    have hW : MiddleBlock.weight ℓ s (z - α) = farWeight p q (opposite m z - β) / S := by
      rw [← h₂]
      exact middleWeight_reflect hℓ₀ h₁ hs
    change spanLoad m z * MiddleBlock.weight ℓ s (z - α) =
      (spanLoad m z * farWeight p q (opposite m z - β)) / S
    rw [hW]
    exact (mul_div_assoc (spanLoad m z) (farWeight p q (opposite m z - β)) S).symm
  change (∫ z in opposite m (4 * π)..opposite m β,
    spanLoad m z * MiddleBlock.weight ℓ s (z - α)) < 0
  rw [hcongr, intervalIntegral.integral_div]
  exact div_neg_of_neg_of_pos hneg hS
end Krzyz.ReferenceFarIntegral
end Replay_ReferenceFarSign
noncomputable section Replay_ReferenceLargeSpan
namespace Krzyz.ReferenceNear
open MeasureTheory Set ReferenceProfile ReferenceResidual
open scoped Real
end Krzyz.ReferenceNear
end Replay_ReferenceLargeSpan
noncomputable section Replay_ReferenceNearComputed
namespace Krzyz.ReferenceNear
open Set MeasureTheory ReferenceProfile ReferenceResidual ReferenceRangeMaximum
open scoped Real
inductive OffsetPlan
  | leaf (quotients : EndpointPartition)
  | branch (middle : ℤ) (left right : OffsetPlan)
end Krzyz.ReferenceNear
end Replay_ReferenceNearComputed
noncomputable section Replay_ReferenceSpanComparison
namespace Krzyz.ReferenceFiniteAngular
open MeasureTheory Set ReferenceNear ReferenceResidual
open scoped Real
theorem cosine_substitution_minus (b : ℝ → ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (∫ t in (-1 : ℝ)..1, b t * (√(1 - t ^ 2) / (1 + s * t))) =
      ∫ θ in 0..π, b (Real.cos θ) * angularWeight (-Real.cos θ) s := by
  let f := fun t : ℝ => b t * (√(1 - t ^ 2) / (1 + s * t))
  let g := fun θ : ℝ => b (Real.cos θ) * angularWeight (-Real.cos θ) s
  have hab := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  simp only [neg_neg] at hab
  have hrev := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) g π
  rw [sub_self, sub_zero] at hrev
  change (∫ t in (-1 : ℝ)..1, f t) = ∫ θ in 0..π, g θ
  rw [← hab, ← hrev]
  calc
    _ = ∫ t in (-1 : ℝ)..1, b (-t) * (√(1 - t ^ 2) / (1 - s * t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [f, neg_sq, mul_neg, sub_eq_add_neg]
    _ = ∫ θ in 0..π, b (-Real.cos θ) * angularWeight (Real.cos θ) s :=
      cosine_substitution (fun t => b (-t)) hs
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [g, Real.cos_pi_sub, neg_neg]
theorem physical_weight_eq {ℓ s t : ℝ} (hℓ : 0 < ℓ) (hs : s ∈ Icc 0 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    MiddleBlock.weight ℓ s (ℓ * (1 + t) / 2) = (√(1 - t ^ 2) / (1 + s * t)) / (2 * √ℓ) := by
  have hd : 0 ≤ ℓ * (1 + t) / 2 := by
    have ht' : 0 ≤ 1 + t := by linarith only [ht.1]
    positivity
  have hD : 0 < 1 + s * t := by
    rcases lt_or_eq_of_le hs.1 with hpos | hzero
    · linarith only [mul_lt_mul_of_pos_left ht.1 hpos, hs.2]
    · norm_num [← hzero]
  have hprod : (ℓ * (1 + t) / 2) * (1 - (ℓ * (1 + t) / 2) / ℓ) = (ℓ / 4) * (1 - t ^ 2) := by
    field_simp [hℓ.ne']
    ring
  have hden : ℓ * (1 - s) + 2 * s * (ℓ * (1 + t) / 2) = ℓ * (1 + s * t) := by ring
  have hsqrt4 : √(4 : ℝ) = 2 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
  rw [MiddleBlock.weight, ← Real.sqrt_mul hd, hprod,
    Real.sqrt_mul (by positivity : 0 ≤ ℓ / 4), Real.sqrt_div hℓ.le, hsqrt4, hden]
  calc
    _ = (√ℓ / ℓ) * (√(1 - t ^ 2) / (1 + s * t)) / 2 := by field_simp [hℓ.ne', hD.ne']
    _ = _ := by
      rw [Real.sqrt_div_self']
      field_simp [(Real.sqrt_pos.mpr hℓ).ne', hD.ne']
theorem momentMinus_eq_physical {m : ℕ} (hm : 2 ≤ m) {α β s : ℝ}
    (hα : |α| ≤ 9 * π / 32) (hβ : |β| ≤ 9 * π / 32) (hs : s ∈ Icc 0 1) :
    momentMinus m α β s = 2 * radius m α β * √(spanLength m α β) *
      (∫ z in α..opposite m β, spanLoad m z * MiddleBlock.weight (spanLength m α β) s (z - α)) := by
  let r := radius m α β
  let c := (m : ℝ) * π + (α - β) / 2
  let ℓ := spanLength m α β
  let f (z : ℝ) := spanLoad m z * MiddleBlock.weight ℓ s (z - α)
  let g (t : ℝ) := spanLoad m (position m α β t) * (√(1 - t ^ 2) / (1 + s * t))
  have hr : 0 < r := radius_pos_of_offsets hm hα hβ
  have he : ℓ = 2 * r := by unfold ℓ r spanLength radius; ring
  have hℓ : 0 < ℓ := by rw [he]; positivity
  have ha : r * (-1 : ℝ) + c = α := by unfold r c radius; ring
  have hb : r * 1 + c = opposite m β := by unfold r c radius opposite; ring
  have hsub := intervalIntegral.smul_integral_comp_mul_add (a := (-1 : ℝ)) (b := 1) f r c
  rw [ha, hb, smul_eq_mul] at hsub
  have hfun (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : f (r * t + c) = (2 * √ℓ)⁻¹ * g t := by
    have hz : r * t + c = position m α β t := by unfold r c position; ring
    have hd : r * t + c - α = ℓ * (1 + t) / 2 := by rw [he]; unfold r c radius; ring
    unfold f g
    rw [hd, hz, physical_weight_eq hℓ hs ht]
    ring
  have hI : (∫ t in (-1 : ℝ)..1, f (r * t + c)) = (2 * √ℓ)⁻¹ * (∫ t in (-1 : ℝ)..1, g t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hfun
  rw [hI] at hsub
  have hscale : 2 * r * √ℓ * (r * (2 * √ℓ)⁻¹) = r ^ 2 := by
    field_simp [(Real.sqrt_pos.mpr hℓ).ne']
  unfold momentMinus
  rw [← cosine_substitution_minus (fun t => spanLoad m (position m α β t)) hs]
  change r ^ 2 * (∫ t in (-1 : ℝ)..1, g t) = 2 * r * √ℓ * (∫ z in α..opposite m β, f z)
  rw [← hsub]
  calc
    _ = (2 * r * √ℓ * (r * (2 * √ℓ)⁻¹)) * (∫ t in (-1 : ℝ)..1, g t) := by rw [hscale]
    _ = _ := by ring
end Krzyz.ReferenceFiniteAngular
end Replay_ReferenceSpanComparison
section Replay_AnalyticConclusion
namespace Krzyz.Proofs
open Set Krzyz.ReferenceNear Krzyz.ReferenceFiniteAngular
end Krzyz.Proofs
end Replay_AnalyticConclusion
noncomputable section Replay_November28Certificates
namespace Krzyz.Proofs.November28
open Set MeasureTheory ReferenceFiniteAngular ReferenceNear ReferenceResidual
open scoped Real
end Krzyz.Proofs.November28
end Replay_November28Certificates
section Replay_November28AnalyticProof
namespace Krzyz.Proofs.November28
open Set ReferenceFiniteAngular
open scoped Real
end Krzyz.Proofs.November28
end Replay_November28AnalyticProof
