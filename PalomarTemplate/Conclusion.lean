module

public import Krzyz.SpanBounds

/-! # Poisson representation, finite spans and the coefficient theorem -/

@[expose] public section

set_option maxHeartbeats 1600000

-- Source file: KrzyzPoissonProfile.lean
section Source_KrzyzPoissonProfile

namespace Krzyz.HandEstimates
open Complex
open scoped NNReal
noncomputable def profileStep (z u : ℂ) : ℂ := z + 2 * Complex.arctan u
noncomputable def cayley (u : ℂ) : ℂ := (1 + u*I) / (1 - u*I)
theorem cayley_im (u : ℂ) : (cayley u).im = 2*u.re / normSq (1-u*I) := by
  simp only [cayley, Complex.div_im, add_re, add_im, sub_re, sub_im, one_re, one_im,
    mul_I_re, mul_I_im]
  ring
theorem cayley_re (u : ℂ) :
    (cayley u).re = (1-u.re^2-u.im^2) / normSq (1-u*I) := by
  simp only [cayley, Complex.div_re, add_re, add_im, sub_re, sub_im, one_re, one_im,
    mul_I_re, mul_I_im]
  ring
theorem cayley_ne {u : ℂ} (hu : 0 < u.re) : 1+u*I ≠ 0 ∧ 1-u*I ≠ 0 := by
  constructor <;> intro heq <;> have h := congrArg Complex.im heq <;>
    simp at h <;> linarith
theorem half_pi_gt_one : 1 < Real.pi/2 := by linarith only [Real.pi_gt_three]
theorem arctan_re_arg (u : ℂ) : (Complex.arctan u).re = (cayley u).arg/2 := by
  change (-I/2 * (log (cayley u))).re = _
  norm_num [Complex.mul_re, Complex.div_re, Complex.div_im, Complex.log_im]
  ring
theorem arctan_im_log (u : ℂ) : (Complex.arctan u).im = -Real.log ‖cayley u‖/2 := by
  change (-I/2 * (log (cayley u))).im = _
  norm_num [Complex.mul_im, Complex.div_re, Complex.div_im, Complex.log_re]
  ring
theorem profile_arctan_im_nonneg {u : ℂ} (hre : 0 < u.re) (him : 0 ≤ u.im) :
    0 ≤ (Complex.arctan u).im := by
  obtain ⟨hn, hd⟩ := cayley_ne hre
  have hnorm : ‖(1 : ℂ)+u*I‖ ≤ ‖(1 : ℂ)-u*I‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, add_im, sub_re,
      sub_im, one_re, one_im, mul_I_re, mul_I_im]
    nlinarith only [him]
  have hw : ‖cayley u‖ ≤ 1 := by
    rw [cayley, norm_div]
    exact (div_le_one (norm_pos_iff.mpr hd)).2 hnorm
  rw [arctan_im_log]
  linarith only [Real.log_nonpos (norm_nonneg _) hw]
theorem profile_arctan_re {u : ℂ} (hu : Real.pi/2 ≤ u.re) :
    Real.pi/4 < (Complex.arctan u).re := by
  have hre : 1 < u.re := half_pi_gt_one.trans_le hu
  have hd := Complex.normSq_pos.mpr (cayley_ne (by linarith only [hre])).2
  have him : 0 < (cayley u).im := by rw [cayley_im]; exact div_pos (by linarith only [hre]) hd
  have hneg : (cayley u).re < 0 := by
    rw [cayley_re]
    exact div_neg_of_neg_of_pos (by nlinarith only [sq_nonneg (u.re-1), sq_nonneg u.im, hre]) hd
  have harg : Real.pi/2 < (cayley u).arg := by
    apply lt_of_not_ge
    intro h
    rcases Complex.arg_le_pi_div_two_iff.mp h with hr | hi <;> linarith
  rw [arctan_re_arg]
  linarith only [harg]
theorem profileStep_maps_halfPlane {z u : ℂ} (hz : 0 ≤ z.re) (hu : Real.pi/2 ≤ u.re) :
    Real.pi/2 ≤ (profileStep z u).re := by
  have hr := profile_arctan_re hu
  simpa only [profileStep, two_mul, add_re] using
    (show Real.pi/2 ≤ z.re+((Complex.arctan u).re+(Complex.arctan u).re) by linarith only [hz, hr])
theorem profile_norm_square (u : ℂ) :
    ‖(1 : ℂ)+u^2‖^2 = (1+u.re^2)^2 + 2*(u.re^2-1)*u.im^2 + u.im^4 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [pow_two, add_re, add_im, Complex.mul_re, Complex.mul_im, one_re, one_im]
  ring
theorem profile_deriv_bound {u : ℂ} (hu : Real.pi/2 ≤ u.re) :
    ‖(2 : ℂ)/(1+u^2)‖ ≤ 2/(1+(Real.pi/2)^2) := by
  have hre := half_pi_gt_one.trans_le hu
  have hre2 : 0 ≤ u.re^2-1 := by nlinarith only [hre, sq_nonneg (u.re-1)]
  have hnorm : 1+u.re^2 ≤ ‖(1 : ℂ)+u^2‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).1
    rw [profile_norm_square]
    nlinarith only [mul_nonneg hre2 (sq_nonneg u.im), sq_nonneg (u.im^2)]
  have hπ : (Real.pi/2)^2 ≤ u.re^2 := (sq_le_sq₀ (by positivity) (by linarith only [hre])).2 hu
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hπ, hnorm])
theorem profile_constant_lt_one : 2/(1+(Real.pi/2)^2) < 1 := by
  apply (div_lt_one (by positivity)).2
  nlinarith only [half_pi_gt_one, sq_nonneg (Real.pi/2-1)]
noncomputable def profileLipschitzConstant : ℝ≥0 :=
  ⟨2/(1+(Real.pi/2)^2), by positivity⟩
theorem profileStep_hasDerivAt (z : ℂ) {u : ℂ} (hu : 0 < u.re) :
    HasDerivAt (profileStep z) (2/(1+u^2)) u := by
  obtain ⟨hn, hd⟩ := cayley_ne hu
  have hi : 0 < (cayley u).im := by
    rw [cayley_im]
    exact div_pos (by linarith only [hu]) (Complex.normSq_pos.mpr hd)
  have hslit := Complex.mem_slitPlane_iff.mpr (Or.inr hi.ne')
  have hp : HasDerivAt (fun w : ℂ => 1+w*I) I u := by
    simpa using (((hasDerivAt_id u).mul_const I).const_add 1)
  have hq : HasDerivAt (fun w : ℂ => 1-w*I) (-I) u := by
    simpa using (((hasDerivAt_id u).mul_const I).const_sub 1)
  have hm : HasDerivAt cayley (2*I/(1-u*I)^2) u := by
    have raw := hp.div hq hd
    have heq : I*(1-u*I)-(1+u*I)*(-I) = 2*I := by ring
    change HasDerivAt cayley ((I*(1-u*I)-(1+u*I)*(-I))/(1-u*I)^2) u at raw
    rwa [heq] at raw
  have hprod : (1+u*I)*(1-u*I) = 1+u^2 := calc
    _ = 1-u^2*I^2 := by ring
    _ = _ := by rw [I_sq]; ring
  have hfactor : -I*(2*I/(1-u*I)^2 / cayley u) = 2/(1+u^2) := calc
    _ = (-2*I^2)/((1+u*I)*(1-u*I)) := by unfold cayley; field_simp [hn,hd]
    _ = _ := by rw [I_sq, hprod]; ring
  have hs := ((hm.clog hslit).const_mul (-I)).const_add z
  have hfun : profileStep z = fun w => z + -I * log (cayley w) := by
    funext w
    unfold profileStep Complex.arctan cayley
    ring
  rwa [hfun, ← hfactor]
theorem profileStep_lipschitz (z : ℂ) : LipschitzOnWith profileLipschitzConstant (profileStep z)
    {u : ℂ | Real.pi/2 ≤ u.re} := by
  have hc : Convex ℝ {u : ℂ | Real.pi/2 ≤ u.re} :=
    convex_halfSpace_ge (.mk Complex.add_re Complex.smul_re) _
  exact hc.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun u hu => (profileStep_hasDerivAt z (lt_of_lt_of_le (by positivity) hu)).hasDerivWithinAt)
    (fun u hu => show ‖(2 : ℂ)/(1+u^2)‖ ≤ 2/(1+(Real.pi/2)^2) from profile_deriv_bound hu)
theorem profile_restrict_contracts {z : ℂ} {S : Set ℂ}
    (hsub : S ⊆ {u : ℂ | Real.pi/2 ≤ u.re}) (hm : Set.MapsTo (profileStep z) S S) :
    ContractingWith profileLipschitzConstant (hm.restrict (profileStep z) S S) :=
  ⟨profile_constant_lt_one, fun x y => profileStep_lipschitz z (hsub x.property) (hsub y.property)⟩
theorem profile_fixedPoint {z : ℂ} (hz : 0 ≤ z.re) :
    ∃! u : ℂ, Real.pi/2 ≤ u.re ∧ profileStep z u = u := by
  let S : Set ℂ := {u | Real.pi/2 ≤ u.re}
  have hs : IsClosed S := isClosed_le continuous_const Complex.continuous_re
  have hmap : Set.MapsTo (profileStep z) S S := fun _ hu => profileStep_maps_halfPlane hz hu
  let f : S → S := hmap.restrict (profileStep z) S S
  have hcontr : ContractingWith profileLipschitzConstant f := profile_restrict_contracts (fun _ hx => hx) hmap
  letI : CompleteSpace S := hs.completeSpace_coe
  letI : Nonempty S := ⟨⟨(Real.pi/2 : ℝ), by change Real.pi/2 ≤ _; simp⟩⟩
  let w := hcontr.fixedPoint f
  refine ⟨(w : ℂ), ⟨w.property, congrArg Subtype.val hcontr.fixedPoint_isFixedPt⟩, ?_⟩
  intro u hu
  exact congrArg Subtype.val (hcontr.fixedPoint_unique (x := ⟨u,hu.1⟩) (Subtype.ext hu.2))
theorem profile_fixedPoint_im_ge {z u : ℂ} (hz : 0 ≤ z.re) (hzi : 0 ≤ z.im)
    (hu : Real.pi/2 ≤ u.re) (hfix : profileStep z u = u) : z.im ≤ u.im := by
  let S : Set ℂ := {w | Real.pi/2 ≤ w.re} ∩ {w | z.im ≤ w.im}
  have hclosed : IsClosed S := (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le continuous_const Complex.continuous_im)
  have hmap : Set.MapsTo (profileStep z) S S := by
    intro w hw
    have hpos : 0 < w.re := lt_of_lt_of_le (by positivity) hw.1
    refine ⟨profileStep_maps_halfPlane hz hw.1, ?_⟩
    change z.im ≤ (profileStep z w).im
    simpa only [profileStep, two_mul, add_im] using
      (show z.im ≤ z.im+((Complex.arctan w).im+(Complex.arctan w).im) by
        linarith only [profile_arctan_im_nonneg hpos (hzi.trans hw.2)])
  have hcontr := profile_restrict_contracts (S := S) (fun _ hw => hw.1) hmap
  have hstart : (⟨Real.pi/2,z.im⟩ : ℂ) ∈ S := by
    change Real.pi/2 ≤ Real.pi/2 ∧ z.im ≤ z.im
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨w,hw,hfw,_,_⟩ := ContractingWith.exists_fixedPoint' hclosed.isComplete hmap hcontr
    hstart (edist_ne_top _ _)
  have heq : u = w := (profile_fixedPoint hz).unique ⟨hu,hfix⟩ ⟨hw.1,hfw⟩
  rw [heq]
  exact show z.im ≤ w.im from hw.2
theorem profile_density_pos {v : ℝ} {u : ℂ} (hv : 0 < v)
    (hu : Real.pi/2 ≤ u.re) (hfix : profileStep (v*I) u = u) :
    0 < -2*((2 : ℂ)/(1+u^2)).im := by
  have hz : 0 ≤ (v*I).re := by simp
  have hzi : 0 ≤ (v*I).im := by simpa using hv.le
  have hvi := profile_fixedPoint_im_ge hz hzi hu hfix
  have hui : 0 < u.im := hv.trans_le (by simpa using hvi)
  have hur : 0 < u.re := lt_of_lt_of_le (by positivity) hu
  have hdenIm : 0 < (1+u^2).im := by
    simp only [pow_two, add_im, one_im, Complex.mul_im]
    nlinarith only [mul_pos hur hui]
  have hden : 0 < Complex.normSq (1+u^2) := Complex.normSq_pos.mpr (fun h => by
    rw [h] at hdenIm; simp at hdenIm)
  have hnegative : ((2 : ℂ)/(1+u^2)).im < 0 := by
    rw [Complex.div_im, show (2 : ℂ).im = 0 by norm_num, show (2 : ℂ).re = 2 by norm_num,
      zero_mul, zero_div, zero_sub]
    exact neg_neg_of_pos (div_pos (mul_pos (by norm_num) hdenIm) hden)
  linarith only [hnegative]
end Krzyz.HandEstimates

end Source_KrzyzPoissonProfile

-- Source file: KrzyzPoissonContinuation.lean
section Source_KrzyzPoissonContinuation

namespace Krzyz.HandEstimates
open Complex Filter
open scoped Topology ComplexConjugate
noncomputable def exteriorRoot (z : ℂ) : ℂ :=
  if hz : 0 ≤ z.re then (profile_fixedPoint hz).choose else 0
theorem exteriorRoot_spec {z : ℂ} (hz : 0 ≤ z.re) :
    Real.pi/2 ≤ (exteriorRoot z).re ∧ profileStep z (exteriorRoot z) = exteriorRoot z := by
  unfold exteriorRoot
  rw [dif_pos hz]
  exact (profile_fixedPoint hz).choose_spec.1
theorem exteriorRoot_re_gt {z : ℂ} (hz : 0 ≤ z.re) :
    z.re+Real.pi/2 < (exteriorRoot z).re := by
  obtain ⟨hr,hfix⟩ := exteriorRoot_spec hz
  have h := congrArg Complex.re hfix
  simp only [profileStep, two_mul, add_re] at h
  linarith only [h, profile_arctan_re hr]
noncomputable def exteriorParam (u : ℂ) : ℂ := u - profileStep 0 u
theorem param_eq_iff {u z : ℂ} : exteriorParam u = z ↔ profileStep z u = u := by
  simp only [exteriorParam, profileStep, zero_add, sub_eq_iff_eq_add]
  exact eq_comm
theorem param_deriv {u : ℂ} (hu : 0 < u.re) :
    HasDerivAt exteriorParam (1-2/(1+u^2)) u :=
  (hasDerivAt_id u).sub (profileStep_hasDerivAt 0 hu)
theorem exteriorRoot_analytic_extension {z : ℂ} (hz : 0 ≤ z.re) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ w in 𝓝 z, 0 ≤ w.re → g w = exteriorRoot w := by
  let u := exteriorRoot z
  have hspec := exteriorRoot_spec hz
  have hu : Real.pi/2 < u.re := by linarith only [exteriorRoot_re_gt hz, hz]
  have hp : exteriorParam u = z := param_eq_iff.mpr hspec.2
  have hdiff : DifferentiableOn ℂ exteriorParam {w : ℂ | 0 < w.re} :=
    fun _ hw => (param_deriv hw).differentiableAt.differentiableWithinAt
  have ha := hdiff.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show 0 < u.re by linarith only [hu, Real.pi_pos]))
  have hne : deriv exteriorParam u ≠ 0 := by
    rw [(param_deriv (show 0 < u.re by linarith only [hu, Real.pi_pos])).deriv]
    intro he
    have hval : (2 : ℂ)/(1+u^2) = 1 := (sub_eq_zero.mp he).symm
    have hbound := profile_deriv_bound hspec.1
    change ‖(2 : ℂ)/(1+u^2)‖ ≤ _ at hbound
    rw [hval,norm_one] at hbound
    linarith only [hbound, profile_constant_lt_one]
  let g := ha.hasStrictDerivAt.localInverse _ _ _ hne
  have hga : AnalyticAt ℂ g z := hp ▸ ha.analyticAt_localInverse hne
  have hg0 : g z = u := by
    rw [← hp]
    exact HasStrictFDerivAt.localInverse_apply_image ..
  have hright : ∀ᶠ w in 𝓝 z, exteriorParam (g w) = w :=
    hp ▸ ha.hasStrictDerivAt.eventually_right_inverse (hf' := hne)
  have hclose : ∀ᶠ w in 𝓝 z, Real.pi/2 < (g w).re :=
    continuousAt_const.eventually_lt (Complex.continuous_re.continuousAt.comp hga.continuousAt)
      (by rwa [hg0])
  refine ⟨g, hga, ?_⟩
  filter_upwards [hright,hclose] with w hw hwre hwz
  exact (profile_fixedPoint hwz).unique ⟨hwre.le, param_eq_iff.mp hw⟩ (exteriorRoot_spec hwz)
theorem profile_arctan_conj {u : ℂ} (hu : 0 < u.re) :
    Complex.arctan (conj u) = conj (Complex.arctan u) := by
  let w := (1+u*I)/(1-u*I)
  have hd : 1-u*I ≠ 0 := by
    intro h
    have hm := congrArg Complex.im h
    simp at hm
    linarith
  have him : 0 < w.im := calc
    0 < 2*u.re / normSq (1-u*I) := div_pos (by linarith only [hu]) (Complex.normSq_pos.mpr hd)
    _ = w.im := by
      simp only [w, Complex.div_im, add_re, add_im, sub_re, sub_im, one_re, one_im,
        mul_I_re, mul_I_im]
      ring
  have hw : w.arg ≠ Real.pi := fun he => him.ne' (Complex.arg_eq_pi_iff.mp he).2
  have hwc : (conj w).arg ≠ Real.pi := by
    intro he
    have h := (Complex.arg_eq_pi_iff.mp he).2
    rw [Complex.conj_im] at h
    linarith
  have hq : (1+(conj u)*I)/(1-(conj u)*I) = (conj w)⁻¹ := by
    simp only [w, map_div₀, map_add, map_sub, map_mul, map_one, Complex.conj_I, mul_neg,
      sub_neg_eq_add, ← sub_eq_add_neg, inv_div]
  change -I/2 * log ((1+(conj u)*I)/(1-(conj u)*I)) = conj (-I/2 * log w)
  rw [hq, Complex.log_inv _ hwc, Complex.log_conj _ hw]
  simp only [map_mul, map_div₀, map_neg, Complex.conj_I, neg_neg, map_ofNat]
  ring
theorem exteriorRoot_conj {z : ℂ} (hz : 0 ≤ z.re) :
    exteriorRoot (conj z) = conj (exteriorRoot z) := by
  obtain ⟨hr,hfix⟩ := exteriorRoot_spec hz
  have hpos : 0 < (exteriorRoot z).re := lt_of_lt_of_le (by positivity) hr
  apply (profile_fixedPoint (z := conj z) (by simpa using hz)).unique (exteriorRoot_spec (by simpa using hz))
  refine ⟨by simpa using hr, ?_⟩
  have h := congrArg conj hfix
  simpa only [profileStep, map_add, map_mul, map_ofNat, profile_arctan_conj hpos] using h
noncomputable def exteriorProfile (z : ℂ) : ℂ := 2/(1+(exteriorRoot z)^2)
theorem exteriorProfile_denom_ne {z : ℂ} (hz : 0 ≤ z.re) : 1+(exteriorRoot z)^2 ≠ 0 := by
  have hpos : 0 < (exteriorRoot z).re := lt_of_lt_of_le (by positivity) (exteriorRoot_spec hz).1
  intro h
  have hsq : (exteriorRoot z)^2 = Complex.I^2 := by rw [Complex.I_sq]; linear_combination h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he <;> rw [he] at hpos <;> simp at hpos
theorem exteriorProfile_analytic_extension {z : ℂ} (hz : 0 ≤ z.re) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧
      ∀ᶠ w in 𝓝 z, 0 ≤ w.re → G w = exteriorProfile w := by
  obtain ⟨g,ha,h⟩ := exteriorRoot_analytic_extension hz
  have hg : g z = exteriorRoot z := h.self_of_nhds hz
  refine ⟨fun w => 2/(1+(g w)^2), analyticAt_const.div (analyticAt_const.add (ha.pow 2)) ?_, ?_⟩
  · change 1+(g z)^2 ≠ 0
    rw [hg]
    exact exteriorProfile_denom_ne hz
  · filter_upwards [h] with w hw hwz
    rw [hw hwz,exteriorProfile]
theorem exteriorProfile_differentiableOn :
    DifferentiableOn ℂ exteriorProfile {z : ℂ | 0 ≤ z.re} := by
  intro z hz
  obtain ⟨g,ha,h⟩ := exteriorProfile_analytic_extension hz
  apply ha.differentiableAt.differentiableWithinAt.congr_of_eventuallyEq_of_mem _ hz
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [h] with w hw hwz
  exact (hw hwz).symm
theorem exteriorProfile_density_pos {v : ℝ} (hv : 0 < v) :
    0 < -2*(exteriorProfile (v*I)).im := by
  obtain ⟨hr,hfix⟩ := exteriorRoot_spec (z := v*I) (by simp)
  exact profile_density_pos hv hr hfix
theorem exteriorProfile_conj {z : ℂ} (hz : 0 ≤ z.re) :
    exteriorProfile (conj z) = conj (exteriorProfile z) := by
  simp only [exteriorProfile, exteriorRoot_conj hz, map_div₀, map_add, map_one, map_pow, map_ofNat]
theorem exteriorRoot_norm_ge {z : ℂ} (hz : 0 ≤ z.re) : ‖z‖ ≤ ‖exteriorRoot z‖ := by
  obtain ⟨hr,hfix⟩ := exteriorRoot_spec hz
  have hre : z.re ≤ (exteriorRoot z).re := by linarith only [exteriorRoot_re_gt hz, Real.pi_pos]
  have hresq := (sq_le_sq₀ hz (hz.trans hre)).2 hre
  have hisq : z.im^2 ≤ (exteriorRoot z).im^2 := by
    by_cases hi : 0 ≤ z.im
    · have h := profile_fixedPoint_im_ge hz hi hr hfix
      exact (sq_le_sq₀ hi (hi.trans h)).2 h
    · have hci : 0 ≤ (conj z).im := by simp only [conj_im]; linarith only [hi]
      obtain ⟨hcr,hcf⟩ := exteriorRoot_spec (z := conj z) (by simpa using hz)
      have h := profile_fixedPoint_im_ge (by simpa using hz) hci hcr hcf
      rw [exteriorRoot_conj hz, conj_im, conj_im] at h
      have hnon : 0 ≤ -z.im := by linarith only [hi]
      simpa only [neg_sq] using ((sq_le_sq₀ hnon (hnon.trans h)).2 h)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  nlinarith only [hresq,hisq]
theorem exteriorProfile_decay {z : ℂ} (hz : 0 ≤ z.re) (hr : 1 < ‖z‖) :
    ‖exteriorProfile z‖ ≤ 2/(‖z‖^2-1) := by
  have hp : 0 < ‖z‖^2-1 := by nlinarith only [hr, sq_nonneg (‖z‖-1)]
  have hnorm := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (exteriorRoot_norm_ge hz)
  have hsum : ‖exteriorRoot z‖^2 ≤ ‖1+(exteriorRoot z)^2‖ + 1 := by
    have h := norm_sub_le (1+(exteriorRoot z)^2) (1 : ℂ)
    simpa only [add_sub_cancel_left, Complex.norm_pow, norm_one] using h
  rw [exteriorProfile,norm_div,show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact div_le_div_of_nonneg_left (by norm_num) hp (by linarith only [hnorm,hsum])
end Krzyz.HandEstimates

end Source_KrzyzPoissonContinuation

-- Source file: KrzyzHalfPlaneIntegral.lean
section Source_KrzyzHalfPlaneIntegral

namespace Krzyz.HandEstimates
open Complex Set Filter MeasureTheory
open scoped Interval Topology
theorem vertical_rect_bound {H : ℂ → ℂ} {R C : ℝ} (hR : 0 < R)
    (hcont : ContinuousOn H {z | 0 ≤ z.re}) (hdiff : DifferentiableOn ℂ H {z | 0 < z.re})
    (hbound : ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → ‖H z‖ ≤ C/R^2) :
    ‖∫ y : ℝ in -R..R, H (y*I)‖ ≤ 4*C/R := by
  let B := ∫ x : ℝ in 0..R, H (x+(-R : ℝ)*I)
  let U := ∫ x : ℝ in 0..R, H (x+R*I)
  let V := ∫ y : ℝ in -R..R, H (R+y*I)
  let E := ∫ y : ℝ in -R..R, H (y*I)
  have hrect := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn H ⟨0,-R⟩ ⟨R,R⟩
    (hcont.mono (by
      intro z hz
      have h : z.re ∈ uIcc 0 R := hz.1
      rw [uIcc_of_le hR.le] at h
      exact h.1)) (hdiff.mono (by
        intro z hz
        have h : min 0 R < z.re := hz.1.1
        change 0 < z.re
        simpa only [min_eq_left hR.le] using h))
  have hsum : B-U+I*V-I*E=0 := by simpa [B, U, V, E, smul_eq_mul] using hrect
  have hh (p : ℝ) (hp : |p|=R) :
      ‖∫ x : ℝ in 0..R, H (x+p*I)‖ ≤ (C/R^2)*R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := C/R^2)
      (f := fun x : ℝ => H (x+p*I)) (a := 0) (b := R) (by
        intro x hx
        have hx' : x ∈ Ioc 0 R := by simpa [uIoc_of_le hR.le] using hx
        apply hbound
        · simpa using hx'.1.le
        · calc
            R = |((x:ℂ)+p*I).im| := by simp [hp]
            _ ≤ _ := abs_im_le_norm _)
    simpa [abs_of_nonneg hR.le] using h
  have hb : ‖B‖ ≤ (C/R^2)*R := hh (-R) (by simp [abs_of_nonneg hR.le])
  have hu : ‖U‖ ≤ (C/R^2)*R := hh R (abs_of_nonneg hR.le)
  have hV : ‖V‖ ≤ (C/R^2)*(2*R) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := C/R^2)
      (f := fun y : ℝ => H (R+y*I)) (a := -R) (b := R) (by
        intro y _
        apply hbound
        · simpa using hR.le
        · calc
            R = |((R:ℂ)+y*I).re| := by simp [abs_of_nonneg hR.le]
            _ ≤ _ := abs_re_le_norm _)
    simpa [V, sub_neg_eq_add, ← two_mul, abs_of_nonneg (show 0 ≤ 2*R by linarith only [hR])] using h
  have he : I*E = B-U+I*V := (sub_eq_zero.1 hsum).symm
  calc
    ‖E‖ = ‖I*E‖ := by simp
    _ = ‖B-U+I*V‖ := by rw [he]
    _ ≤ ‖B-U‖+‖I*V‖ := norm_add_le _ _
    _ ≤ (‖B‖+‖U‖)+‖V‖ := by simpa using add_le_add_left (norm_sub_le B U) ‖V‖
    _ ≤ ((C/R^2)*R+(C/R^2)*R)+(C/R^2)*(2*R) := add_le_add (add_le_add hb hu) hV
    _ = 4*C/R := by field_simp [hR.ne']; ring
theorem right_half_plane_boundary_zero {H : ℂ → ℂ} {C : ℝ}
    (hcont : ContinuousOn H {z | 0 ≤ z.re}) (hdiff : DifferentiableOn ℂ H {z | 0 < z.re})
    (hbound : ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → ‖H z‖ ≤ C/R^2)
    (hi : Integrable (fun y : ℝ => H (y*I))) : (∫ y : ℝ, H (y*I)) = 0 := by
  have hlimit : Tendsto (fun R : ℝ => ∫ y : ℝ in -R..R, H (y*I)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_gt_atTop (0:ℝ)).and hbound |>.mono fun _ h => vertical_rect_bound h.1 hcont hdiff h.2)
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := 4*C)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id) hlimit
end Krzyz.HandEstimates

end Source_KrzyzHalfPlaneIntegral

-- Source file: KrzyzPoissonInversion.lean
section Source_KrzyzPoissonInversion

namespace Krzyz.HandEstimates
open MeasureTheory Set Complex
open scoped ComplexConjugate
noncomputable def compensatedTrace (t A : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  (f y-A)/(y*I-t)+(f y+A)/(y*I+t)
theorem trace_real {t A y : ℝ} (f : ℝ → ℂ) :
    (compensatedTrace t A f y).re = (2*A*t+2*y*(f y).im)/(t^2+y^2) := by
  unfold compensatedTrace
  simp only [Complex.add_re, Complex.div_re, Complex.sub_re, Complex.sub_im,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
    neg_zero, sub_zero, add_zero, zero_sub, zero_add]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, neg_zero,
    sub_zero, add_zero, zero_sub, zero_add, ← sq]
  ring
theorem cauchy_mass {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : ℝ => t/(t^2+y^2)) ∧ (∫ y : ℝ, t/(t^2+y^2)) = Real.pi := by
  let base := fun x : ℝ => (1+x^2)⁻¹
  have hbase : Integrable base := integrable_inv_one_add_sq
  have hcomp : Integrable (fun y : ℝ => base (y/t)) := by
    simpa only [div_eq_mul_inv, mul_comm] using hbase.comp_mul_left' (inv_ne_zero ht.ne')
  have heq : (fun y : ℝ => t/(t^2+y^2)) = (fun y => (1/t)*base (y/t)) := by
    funext y
    have hden : 0 < t^2+y^2 := by positivity
    have hden' : 0 < (1:ℝ)+(y/t)^2 := by positivity
    dsimp only [base]
    field_simp [ht.ne', hden.ne', hden'.ne']
  rw [heq]
  refine ⟨hcomp.const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_div (g := base), abs_of_pos ht,
    show (∫ y, base y) = Real.pi from integral_univ_inv_one_add_sq, smul_eq_mul]
  field_simp [ht.ne']
theorem poisson_line_has_mass_one {v : ℝ} (hv : 0 < v) :
    (∫ y : ℝ, v/(Real.pi*(y^2+v^2))) = 1 := by
  have h := (cauchy_mass hv).2
  have heq : (fun y : ℝ => v/(Real.pi*(y^2+v^2))) =
      fun y => (1/Real.pi)*(v/(v^2+y^2)) := by
    funext y
    rw [add_comm (y^2)]
    field_simp [Real.pi_ne_zero, (show 0 < v^2+y^2 by positivity).ne']
  rw [heq, integral_const_mul, h, one_div, inv_mul_cancel₀ Real.pi_ne_zero]
theorem poisson_inversion_of_zero_trace {t A : ℝ} (ht : 0 < t) {f : ℝ → ℂ}
    (hconj : ∀ y, f (-y) = conj (f y)) (hint : Integrable (compensatedTrace t A f))
    (hzero : (∫ y, compensatedTrace t A f y) = 0) :
    A = ∫ y in Ioi (0:ℝ), y/(Real.pi*(t^2+y^2)) * (-2*(f y).im) := by
  let P := fun y : ℝ => t/(t^2+y^2)
  let g := fun y : ℝ => y/(Real.pi*(t^2+y^2)) * (-2*(f y).im)
  obtain ⟨hP, hPmass⟩ := cauchy_mass ht
  have hRe : (∫ y, (compensatedTrace t A f y).re) = 0 := by
    calc
      _ = (∫ y, compensatedTrace t A f y).re := integral_re hint
      _ = 0 := by rw [hzero, Complex.zero_re]
  have hi : Integrable (fun y => (compensatedTrace t A f y).re) := hint.re
  have hfun : g = fun y => (2*A/Real.pi)*P y - (1/Real.pi)*(compensatedTrace t A f y).re := by
    funext y
    rw [trace_real]
    dsimp only [g, P]
    have hd : 0 < t^2+y^2 := by positivity
    field_simp [Real.pi_ne_zero, hd.ne']
    ring
  have hwhole : (∫ y, g y) = 2*A := by
    rw [hfun, integral_sub (hP.const_mul _) (hi.const_mul _), integral_const_mul,
      integral_const_mul, hRe, mul_zero, sub_zero]
    change (2*A/Real.pi)*(∫ y : ℝ, t/(t^2+y^2)) = 2*A
    rw [hPmass]; field_simp [Real.pi_ne_zero]
  have heven (y : ℝ) : g (-y) = g y := by
    dsimp only [g]
    rw [hconj, Complex.conj_im, neg_sq]
    ring
  have habs : (fun y : ℝ => g |y|) = g := by
    funext y
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_nonpos hy, heven]
  have hfold := integral_comp_abs (f := g)
  rw [show (∫ y : ℝ, g |y|) = ∫ y, g y by rw [habs], hwhole] at hfold
  change A = ∫ y in Ioi (0:ℝ), g y
  linarith only [hfold]
end Krzyz.HandEstimates

end Source_KrzyzPoissonInversion

-- Source file: KrzyzSignedChord.lean
section Source_KrzyzSignedChord

noncomputable section
namespace Krzyz.HandChord
open MeasureTheory Set
open scoped Real
def normalizedRoot (l r y : ℝ) : ℝ := √((1 + y / l) * (1 - y / r))
def slopeMoment (k : ℝ → ℝ) (l r p : ℝ) : ℝ :=
  ∫ y in -l..r, k y * (normalizedRoot l r y / (1 + p * y))
def leftEndpoint (k : ℝ → ℝ) (l r : ℝ) : ℝ :=
  ∫ y in -l..r, k y * √((r - y) / (l + y))
def rightEndpoint (k : ℝ → ℝ) (l r : ℝ) : ℝ :=
  ∫ y in -l..r, k y * √((l + y) / (r - y))
def contribution (k : ℝ → ℝ) (l r pole : ℝ) : ℝ :=
  ∫ y in -l..r, k y * (√((l + y) * (r - y)) / (l + y + pole))
def centerWeight (l r pole : ℝ) : ℝ := √(l * r) / (l + pole)
theorem centerWeight_pos {l r pole : ℝ} (hl : 0 < l) (hr : 0 < r) (hpole : 0 ≤ pole) :
    0 < centerWeight l r pole :=
  div_pos (Real.sqrt_pos.mpr (mul_pos hl hr)) (add_pos_of_pos_of_nonneg hl hpole)
theorem root_mul_normalized {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (y : ℝ) :
    √(l * r) * normalizedRoot l r y = √((l + y) * (r - y)) := by
  rw [normalizedRoot, ← Real.sqrt_mul (mul_pos hl hr).le]
  congr 1
  field_simp [hl.ne', hr.ne']
theorem sqrt_product_div {x z : ℝ} (hx : 0 < x) (hz : 0 ≤ z) :
    √(x * z) / x = √(z / x) := by
  calc
    _ = √((x * z) / x ^ 2) := by rw [Real.sqrt_div (mul_nonneg hx.le hz), Real.sqrt_sq hx.le]
    _ = _ := by
      congr 1
      field_simp [hx.ne']
theorem scaled_slopeMoment (k : ℝ → ℝ) {l r d : ℝ} (hl : 0 < l)
    (hr : 0 < r) (hd : d ≠ 0) (b : ℝ) :
    (√(l * r) / d) * slopeMoment k l r (b / d) =
      ∫ y in -l..r, k y * (√((l + y) * (r - y)) / (d + b * y)) := by
  rw [slopeMoment, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  have hden : 1 + b / d * y = (d + b * y) / d := by
    field_simp [hd]
  change (√(l * r) / d) * (k y * (normalizedRoot l r y / (1 + b / d * y))) =
    k y * (√((l + y) * (r - y)) / (d + b * y))
  rw [hden, div_div_eq_mul_div, ← root_mul_normalized hl hr y]
  calc
    _ = k y * (((√(l * r) / d * d) * normalizedRoot l r y) / (d + b * y)) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hd]
theorem scaled_left_endpoint (k : ℝ → ℝ) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    (√(l * r) / l) * slopeMoment k l r (1 / l) = leftEndpoint k l r := by
  rw [scaled_slopeMoment k hl hr hl.ne', leftEndpoint]
  apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
  intro y hy
  have hx : 0 < l + y := by linarith only [hy.1]
  simp only [one_mul, sqrt_product_div hx (sub_nonneg.mpr hy.2.le)]
theorem scaled_right_endpoint (k : ℝ → ℝ) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    (√(l * r) / r) * slopeMoment k l r (-1 / r) = rightEndpoint k l r := by
  rw [scaled_slopeMoment k hl hr hr.ne', rightEndpoint]
  apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
  intro y hy
  have hx : 0 ≤ l + y := by linarith only [hy.1]
  have hden : r + (-1 : ℝ) * y = r - y := by ring
  change k y * (√((l + y) * (r - y)) / (r + -1 * y)) = k y * √((l + y) / (r - y))
  rw [hden, mul_comm (l + y) (r - y), sqrt_product_div (sub_pos.mpr hy.2) hx]
theorem contribution_eq_scaled (k : ℝ → ℝ) {l r pole : ℝ} (hl : 0 < l)
    (hr : 0 < r) (hpole : 0 ≤ pole) :
    contribution k l r pole = centerWeight l r pole * slopeMoment k l r (1 / (l + pole)) := by
  have hd : 0 < l + pole := add_pos_of_pos_of_nonneg hl hpole
  rw [centerWeight, scaled_slopeMoment k hl hr hd.ne', contribution]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [one_mul, add_right_comm l y pole]
theorem contribution_zero (k : ℝ → ℝ) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    contribution k l r 0 = leftEndpoint k l r := by
  simpa only [contribution_eq_scaled k hl hr le_rfl, centerWeight, add_zero] using
    scaled_left_endpoint k hl hr
def leftShare (l r pole : ℝ) : ℝ := l * (l + r + pole) / ((l + r) * (l + pole))
def rightShare (l r pole : ℝ) : ℝ := r * pole / ((l + r) * (l + pole))
theorem barycentric {l r pole : ℝ} (hl : 0 < l) (hr : 0 < r) (hpole : 0 ≤ pole) :
    leftShare l r pole + rightShare l r pole = 1 ∧
    leftShare l r pole * (1 / l) + rightShare l r pole * (-1 / r) = 1 / (l + pole) := by
  have hL := (add_pos hl hr).ne'
  have hd := (add_pos_of_pos_of_nonneg hl hpole).ne'
  unfold leftShare rightShare
  constructor <;> field_simp [hl.ne', hr.ne', hL, hd] <;> ring
theorem weighted_endpoints (k : ℝ → ℝ) {l r pole : ℝ} (hl : 0 < l)
    (hr : 0 < r) (hpole : 0 ≤ pole) :
    centerWeight l r pole *
      (leftShare l r pole * slopeMoment k l r (1 / l) +
        rightShare l r pole * slopeMoment k l r (-1 / r)) =
    ((l + r + pole) * l ^ 2 / ((l + r) * (l + pole) ^ 2)) * leftEndpoint k l r +
      (pole * r ^ 2 / ((l + r) * (l + pole) ^ 2)) * rightEndpoint k l r := by
  rw [← scaled_left_endpoint k hl hr, ← scaled_right_endpoint k hl hr]
  unfold centerWeight leftShare rightShare
  field_simp [hl.ne', hr.ne', (add_pos hl hr).ne', (add_pos_of_pos_of_nonneg hl hpole).ne']
theorem contribution_le_chord (k : ℝ → ℝ) {l r pole : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hpole : 0 ≤ pole) (hConv : ConvexOn ℝ (Icc (-1 / r) (1 / l)) (slopeMoment k l r)) :
    contribution k l r pole ≤
      ((l + r + pole) * l ^ 2 / ((l + r) * (l + pole) ^ 2)) * leftEndpoint k l r +
      (pole * r ^ 2 / ((l + r) * (l + pole) ^ 2)) * rightEndpoint k l r := by
  have hEnds : -1 / r ≤ 1 / l := le_trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hr.le)
    (one_div_pos.mpr hl).le
  have ha : 0 ≤ leftShare l r pole := by unfold leftShare; positivity
  have hb : 0 ≤ rightShare l r pole := by unfold rightShare; positivity
  obtain ⟨hsum, hp⟩ := barycentric hl hr hpole
  have h := hConv.2 (right_mem_Icc.mpr hEnds) (left_mem_Icc.mpr hEnds) ha hb hsum
  simp only [smul_eq_mul, hp] at h
  rw [contribution_eq_scaled k hl hr hpole, ← weighted_endpoints k hl hr hpole]
  exact mul_le_mul_of_nonneg_left h (centerWeight_pos hl hr hpole).le
end Krzyz.HandChord

end
end Source_KrzyzSignedChord

-- Source file: KrzyzSlopeCurvature.lean
section Source_KrzyzSlopeCurvature

noncomputable section
namespace Krzyz.HandChord
open MeasureTheory Set
open scoped Real
def curvatureFactor (l r p y : ℝ) : ℝ :=
  normalizedRoot l r y / (1 + p * y) ^ 3
theorem slope_abs_le {l r p : ℝ} (hl : 27 / 5 ≤ l) (hr : 27 / 5 ≤ r)
    (hp : p ∈ Icc (-1 / r) (1 / l)) : |p| ≤ 5 / 27 := by
  have invBound {a : ℝ} (ha : 27 / 5 ≤ a) : 1 / a ≤ 5 / 27 := by
    apply (div_le_iff₀ (by linarith : 0 < a)).2
    linarith
  have hmin : -(1 / r) ≤ p := by simpa only [neg_div] using hp.1
  exact abs_le.mpr ⟨(neg_le_neg (invBound hr)).trans hmin, hp.2.trans (invBound hl)⟩
theorem div_abs_bound {a y D e : ℝ} (ha : 0 < a) (hy : |y| ≤ D) (hDe : D ≤ e * a) :
    |y / a| ≤ e := by
  rw [abs_div, abs_of_pos ha]
  exact (div_le_iff₀ ha).mpr (hy.trans hDe)
theorem core_numerator_denominator {l r p y : ℝ} (hl : 27 / 5 ≤ l) (hr : 27 / 5 ≤ r)
    (hp : p ∈ Icc (-1 / r) (1 / l)) (hy : |y| ≤ 143 / 250) :
    normalizedRoot l r y ≤ 553 / 500 ∧ 447 / 500 ≤ 1 + p * y := by
  have hyl : |y / l| ≤ 53 / 500 := div_abs_bound (by linarith) hy (by linarith)
  have hyr : |y / r| ≤ 53 / 500 := div_abs_bound (by linarith) hy (by linarith)
  have hpy : |p * y| ≤ 53 / 500 := by
    rw [abs_mul]
    calc
      _ ≤ (5 / 27 : ℝ) * (143 / 250) :=
        mul_le_mul (slope_abs_le hl hr hp) hy (abs_nonneg y) (by norm_num)
      _ ≤ _ := by norm_num
  have h₁ : 1 + y / l ≤ 553 / 500 := by linarith only [(abs_le.mp hyl).2]
  have h₂ : 1 - y / r ≤ 553 / 500 := by linarith only [(abs_le.mp hyr).1]
  have h₂₀ : 0 ≤ 1 - y / r := by linarith only [(abs_le.mp hyr).2]
  have hroot : normalizedRoot l r y ≤ 553 / 500 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    simpa only [pow_two] using mul_le_mul h₁ h₂ h₂₀ (by norm_num : (0 : ℝ) ≤ 553 / 500)
  have hden : (447 / 500 : ℝ) ≤ 1 + p * y := by linarith only [(abs_le.mp hpy).1]
  exact ⟨hroot, hden⟩
theorem curvature_retained_lower {l r p y : ℝ} (hl : 27 / 5 ≤ l) (hr : 27 / 5 ≤ r)
    (hp : p ∈ Icc (-1 / r) (1 / l)) (hy : |y| ≤ 4) (hpy : p * y ≤ 0) :
    1 / 2 ≤ curvatureFactor l r p y := by
  have hl₀ : 0 < l := by linarith
  have hr₀ : 0 < r := by linarith
  have hyl : |y / l| ≤ 20 / 27 := div_abs_bound hl₀ hy (by linarith)
  have hyr : |y / r| ≤ 20 / 27 := div_abs_bound hr₀ hy (by linarith)
  have hprod : (1 / 2 : ℝ) ^ 2 ≤ (1 + y / l) * (1 - y / r) := by
    rcases le_total 0 y with hy₀ | hy₀
    · have h₁ : 1 ≤ 1 + y / l := le_add_of_nonneg_right (div_nonneg hy₀ hl₀.le)
      have h₂ : 1 / 4 ≤ 1 - y / r := by linarith only [(abs_le.mp hyr).2]
      have h := mul_le_mul h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by linarith : 0 ≤ 1 + y / l)
      linarith only [h]
    · have h₁ : 1 / 4 ≤ 1 + y / l := by linarith only [(abs_le.mp hyl).1]
      have h₂ : 1 ≤ 1 - y / r := by linarith only [div_nonpos_of_nonpos_of_nonneg hy₀ hr₀.le]
      have h := mul_le_mul h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ 1 + y / l)
      linarith only [h]
  have hroot : (1 / 2 : ℝ) ≤ normalizedRoot l r y :=
    (Real.le_sqrt (by norm_num) ((sq_nonneg (1 / 2 : ℝ)).trans hprod)).mpr hprod
  have habs : |p * y| ≤ 20 / 27 := by
    rw [abs_mul]
    calc
      _ ≤ (5 / 27 : ℝ) * 4 :=
        mul_le_mul (slope_abs_le hl hr hp) hy (abs_nonneg y) (by norm_num)
      _ = _ := by norm_num
  have hden : 0 < 1 + p * y := by linarith only [(abs_le.mp habs).1]
  have hpow : (1 + p * y) ^ 3 ≤ 1 :=
    pow_le_one₀ hden.le (by linarith only [hpy])
  apply (le_div_iff₀ (pow_pos hden 3)).2
  exact (mul_le_of_le_one_right (by norm_num) hpow).trans hroot
theorem curvature_margin :
    (4 * (39 / 25) / 3 : ℝ) * (143 / 250) ^ 3 < (19 / 1000) * ((4 ^ 3 - 1) / 3) := by
  norm_num
end Krzyz.HandChord

end
end Source_KrzyzSlopeCurvature

-- Source file: KrzyzPoissonQuartic.lean
section Source_KrzyzPoissonQuartic

namespace Krzyz.HandEstimates
open MeasureTheory Set
theorem poisson_endpoint_quartic_reduction {h k v : ℝ} (hh : 0 < h) (hk : 0 < k) (hv : 0 < v) :
    (∫ y in Ioo (-h) k, v/(Real.pi*(y^2+v^2))*Real.sqrt ((k-y)/(h+y))) =
      (2*(h+k)*v/Real.pi) *
        ∫ u in Ioi (0:ℝ), ((k^2+v^2)*u^4 + 2*(v^2-h*k)*u^2 + h^2+v^2)⁻¹ := by
  let φ := fun u : ℝ => (k*u^2-h)/(1+u^2)
  let j := fun u : ℝ => 2*(h+k)*u/(1+u^2)^2
  let W := fun y : ℝ => v/(Real.pi*(y^2+v^2))*Real.sqrt ((k-y)/(h+y))
  let Q := fun u : ℝ => (k^2+v^2)*u^4+2*(v^2-h*k)*u^2+h^2+v^2
  have hsum := add_pos hh hk
  have hd (u : ℝ) : 0 < 1+u^2 := by positivity
  have hb (u : ℝ) : k-φ u = (h+k)/(1+u^2) := by
    dsimp only [φ]
    field_simp [(hd u).ne']
    ring
  have ha (u : ℝ) : h+φ u = (h+k)*u^2/(1+u^2) := by
    dsimp only [φ]
    field_simp [(hd u).ne']
    ring
  have himg : φ '' Ioi 0 = Ioo (-h) k := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hlow : 0 < h+φ u := (ha u) ▸ div_pos (mul_pos hsum (sq_pos_of_pos hu)) (hd u)
      have hhigh : 0 < k-φ u := (hb u) ▸ div_pos hsum (hd u)
      exact ⟨by linarith only [hlow], sub_pos.1 hhigh⟩
    · intro hy
      have hy₁ : 0 < h+y := by linarith only [hy.1]
      have hy₂ := sub_pos.2 hy.2
      let u := Real.sqrt ((h+y)/(k-y))
      have hu : 0 < u := Real.sqrt_pos.2 (div_pos hy₁ hy₂)
      have hu₂ : u^2 = (h+y)/(k-y) := Real.sq_sqrt (div_pos hy₁ hy₂).le
      refine ⟨u, hu, (div_eq_iff (hd u).ne').2 ?_⟩
      rw [hu₂]
      field_simp [hy₂.ne']
      ring
  have hmono : StrictMonoOn φ (Ioi 0) := by
    intro u hu z hz huz
    have hud : 1+u^2 < 1+z^2 := by nlinarith only [mul_self_lt_mul_self (le_of_lt hu) huz]
    have he := div_lt_div_of_pos_left hsum (hd u) hud
    linarith only [hb u, hb z, he]
  have hder (u : ℝ) : HasDerivAt φ (j u) u := by
    have hs : HasDerivAt (fun z : ℝ => z^2) (2*u) u := by simpa using hasDerivAt_pow 2 u
    have hn := HasDerivAt.sub_const h (HasDerivAt.const_mul k hs)
    have hd' := HasDerivAt.const_add 1 hs
    apply HasDerivAt.congr_deriv (HasDerivAt.fun_div hn hd' (hd u).ne')
    change (k*(2*u)*(1+u^2)-(k*u^2-h)*(2*u))/(1+u^2)^2 = 2*(h+k)*u/(1+u^2)^2
    ring
  have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ => (hder u).hasDerivWithinAt) hmono.injOn W
  rw [himg] at hjac
  change (∫ y in Ioo (-h) k, W y) = (2*(h+k)*v/Real.pi) * ∫ u in Ioi 0, (Q u)⁻¹
  rw [hjac, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu₀ : 0 < u := hu
  have hj : 0 < j u := by dsimp [j]; positivity
  have hquot : (k-φ u)/(h+φ u) = 1/u^2 := by
    rw [ha u, hb u]
    field_simp [hsum.ne', hu₀.ne', (hd u).ne']
  have hroot : Real.sqrt ((k-φ u)/(h+φ u)) = 1/u := by
    rw [hquot, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hu₀.le]
  have hw : 0 < (φ u)^2+v^2 := by positivity
  have hQ : ((φ u)^2+v^2)*(1+u^2)^2 = Q u := by
    dsimp only [φ, Q]
    field_simp [(hd u).ne']
    ring
  change |j u| * (v/(Real.pi*((φ u)^2+v^2))*Real.sqrt ((k-φ u)/(h+φ u))) =
    2*(h+k)*v/Real.pi*(Q u)⁻¹
  rw [abs_of_pos hj, hroot, ← hQ]
  dsimp only [j]
  field_simp [Real.pi_ne_zero, hu₀.ne', (hd u).ne', hw.ne']
end Krzyz.HandEstimates

end Source_KrzyzPoissonQuartic

-- Source file: KrzyzPoissonEndpoint.lean
section Source_KrzyzPoissonEndpoint

namespace Krzyz.HandEstimates
open MeasureTheory Set
theorem poisson_endpoint_weight {h k v : ℝ} (hh : 0 < h) (hk : 0 < k) (hv : 0 < v) :
    (∫ y in Ioo (-h) k, v/(Real.pi*(y^2+v^2))*Real.sqrt ((k-y)/(h+y))) =
      endpointWeight h k v := by
  let a := h^2+v^2
  let c := k^2+v^2
  let b := v^2-h*k
  let X := Real.sqrt (a*c)
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hX : 0 < X := Real.sqrt_pos.2 (mul_pos ha hc)
  have hX₂ : X^2 = a*c := Real.sq_sqrt (mul_pos ha hc).le
  have hprod : (X-b)*(X+b) = (h+k)^2*v^2 := by
    have heq : (X-b)*(X+b) = X^2-b^2 := by ring
    rw [heq, hX₂]
    dsimp only [a, b, c]
    ring
  have hlt : b^2 < X^2 := by
    nlinarith only [hprod, mul_pos (sq_pos_of_pos (add_pos hh hk)) (sq_pos_of_pos hv)]
  have hab : |b| < X := (sq_lt_sq₀ (abs_nonneg b) hX.le).1 (by simpa only [sq_abs] using hlt)
  have hplus : 0 < X+b := by linarith only [(abs_lt.1 hab).1]
  have hminus : 0 < X-b := sub_pos.2 (abs_lt.1 hab).2
  let d := Real.sqrt (2*a*(X+b))
  have hrad : 0 < 2*a*(X+b) := mul_pos (mul_pos (by norm_num) ha) hplus
  have hd : 0 < d := Real.sqrt_pos.2 hrad
  have hd₂ : d^2 = 2*a*(X+b) := Real.sq_sqrt hrad.le
  have hI : (∫ u in Ioi (0:ℝ), (c*u^4+2*b*u^2+a)⁻¹) = Real.pi/(2*d) := by
    have hbc : -Real.sqrt (c*a) < b := by rw [mul_comm c a]; exact (abs_lt.1 hab).1
    have hi := integral_even_quartic hc ha hbc
    rw [mul_comm c a] at hi
    exact hi
  have hIphys : (∫ u in Ioi (0:ℝ), ((k^2+v^2)*u^4 + 2*(v^2-h*k)*u^2 + h^2+v^2)⁻¹) =
      Real.pi/(2*d) := by simpa only [a, b, c, add_assoc] using hI
  have hw : endpointWeight h k v = Real.sqrt ((X-b)/(2*a)) := by
    unfold endpointWeight
    change Real.sqrt ((X+h*k-v^2)/(2*a)) = Real.sqrt ((X-(v^2-h*k))/(2*a))
    rw [show X+h*k-v^2 = X-(v^2-h*k) by ring]
  rw [poisson_endpoint_quartic_reduction hh hk hv, hw, hIphys]
  calc
    2*(h+k)*v/Real.pi*(Real.pi/(2*d)) = (h+k)*v/d := by field_simp [Real.pi_ne_zero, hd.ne']
    _ = Real.sqrt ((X-b)/(2*a)) := by
      apply (sq_eq_sq₀ (div_pos (mul_pos (add_pos hh hk) hv) hd).le (Real.sqrt_nonneg _)).1
      rw [div_pow, mul_pow, hd₂, Real.sq_sqrt (div_pos hminus (mul_pos (by norm_num) ha)).le]
      field_simp [ha.ne', hplus.ne']
      nlinarith only [hprod]
end Krzyz.HandEstimates

end Source_KrzyzPoissonEndpoint

-- Source file: KrzyzFiniteSpanEstimates.lean
section Source_KrzyzFiniteSpanEstimates

namespace Krzyz.HandEstimates
open MeasureTheory Set Filter
open scoped Interval
theorem even_core_integral_ge {δ : ℝ} (hδ : 0 ≤ δ) {D W : ℝ → ℝ}
    (hD : ContinuousOn D (Icc (-δ) δ)) (hW : ContinuousOn W (Icc (-δ) δ))
    (hpos : ∀ y ∈ Icc (-δ) δ, 0 ≤ D y) (heven : ∀ y, D (-y) = D y)
    (hconv : ConvexOn ℝ (Icc (-δ) δ) W) :
    (∫ y in -δ..δ, D y) * W 0 ≤ ∫ y in -δ..δ, D y * W y := by
  have hab : -δ ≤ δ := by linarith only [hδ]
  have hneg : MapsTo (fun y : ℝ => -y) (Icc (-δ) δ) (Icc (-δ) δ) := by
    intro y hy
    exact ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
  have hWneg : ContinuousOn (fun y => W (-y)) (Icc (-δ) δ) :=
    hW.comp continuous_neg.continuousOn hneg
  have hi : IntervalIntegrable (fun y => D y * W y) volume (-δ) δ :=
    (hD.mul hW).intervalIntegrable_of_Icc hab
  have hi' : IntervalIntegrable (fun y => D y * W (-y)) volume (-δ) δ :=
    (hD.mul hWneg).intervalIntegrable_of_Icc hab
  have hsame : (∫ y in -δ..δ, D y * W (-y)) = ∫ y in -δ..δ, D y * W y := by
    have hsub := intervalIntegral.integral_comp_neg (f := fun y => D y * W y) (a := -δ) (b := δ)
    simpa only [heven, neg_neg] using hsub
  have hmono : (∫ y in -δ..δ, D y * (2*W 0)) ≤
      ∫ y in -δ..δ, (D y * W y + D y * W (-y)) := by
    apply intervalIntegral.integral_mono_on hab
      ((hD.mul continuousOn_const).intervalIntegrable_of_Icc hab) (hi.add hi')
    intro y hy
    have hh := hconv.2 hy (hneg hy) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hh
    rw [show (1/2:ℝ)*y+1/2*(-y)=0 by ring] at hh
    calc
      _ ≤ D y * (W y + W (-y)) := mul_le_mul_of_nonneg_left (by linarith only [hh]) (hpos y hy)
      _ = _ := by ring
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add hi hi', hsame] at hmono
  linarith only [hmono]
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable def profileRegularized (t : ℝ) (z : ℂ) : ℂ :=
  dslope exteriorProfile (t : ℂ) z + (exteriorProfile z + exteriorProfile t)/(z+t)
theorem profileRegularized_eq {t : ℝ} {z : ℂ} (hz : z ≠ (t : ℂ)) :
    profileRegularized t z =
      (exteriorProfile z-exteriorProfile t)/(z-t) + (exteriorProfile z+exteriorProfile t)/(z+t) := by
  rw [profileRegularized,dslope_of_ne _ hz,slope_def_field]
theorem profileRegularized_differentiableOn {t : ℝ} (ht : 0 < t) :
    DifferentiableOn ℂ (profileRegularized t) {z : ℂ | 0 ≤ z.re} := by
  have hneigh : {z : ℂ | 0 ≤ z.re} ∈ 𝓝 (t : ℂ) := Filter.mem_of_superset
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show 0 < (t : ℂ).re from ht))
    (fun w hw => show 0 ≤ w.re from (show 0 < w.re from hw).le)
  apply ((Complex.differentiableOn_dslope hneigh).2 exteriorProfile_differentiableOn).add
  apply (exteriorProfile_differentiableOn.add (differentiableOn_const (exteriorProfile (t : ℂ)))).div
    (differentiableOn_id.add (differentiableOn_const (t : ℂ)))
  intro z hz he
  change z + (t : ℂ) = 0 at he
  have hm := congrArg Complex.re he
  simp only [add_re, ofReal_re, zero_re] at hm
  change 0 ≤ z.re at hz
  linarith only [ht, hz, hm]
theorem regularized_numerator {t : ℝ} {z : ℂ} (hz : z ≠ (t : ℂ)) (hp : z+(t : ℂ) ≠ 0) :
    profileRegularized t z = 2*(z*exteriorProfile z-t*exteriorProfile t)/((z-t)*(z+t)) := by
  rw [profileRegularized_eq hz]
  field_simp [sub_ne_zero.mpr hz, hp]
  ring
noncomputable def profileRegularizationBound (t : ℝ) : ℝ := 8*(2+t*‖exteriorProfile t‖)
theorem profileRegularized_point_decay {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 ≤ z.re)
    (hr : 2 ≤ ‖z‖) (hrt : 2*t ≤ ‖z‖) :
    ‖profileRegularized t z‖ ≤ profileRegularizationBound t / ‖z‖^2 := by
  let r := ‖z‖
  have htwo : 2 ≤ r := hr
  have ht2 : 2*t ≤ r := hrt
  have hr0 : 0 < r := by linarith only [htwo]
  have hnormt : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht]
  have hminus : r-t ≤ ‖z-(t : ℂ)‖ := by
    have h := norm_sub_norm_le z (t : ℂ)
    rwa [hnormt] at h
  have hplus : r-t ≤ ‖z+(t : ℂ)‖ := by
    have h := norm_sub_norm_le z (-(t : ℂ))
    rwa [norm_neg, hnormt, sub_neg_eq_add] at h
  have hm : 0 < ‖z-(t : ℂ)‖ := by linarith only [hminus,ht2,ht]
  have hplus0 : 0 < ‖z+(t : ℂ)‖ := by linarith only [hplus,ht2,ht]
  have hden : (r/2)^2 ≤ ‖z-(t : ℂ)‖ * ‖z+(t : ℂ)‖ := by
    rw [pow_two]
    exact mul_le_mul (by linarith only [hminus,ht2]) (by linarith only [hplus,ht2])
      (by linarith only [hr0]) hm.le
  have hprod : r*‖exteriorProfile z‖ ≤ 2 := by
    have hraw := exteriorProfile_decay hz (show 1 < ‖z‖ by linarith only [hr])
    have hd : 0 < r^2-1 := by nlinarith only [htwo, sq_nonneg (r-1)]
    have hbound : ‖exteriorProfile z‖*(r^2-1) ≤ 2 := (le_div_iff₀ hd).mp hraw
    have hrle : r ≤ r^2-1 := by nlinarith only [htwo, sq_nonneg (r-1)]
    have h := mul_le_mul_of_nonneg_left hrle (norm_nonneg (exteriorProfile z))
    linarith only [hbound,h]
  have hn : ‖z*exteriorProfile z-(t : ℂ)*exteriorProfile t‖ ≤ 2+t*‖exteriorProfile t‖ := calc
    _ ≤ ‖z*exteriorProfile z‖+‖(t : ℂ)*exteriorProfile t‖ := norm_sub_le _ _
    _ ≤ _ := by simp only [norm_mul,hnormt]; linarith only [hprod]
  rw [regularized_numerator (sub_ne_zero.mp (norm_pos_iff.mp hm)) (norm_pos_iff.mp hplus0),
    norm_div, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ (2*(2+t*‖exteriorProfile t‖))/(r/2)^2 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn (by norm_num))
        (sq_pos_of_pos (by linarith only [hr0])) hden
    _ = profileRegularizationBound t / ‖z‖^2 := by unfold profileRegularizationBound r; ring
theorem profileRegularized_decay {t : ℝ} (ht : 0 < t) :
    ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ →
      ‖profileRegularized t z‖ ≤ profileRegularizationBound t/R^2 := by
  filter_upwards [eventually_ge_atTop (max 2 (2*t))] with R hR z hz hr
  have htwo : 2 ≤ R := (le_max_left _ _).trans hR
  have ht2 : 2*t ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := by linarith only [htwo]
  exact (profileRegularized_point_decay ht hz (htwo.trans hr) (ht2.trans hr)).trans
    (div_le_div_of_nonneg_left (by unfold profileRegularizationBound; positivity)
      (sq_pos_of_pos hR0) ((sq_le_sq₀ hR0.le (norm_nonneg _)).2 hr))
theorem profileRegularized_trace_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : ℝ => profileRegularized t (y*I)) := by
  let f := fun y : ℝ => profileRegularized t (y*I)
  let g := fun y : ℝ => (1+y^2)*‖f y‖
  let R := max 2 (2*t)
  let C := profileRegularizationBound t
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRt : 2*t ≤ R := le_max_right _ _
  have hR0 : 0 ≤ R := by linarith only [hR2]
  have hf : Continuous f := by
    apply (profileRegularized_differentiableOn ht).continuousOn.comp_continuous
      (Complex.continuous_ofReal.mul continuous_const)
    intro y
    change 0 ≤ ((y : ℂ)*I).re
    simp
  have hg : Continuous g := (continuous_const.add (continuous_id.pow 2)).mul hf.norm
  obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show -R ≤ R by linarith only [hR0])) hg.continuousOn
  have hglobal (y : ℝ) : g y ≤ max (g a) (2*C) := by
    by_cases hinside : y ∈ Icc (-R) R
    · exact (isMaxOn_iff.mp hmax y hinside).trans (le_max_left _ _)
    have habs : R ≤ |y| := by
      by_contra! small
      exact hinside ⟨(abs_lt.mp small).1.le,(abs_lt.mp small).2.le⟩
    have hnorm : ‖(y : ℂ)*I‖ = |y| := by simp
    have hbound := profileRegularized_point_decay (t := t) (z := (y : ℂ)*I) ht (by simp)
      (by rw [hnorm]; exact hR2.trans habs) (by rw [hnorm]; exact hRt.trans habs)
    rw [hnorm, sq_abs] at hbound
    have hy2 : 1 ≤ y^2 := by
      have := (sq_le_sq₀ (show (0 : ℝ) ≤ 2 by norm_num) (abs_nonneg y)).2 (hR2.trans habs)
      rw [sq_abs] at this
      linarith only [this]
    have hfy : ‖f y‖*y^2 ≤ C := (le_div_iff₀ (by linarith only [hy2])).mp hbound
    have hmul := mul_le_mul_of_nonneg_right hy2 (norm_nonneg (f y))
    apply le_trans _ (le_max_right _ _)
    dsimp only [g]
    linarith only [hfy,hmul]
  have hint := integrable_inv_one_add_sq.const_mul (max (g a) (2*C))
  apply hint.mono' hf.aestronglyMeasurable
  filter_upwards with y
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr (by simpa only [g,mul_comm] using hglobal y)
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open Complex MeasureTheory Set Filter
open scoped ComplexConjugate
theorem exteriorProfile_on_real {t : ℝ} (ht : 0 ≤ t) :
    exteriorProfile (t : ℂ) = (Krzyz.ReferenceProfile.exterior (Real.pi+t) : ℂ) := by
  obtain ⟨hlarge, hfix, hvalue⟩ := realProfileRoot_equations ht
  have h := (profile_fixedPoint (z := (t : ℂ)) ht).unique (exteriorRoot_spec ht)
    (show Real.pi/2 ≤ ((realProfileRoot t : ℝ) : ℂ).re ∧
      profileStep t (realProfileRoot t) = realProfileRoot t from ⟨hlarge, hfix⟩)
  rw [exteriorProfile, h, hvalue]
  push_cast
  rfl
noncomputable def poissonMixingDensity (v : ℝ) := -2*(exteriorProfile (v*I)).im
theorem poissonMixingDensity_pos {v : ℝ} (hv : 0 < v) : 0 < poissonMixingDensity v :=
  exteriorProfile_density_pos hv
theorem exterior_eq_poisson_integral {t : ℝ} (ht : 0 < t) :
    Krzyz.ReferenceProfile.exterior (Real.pi+t) =
      ∫ v in Ioi (0:ℝ), v/(Real.pi*(t^2+v^2))*poissonMixingDensity v := by
  let f := fun v : ℝ => exteriorProfile (v*I)
  let A := Krzyz.ReferenceProfile.exterior (Real.pi+t)
  have hc (v : ℝ) : f (-v) = conj (f v) := by
    have h := exteriorProfile_conj (z := v*I) (by simp)
    simpa [f] using h
  have heq : compensatedTrace t A f = fun v : ℝ => profileRegularized t (v*I) := by
    funext v
    have hv : (v:ℂ)*I ≠ t := by
      intro h
      have hre := congrArg Complex.re h
      have hbad : (0:ℝ) = t := by simpa using hre
      linarith only [hbad, ht]
    rw [profileRegularized_eq hv, exteriorProfile_on_real ht.le]
    rfl
  have hd := profileRegularized_differentiableOn ht
  have hi := profileRegularized_trace_integrable ht
  have hz := right_half_plane_boundary_zero hd.continuousOn
    (hd.mono (fun z hx => show 0 ≤ z.re from le_of_lt (show 0 < z.re from hx)))
    (profileRegularized_decay ht) hi
  apply poisson_inversion_of_zero_trace (A := A) ht hc
  · rw [heq]; exact hi
  · rw [heq]; exact hz
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open MeasureTheory Set Krzyz.HandChord Krzyz.ReferenceProfile Complex
noncomputable def lineKernel (v y : ℝ) := v/(Real.pi*(y^2+v^2))
theorem mixing_measurable : Measurable poissonMixingDensity := by
  have hf : Continuous (fun v : ℝ => exteriorProfile (v*I)) := by
    apply exteriorProfile_differentiableOn.continuousOn.comp_continuous
      (Complex.continuous_ofReal.mul continuous_const)
    intro v
    change 0 ≤ ((v:ℂ)*I).re
    simp
  exact (continuous_const.mul (Complex.continuous_im.comp hf)).measurable
theorem gapExterior_pos (y : ℝ) : 0 < gapExterior y := by
  unfold gapExterior exterior
  have hp := (exteriorParameter_mem (Real.pi+|y|)).1
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hp)) (by positivity)
theorem actual_representation_ae :
    ∀ᵐ y ∂(volume : Measure ℝ),
      (∫ v in Ioi (0:ℝ), lineKernel v y * poissonMixingDensity v) = gapExterior y := by
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) (0:ℝ)] with y hy
  simpa only [lineKernel, gapExterior, sq_abs] using (exterior_eq_poisson_integral (abs_pos.2 hy)).symm
theorem integral_gapExterior :
    (∫ y, gapExterior y) = 2 * ∫ y in Ioi (0:ℝ), exterior (Real.pi+y) :=
  integral_comp_abs (f := fun x => exterior (Real.pi+x))
theorem weighted_mixture {W : ℝ → ℝ} (hW : Measurable W)
    (hWpos : ∀ y, 0 ≤ W y) (hFW : Integrable (fun y => gapExterior y * W y)) :
    let ν := (volume : Measure ℝ).restrict (Ioi 0)
    let avg := fun v => ∫ y, lineKernel v y*W y
    Integrable (fun v => poissonMixingDensity v*avg v) ν ∧
      (∫ y, gapExterior y*W y) = ∫ v, poissonMixingDensity v*avg v ∂ν := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let H := fun p : ℝ × ℝ => (lineKernel p.1 p.2*poissonMixingDensity p.1)*W p.2
  have hm : Measurable H := by
    apply Measurable.mul _ (hW.comp measurable_snd)
    apply Measurable.mul _ (mixing_measurable.comp measurable_fst)
    unfold lineKernel
    fun_prop
  have hposv : ∀ᵐ v ∂ν, 0 < v := ae_restrict_mem measurableSet_Ioi
  have hnon (y : ℝ) : ∀ᵐ v ∂ν, 0 ≤ H (v,y) := hposv.mono fun v hv =>
    mul_nonneg (mul_nonneg (div_nonneg hv.le (by positivity)) (poissonMixingDensity_pos hv).le) (hWpos _)
  have hrep : ∀ᵐ y ∂(volume : Measure ℝ), (∫ v, H (v,y) ∂ν) = gapExterior y*W y := by
    filter_upwards [actual_representation_ae] with y hy
    change (∫ v, (lineKernel v y*poissonMixingDensity v)*W y ∂ν) = _
    rw [integral_mul_const, hy]
  have hprod : Integrable H (ν.prod volume) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).2
    constructor
    · filter_upwards [actual_representation_ae] with y hy
      have hi := Integrable.of_integral_ne_zero (hy.trans_ne (gapExterior_pos y).ne')
      exact hi.mul_const (W y)
    · apply hFW.congr
      filter_upwards [hrep] with y hy
      rw [← hy]
      apply integral_congr_ae
      exact (hnon y).mono fun v hv => (Real.norm_of_nonneg hv).symm
  have heq (v : ℝ) : (∫ y, H (v,y)) = poissonMixingDensity v*(∫ y, lineKernel v y*W y) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by change (_*_)*_ = _*(_*_); ring
  refine ⟨hprod.integral_prod_left.congr (Filter.Eventually.of_forall heq), ?_⟩
  calc
    (∫ y, gapExterior y*W y) = ∫ y, (∫ v, H (v,y) ∂ν) :=
      integral_congr_ae (hrep.mono fun _ hy => hy.symm)
    _ = ∫ v, (∫ y, H (v,y)) ∂ν :=
      (integral_integral_swap (f := fun v y => H (v,y)) (μ := ν) (ν := volume) hprod).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall heq)
theorem actual_mixing_mass :
    IntegrableOn poissonMixingDensity (Ioi (0:ℝ)) ∧
    (∫ v in Ioi (0:ℝ), poissonMixingDensity v) = ∫ y, gapExterior y := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have hpos : 0 < ∫ y, gapExterior y := by rw [integral_gapExterior]; exact mul_pos (by norm_num) equal_profile_half_masses.2.1
  have hi := Integrable.of_integral_ne_zero hpos.ne'
  have hw := weighted_mixture (W := fun _ => 1) measurable_const (fun _ => zero_le_one)
    (by simpa only [mul_one] using hi)
  have hnorm : ∀ᵐ v ∂ν, poissonMixingDensity v*(∫ y, lineKernel v y*(1:ℝ)) = poissonMixingDensity v := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi (0:ℝ)) measurableSet_Ioi] with v hv
    simp only [mul_one, lineKernel, poisson_line_has_mass_one hv]
  exact ⟨hw.1.congr hnorm, (integral_congr_ae hnorm).symm.trans (by simpa only [mul_one] using hw.2.symm)⟩
theorem actual_exterior_strict {W : ℝ → ℝ} (hW : Measurable W)
    (hWpos : ∀ y, 0 ≤ W y) (hInt : Integrable W)
    (hcompare : ∀ v, 0 < v → (∫ y, lineKernel v y*W y) < W 0) :
    (∫ y, gapExterior y*W y) < (∫ y, gapExterior y)*W 0 := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have hmasspos : (volume : Measure ℝ) (Ioi (0:ℝ)) ≠ 0 := by simp
  haveI : NeZero ν := ⟨mt Measure.restrict_eq_zero.mp hmasspos⟩
  have hFW : Integrable (fun y => gapExterior y*W y) := by
    apply hInt.mono' (continuous_gapExterior.measurable.mul hW).aestronglyMeasurable
    filter_upwards with y
    change ‖gapExterior y*W y‖ ≤ W y
    rw [Real.norm_of_nonneg (mul_nonneg (gapExterior_nonneg y) (hWpos y))]
    simpa only [gapExterior, one_mul] using
      mul_le_mul_of_nonneg_right (exterior_le_one (Real.pi+|y|)) (hWpos y)
  obtain ⟨hL,hleft⟩ := weighted_mixture hW hWpos hFW
  obtain ⟨hD,hmass⟩ := actual_mixing_mass
  have hR := hD.mul_const (W 0)
  have hstrict : ∀ᵐ v ∂ν, poissonMixingDensity v*(∫ y, lineKernel v y*W y) < poissonMixingDensity v*W 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi (0:ℝ)) measurableSet_Ioi] with v hv
    exact mul_lt_mul_of_pos_left (hcompare v hv) (poissonMixingDensity_pos hv)
  have hweak := hstrict.mono fun _ hv => hv.le
  rw [hleft, ← hmass, ← integral_mul_const]
  apply lt_of_le_of_ne (integral_mono_ae hL hR hweak)
  intro h
  obtain ⟨v,hlt,heq⟩ := (hstrict.and ((integral_eq_iff_of_ae_le hL hR hweak).1 h)).exists
  exact hlt.ne heq
theorem equal_even_gap_masses :
    (∫ y, gapExterior y) = ∫ y in -contactRadius..contactRadius, gapDeficit y := by
  have hz := contactRadius_pos.le
  have hhalf : (∫ y in (0:ℝ)..contactRadius, gapDeficit y) =
      ∫ y in (0:ℝ)..contactRadius, contact y-exterior (Real.pi-y) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hz
    intro y hy
    simp only [gapDeficit, abs_of_nonneg hy.1.le]
  have hflip : (∫ y in -contactRadius..0, gapDeficit y) = ∫ y in (0:ℝ)..contactRadius, gapDeficit y := by
    have h := intervalIntegral.integral_comp_neg (f := gapDeficit) (a := (0:ℝ)) (b := contactRadius)
    simpa only [gapDeficit, abs_neg, neg_zero] using h.symm
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (continuous_gapDeficit.intervalIntegrable (μ := volume) (-contactRadius) 0)
    (continuous_gapDeficit.intervalIntegrable 0 contactRadius)
  rw [integral_gapExterior, equal_profile_half_masses.1, ← hs, hflip, hhalf]
  ring
theorem actual_signed_gap_negative {W : ℝ → ℝ} (hW : Measurable W) (hInt : Integrable W)
    (hWpos : ∀ y, 0 ≤ W y)
    (hcont : ContinuousOn W (Icc (-contactRadius) contactRadius))
    (hconv : ConvexOn ℝ (Icc (-contactRadius) contactRadius) W)
    (hcompare : ∀ v, 0 < v → (∫ y, lineKernel v y*W y) < W 0) :
    (∫ y, gapExterior y*W y) - (∫ y, gapDeficit y*W y) < 0 := by
  have h := actual_exterior_strict hW hWpos hInt hcompare
  rw [equal_even_gap_masses] at h
  have hcore := even_core_integral_ge contactRadius_pos.le continuous_gapDeficit.continuousOn hcont
    (fun y _ => gapDeficit_nonneg y) (fun y => by simp [gapDeficit]) hconv
  have heq : (∫ y in -contactRadius..contactRadius, gapDeficit y*W y) = ∫ y, gapDeficit y*W y := by
    rw [intervalIntegral.integral_of_le (by linarith only [contactRadius_pos] : -contactRadius ≤ contactRadius),
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hfar : contactRadius ≤ |y| := by
      by_contra! hbad
      exact hy (abs_lt.1 hbad)
    rw [gapDeficit_eq_zero hfar, zero_mul]
  rw [heq] at hcore
  exact sub_neg.2 (h.trans_le hcore)
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open Krzyz.ReferenceProfile Krzyz.ReferenceResidual Krzyz.HandChord
open scoped Real
noncomputable def internalGapCenter (j : ℕ) : ℝ := (j:ℝ)*(2*π)
noncomputable def ray (j : ℕ) (z : ℝ) : ℝ := exterior |z-(internalGapCenter j+π)|
noncomputable def gapKernel (y : ℝ) := gapExterior y - gapDeficit y
theorem center_succ (j : ℕ) : internalGapCenter (j+1) = internalGapCenter j+2*π := by
  unfold internalGapCenter
  push_cast
  ring
noncomputable def remainder (n : ℕ) (z : ℝ) :=
  (∑ j ∈ Finset.range (n+1), ray j z) -
    ∑ j ∈ Finset.range n, gapKernel (z-internalGapCenter (j+1))
theorem remainder_succ (n : ℕ) (z : ℝ) :
    remainder (n+1) z = remainder n z+ray (n+1) z-gapKernel (z-internalGapCenter (n+1)) := by
  unfold remainder
  rw [Finset.sum_range_succ (f := fun j => ray j z) (n+1),
    Finset.sum_range_succ (f := fun j => gapKernel (z-internalGapCenter (j+1))) n]
  ring
theorem at_join (n : ℕ) (z : ℝ) :
    ray n z = exterior |z-internalGapCenter (n+1)+π| ∧
    ray (n+1) z = exterior |z-internalGapCenter (n+1)-π| := by
  unfold ray
  constructor <;> congr 2 <;> rw [center_succ] <;> ring
theorem kernel_left {w : ℝ} (hw : w ≤ -contactRadius) :
    gapKernel w = exterior |w-π| := by
  have h := contactRadius_pos
  have hw' : w ≤ 0 := by linarith only [hw,h]
  have hfar : contactRadius ≤ |w| := by rw [abs_of_nonpos hw']; linarith only [hw]
  rw [gapKernel, gapDeficit_eq_zero hfar, sub_zero, gapExterior, abs_of_nonpos hw',
    abs_of_nonpos (show w-π ≤ 0 by linarith only [hw',Real.pi_pos])]
  congr 1
  ring
theorem kernel_right {w : ℝ} (hw : contactRadius ≤ w) :
    gapKernel w = exterior |w+π| := by
  have hw' := contactRadius_pos.le.trans hw
  have hfar : contactRadius ≤ |w| := by rw [abs_of_nonneg hw']; exact hw
  rw [gapKernel, gapDeficit_eq_zero hfar, sub_zero, gapExterior, abs_of_nonneg hw',
    abs_of_nonneg (add_nonneg hw' Real.pi_pos.le), add_comm]
theorem remainder_far_right (n : ℕ) {z : ℝ} (hz : internalGapCenter n + contactRadius ≤ z) :
    remainder n z = ray n z := by
  induction n with
  | zero => simp [remainder]
  | succ n ih =>
    have h := hz
    rw [center_succ] at h
    rw [remainder_succ, ih (by linarith only [h,Real.pi_pos]), (at_join n z).1,
      kernel_right (by linarith only [hz])]
    ring
theorem distance_le_center (z : ℝ) (j : ℕ) : latticeDistance z ≤ |z-internalGapCenter j| := by
  have hb : BddBelow (Set.range fun i : ℤ => |z-2*π*(i:ℝ)|) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact abs_nonneg _
  have h := ciInf_le hb (j:ℤ)
  simpa only [latticeDistance, internalGapCenter, Int.cast_natCast, mul_comm (j:ℝ)] using h
theorem remainder_le_contact (n : ℕ) (z : ℝ) :
    remainder n z ≤ contact (latticeDistance z) := by
  induction n with
  | zero =>
    simpa [remainder, ray] using
      (exterior_le_one |z-(internalGapCenter 0+π)|).trans (one_le_contact (latticeDistance z))
  | succ n ih =>
    let w := z-internalGapCenter (n+1)
    have hw : w = z-internalGapCenter (n+1) := rfl
    by_cases hleft : w ≤ -contactRadius
    · rw [remainder_succ, (at_join n z).2, ← hw, kernel_left hleft, add_sub_cancel_right]
      exact ih
    by_cases hright : contactRadius ≤ w
    · rw [remainder_far_right (n+1) (by linarith only [hw,hright])]
      exact (exterior_le_one _).trans (one_le_contact _)
    have hab : |w| ≤ contactRadius := abs_le.2 ⟨(le_of_not_ge hleft), (le_of_not_ge hright)⟩
    have hprev : internalGapCenter n+contactRadius ≤ z := by
      rw [center_succ] at hw
      have hδ : contactRadius < π := by unfold contactRadius; linarith only [Real.pi_pos]
      linarith only [hw, (abs_le.1 hab).1, hδ]
    have hp : |w| ≤ π := hab.trans (by unfold contactRadius; linarith only [Real.pi_pos])
    have hplus : 0 ≤ w+π := by linarith only [(abs_le.1 hp).1]
    have hminus : w-π ≤ 0 := by linarith only [(abs_le.1 hp).2]
    rw [remainder_succ, remainder_far_right n hprev, (at_join n z).1, (at_join n z).2,
      ← hw, abs_of_nonneg hplus, abs_of_nonpos hminus]
    have hclose : latticeDistance z ≤ |w| := distance_le_center z (n+1)
    apply le_trans _ (contact_antitone hclose)
    dsimp only [gapKernel, gapExterior, gapDeficit]
    rcases le_total 0 w with hs | hs
    · rw [abs_of_nonneg hs, add_comm w π, show -(w-π)=π-w by ring]
      linarith
    · rw [abs_of_nonpos hs, show π- -w=w+π by ring, show π+ -w= -(w-π) by ring]
      linarith
theorem spanLoad_le_internal_gaps (n : ℕ) (z : ℝ) :
    spanLoad (n+1) z ≤ ∑ j ∈ Finset.range n, gapKernel (z-internalGapCenter (j+1)) := by
  have hident (j : ℕ) : exterior (rayDistance z j) = ray j z := by
    unfold rayDistance ray internalGapCenter
    push_cast
    congr 2
    ring
  unfold spanLoad
  split_ifs with hwithin
  · simp only [hident]
    exact sub_le_comm.1 (remainder_le_contact n z)
  · apply Finset.sum_nonneg
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have hcenter : 0 ≤ internalGapCenter (j+1) := by unfold internalGapCenter; positivity
    have hle : internalGapCenter (j+1) ≤ internalGapCenter (n+1) := by
      unfold internalGapCenter
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j+1 ≤ n+1 by omega)) Real.two_pi_pos.le
    have hop : opposite (n+1) z = internalGapCenter (n+1)-z := by unfold opposite internalGapCenter; ring
    have hfar : contactRadius ≤ |z-internalGapCenter (j+1)| := by
      by_cases hl : -contactRadius ≤ z
      · have hr : opposite (n+1) z < -contactRadius := lt_of_not_ge (fun h => hwithin ⟨hl,h⟩)
        exact (show contactRadius ≤ z-internalGapCenter (j+1) by linarith only [hr,hop,hle]).trans (le_abs_self _)
      · exact (show contactRadius ≤ -(z-internalGapCenter (j+1)) by linarith only [lt_of_not_ge hl,hcenter]).trans
          (neg_le_abs _)
    rw [gapKernel, gapDeficit_eq_zero hfar, sub_zero]
    exact gapExterior_nonneg _
end Krzyz.HandEstimates
noncomputable section
namespace Krzyz.HandChord
open MeasureTheory Set
def jensenFactor (l r q t p y : ℝ) : ℝ :=
  normalizedRoot l r y / ((1 + q*y) * (1 + t*y) * (1 + p*y))
theorem slope_den_pos {l r p y : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hp : p ∈ Icc (-1 / r) (1 / l)) (hy : y ∈ Ioo (-l) r) : 0 < 1 + p*y := by
  rcases le_total 0 y with h | h
  · have hm := mul_le_mul_of_nonneg_right hp.1 h
    have hfrac : y / r < 1 := (div_lt_one hr).mpr hy.2
    rw [show (-1 / r) * y = -(y / r) by ring] at hm
    linarith only [hm, hfrac]
  · have hm := mul_le_mul_of_nonpos_right hp.2 h
    have hfrac : -1 < y / l := (lt_div_iff₀ hl).mpr (by linarith only [hy.1])
    rw [show (1 / l) * y = y / l by ring] at hm
    linarith only [hm, hfrac]
theorem reciprocal_jensen_gap {a b q t y : ℝ} (hs : a + b = 1)
    (hq : 1 + q*y ≠ 0) (ht : 1 + t*y ≠ 0) (hp : 1 + (a*q+b*t)*y ≠ 0) :
    a / (1 + q*y) + b / (1 + t*y) - 1 / (1 + (a*q+b*t)*y) =
    a*b*(q-t)^2*y^2 / ((1 + q*y)*(1 + t*y)*(1 + (a*q+b*t)*y)) := by
  have clear (Q R P : ℝ) (hQ : Q ≠ 0) (hR : R ≠ 0) (hP : P ≠ 0) :
      a/Q + b/R - 1/P = (a*R*P+b*Q*P-Q*R)/(Q*R*P) := by
    field_simp [hQ,hR,hP]
  rw [clear _ _ _ hq ht hp]
  congr 1
  rw [show b = 1-a by linarith only [hs]]
  ring
theorem product_le_one_of_sum {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : a+b+c ≤ 3) : a*b*c ≤ 1 := by
  have h₁ : 4*(a*b*c) ≤ (a+b)^2*c := by
    nlinarith only [mul_nonneg (sq_nonneg (a-b)) hc]
  have h₂ : (a+b)^2*c ≤ (3-c)^2*c :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg ha hb) (by linarith only [hs]) 2) hc
  have h₃ : (3-c)^2*c ≤ 4 := by
    nlinarith only [mul_nonneg (sq_nonneg (1-c)) (show 0 ≤ 4-c by linarith only [ha, hb, hs])]
  linarith only [h₁, h₂, h₃]
theorem jensen_core_upper {l r q t p y : ℝ} (hl : 27 / 5 ≤ l) (hr : 27 / 5 ≤ r)
    (hq : q ∈ Icc (-1 / r) (1 / l)) (ht : t ∈ Icc (-1 / r) (1 / l))
    (hp : p ∈ Icc (-1 / r) (1 / l)) (hy : |y| ≤ 143 / 250) :
    jensenFactor l r q t p y ≤ 39 / 25 := by
  obtain ⟨hroot, hq'⟩ := core_numerator_denominator hl hr hq hy
  have ht' := (core_numerator_denominator hl hr ht hy).2
  have hp' := (core_numerator_denominator hl hr hp hy).2
  have hd : (447 / 500 : ℝ)^3 ≤ (1+q*y)*(1+t*y)*(1+p*y) := by
    rw [pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul hq' ht' (by norm_num) (by linarith only [hq'])) hp'
      (by norm_num) (mul_nonneg (by linarith only [hq']) (by linarith only [ht']))
  calc
    _ ≤ (553 / 500 : ℝ) / (447 / 500) ^ 3 :=
      div_le_div₀ (by norm_num) hroot (by norm_num) hd
    _ ≤ _ := by norm_num
theorem jensen_retained_lower {l r q t p y : ℝ} (hl : 27 / 5 ≤ l) (hr : 27 / 5 ≤ r)
    (hq : q ∈ Icc (-1 / r) (1 / l)) (ht : t ∈ Icc (-1 / r) (1 / l))
    (hp : p ∈ Icc (-1 / r) (1 / l)) (hy : |y| ≤ 4) (hsign : (q+t+p)*y ≤ 0) :
    1 / 2 ≤ jensenFactor l r q t p y := by
  have hl₀ : 0 < l := by linarith only [hl]
  have hr₀ : 0 < r := by linarith only [hr]
  have hyI : y ∈ Ioo (-l) r :=
    ⟨by linarith only [hl, (abs_le.mp hy).1], by linarith only [hr, (abs_le.mp hy).2]⟩
  have hzero : (0 : ℝ) ∈ Icc (-1 / r) (1 / l) :=
    ⟨div_nonpos_of_nonpos_of_nonneg (by norm_num) hr₀.le, (one_div_pos.mpr hl₀).le⟩
  have hroot : (1 / 2 : ℝ) ≤ normalizedRoot l r y := by
    simpa only [curvatureFactor, zero_mul, add_zero, one_pow, div_one] using
      curvature_retained_lower hl hr hzero hy (by simp)
  have h₁ := slope_den_pos hl₀ hr₀ hq hyI
  have h₂ := slope_den_pos hl₀ hr₀ ht hyI
  have h₃ := slope_den_pos hl₀ hr₀ hp hyI
  have hprod := product_le_one_of_sum h₁.le h₂.le h₃.le (by nlinarith only [hsign])
  apply (le_div_iff₀ (mul_pos (mul_pos h₁ h₂) h₃)).2
  exact (mul_le_of_le_one_right (by norm_num) hprod).trans hroot
end Krzyz.HandChord
end
noncomputable section
namespace Krzyz.HandChord
open MeasureTheory Set
open scoped Real
theorem integral_quadratic (c a b : ℝ) :
    (∫ y in a..b, c * y^2) = c * ((b^3-a^3)/3) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
theorem integral_gain_exceeds_loss {l r δ a b C : ℝ}
    (hl : 27/5 ≤ l) (hr : 27/5 ≤ r) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 143/250)
    (hc : 0 < C) (hab : a ≤ b) (ha : -4 ≤ a) (hb : b ≤ 4) (hcubes : b^3-a^3 = 63)
    {gain loss : ℝ → ℝ}
    (hgi : IntervalIntegrable gain volume (-l) r) (hli : IntervalIntegrable loss volume (-l) r)
    (hgn : ∀ y ∈ Ioc (-l) r, 0 ≤ gain y)
    (hgain : ∀ y ∈ Icc a b, (C*(19/1000))*y^2 ≤ gain y)
    (hcut : ∀ y, δ ≤ |y| → loss y = 0)
    (hloss : ∀ y ∈ Icc (-δ) δ, loss y ≤ (C*(2*(39/25)))*y^2) :
    (∫ y in -δ..δ, loss y) = (∫ y in -l..r, loss y) ∧
      (∫ y in -l..r, loss y) < ∫ y in -l..r, gain y := by
  have houter : -l ≤ r := by linarith only [hl,hr]
  have hs : Function.support loss ⊆ Ioc (-δ) δ := by
    intro y hy
    have hy' : |y| < δ := lt_of_not_ge (fun h => hy (hcut y h))
    exact ⟨(abs_lt.mp hy').1, (abs_lt.mp hy').2.le⟩
  have hs' : Function.support loss ⊆ Ioc (-l) r :=
    hs.trans (Ioc_subset_Ioc (by linarith only [hl,hδ]) (by linarith only [hr,hδ]))
  have hrestrict : (∫ y in -δ..δ, loss y) = ∫ y in -l..r, loss y :=
    (intervalIntegral.integral_eq_integral_of_support_subset hs).trans
      (intervalIntegral.integral_eq_integral_of_support_subset hs').symm
  have hAB : uIcc a b ⊆ uIcc (-l) r := by
    rw [uIcc_of_le hab, uIcc_of_le houter]
    exact Icc_subset_Icc (by linarith only [ha,hl]) (by linarith only [hb,hr])
  have hcore : uIcc (-δ) δ ⊆ uIcc (-l) r := by
    rw [uIcc_of_le (by linarith only [hδ₀] : -δ ≤ δ), uIcc_of_le houter]
    exact Icc_subset_Icc (by linarith only [hl,hδ]) (by linarith only [hr,hδ])
  have hpoly (d : ℝ) (x z : ℝ) : IntervalIntegrable (fun y : ℝ => d * y^2) volume x z :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  have hgsmall := intervalIntegral.integral_mono_on hab (hpoly _ _ _) (hgi.mono_set hAB) hgain
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (-l) r)] gain :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hgn)
  have hglarge := intervalIntegral.integral_mono_interval
    (by linarith only [hl,ha] : -l ≤ a) hab (by linarith only [hr,hb] : b ≤ r) hnonneg hgi
  have hlsmall := intervalIntegral.integral_mono_on (by linarith only [hδ₀] : -δ ≤ δ)
    (hli.mono_set hcore) (hpoly _ _ _) hloss
  rw [integral_quadratic, hcubes] at hgsmall
  rw [integral_quadratic, hrestrict] at hlsmall
  have hδcube := pow_le_pow_left₀ hδ₀ hδ 3
  have hmargin : (4*(39/25)/3 : ℝ)*δ^3 < (19/1000)*((4^3-1)/3) :=
    (mul_le_mul_of_nonneg_left hδcube (by norm_num)).trans_lt curvature_margin
  refine ⟨hrestrict, lt_of_le_of_lt hlsmall (lt_of_lt_of_le ?_ (hgsmall.trans hglarge))⟩
  nlinarith only [mul_pos hc (sub_pos.mpr hmargin)]
def slopeIntegrand (f : ℝ → ℝ) (l r p y : ℝ) : ℝ :=
  f y * (normalizedRoot l r y / (1+p*y))
def gap (f : ℝ → ℝ) (l r a b q t y : ℝ) : ℝ :=
  a*slopeIntegrand f l r q y + b*slopeIntegrand f l r t y -
    slopeIntegrand f l r (a*q+b*t) y
theorem gap_formula (f : ℝ → ℝ) {l r a b q t y : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hq : q ∈ Icc (-1/r) (1/l)) (ht : t ∈ Icc (-1/r) (1/l))
    (hp : a*q+b*t ∈ Icc (-1/r) (1/l)) (hs : a+b=1) (hy : y ∈ Ioo (-l) r) :
    gap f l r a b q t y =
      (a*b*(q-t)^2) * y^2 * (f y * jensenFactor l r q t (a*q+b*t) y) := by
  have hj := reciprocal_jensen_gap (y := y) hs (slope_den_pos hl hr hq hy).ne'
    (slope_den_pos hl hr ht hy).ne' (slope_den_pos hl hr hp hy).ne'
  unfold gap slopeIntegrand jensenFactor
  calc
    _ = (f y * normalizedRoot l r y) *
        (a/(1+q*y) + b/(1+t*y) - 1/(1+(a*q+b*t)*y)) := by ring
    _ = _ := by rw [hj]; ring
theorem strictConvexOn_of_profile_bounds {l r δ : ℝ}
    (hl : 27/5 ≤ l) (hr : 27/5 ≤ r) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 143/250)
    (F D : ℝ → ℝ) (hFn : ∀ y, 0 ≤ F y)
    (hFlower : ∀ y, 1 ≤ |y| → |y| ≤ 4 → 19/500 ≤ F y)
    (hDcut : ∀ y, δ ≤ |y| → D y = 0) (hDtwo : ∀ y, D y ≤ 2)
    (hFI : ∀ p ∈ Icc (-1/r) (1/l), IntervalIntegrable (slopeIntegrand F l r p) volume (-l) r)
    (hDI : ∀ p ∈ Icc (-1/r) (1/l), IntervalIntegrable (slopeIntegrand D l r p) volume (-l) r) :
    StrictConvexOn ℝ (Icc (-1/r) (1/l)) (slopeMoment (fun y => F y-D y) l r) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro q hq t ht hqt a b ha hb hs
  let p := a*q+b*t
  have hp : p ∈ Icc (-1/r) (1/l) := by
    simpa only [smul_eq_mul] using
      (convex_Icc (-1/r) (1/l) hq ht ha.le hb.le hs)
  let C := a*b*(q-t)^2
  have hc : 0 < C := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hqt))
  have hl₀ : 0 < l := by linarith only [hl]
  have hr₀ : 0 < r := by linarith only [hr]
  have intGap {f : ℝ → ℝ}
      (hI : ∀ s ∈ Icc (-1/r) (1/l), IntervalIntegrable (slopeIntegrand f l r s) volume (-l) r) :
      IntervalIntegrable (gap f l r a b q t) volume (-l) r :=
    (((hI q hq).const_mul a).add ((hI t ht).const_mul b)).sub (hI p hp)
  have evalGap {f : ℝ → ℝ}
      (hI : ∀ s ∈ Icc (-1/r) (1/l), IntervalIntegrable (slopeIntegrand f l r s) volume (-l) r) :
      (∫ y in -l..r, gap f l r a b q t y) =
        a*slopeMoment f l r q + b*slopeMoment f l r t - slopeMoment f l r p := by
    unfold gap
    rw [intervalIntegral.integral_sub (((hI q hq).const_mul a).add ((hI t ht).const_mul b)) (hI p hp),
      intervalIntegral.integral_add ((hI q hq).const_mul a) ((hI t ht).const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [slopeMoment, slopeIntegrand, p]
  have df (s : ℝ) (hsi : s ∈ Icc (-1/r) (1/l)) :
      slopeMoment (fun y => F y-D y) l r s = slopeMoment F l r s - slopeMoment D l r s := by
    change (∫ y in -l..r, (F y-D y)*(normalizedRoot l r y/(1+s*y))) = _
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub (hFI s hsi) (hDI s hsi)
  have factor_nonneg {y : ℝ} (hy : y ∈ Ioo (-l) r) : 0 ≤ jensenFactor l r q t p y :=
    div_nonneg (Real.sqrt_nonneg _) (mul_nonneg
      (mul_nonneg (slope_den_pos hl₀ hr₀ hq hy).le (slope_den_pos hl₀ hr₀ ht hy).le)
      (slope_den_pos hl₀ hr₀ hp hy).le)
  have nonneg {y : ℝ} (hy : y ∈ Ioc (-l) r) : 0 ≤ gap F l r a b q t y := by
    rcases lt_or_eq_of_le hy.2 with h | h
    · have hi : y ∈ Ioo (-l) r := ⟨hy.1,h⟩
      rw [gap_formula F hl₀ hr₀ hq ht hp hs hi]
      exact mul_nonneg (mul_nonneg hc.le (sq_nonneg y)) (mul_nonneg (hFn y) (factor_nonneg hi))
    · subst y
      simp [gap, slopeIntegrand, normalizedRoot, div_self hr₀.ne']
  have cut (y : ℝ) (hy : δ ≤ |y|) : gap D l r a b q t y = 0 := by
    simp [gap, slopeIntegrand, hDcut y hy]
  have loss (y : ℝ) (hy : y ∈ Icc (-δ) δ) :
      gap D l r a b q t y ≤ (C*(2*(39/25)))*y^2 := by
    have hi : y ∈ Ioo (-l) r := ⟨by linarith only [hl,hδ,hy.1], by linarith only [hr,hδ,hy.2]⟩
    have hbnd := jensen_core_upper hl hr hq ht hp ((abs_le.mpr hy).trans hδ)
    have hf := mul_le_mul (hDtwo y) hbnd (factor_nonneg hi) (by norm_num : (0 : ℝ) ≤ 2)
    rw [gap_formula D hl₀ hr₀ hq ht hp hs hi]
    exact (mul_le_mul_of_nonneg_left hf (mul_nonneg hc.le (sq_nonneg y))).trans_eq (by ring)
  have retained (y : ℝ) (hy₁ : 1 ≤ |y|) (hy₄ : |y| ≤ 4) (hz : (q+t+p)*y ≤ 0) :
      (C*(19/1000))*y^2 ≤ gap F l r a b q t y := by
    have hi : y ∈ Ioo (-l) r :=
      ⟨by linarith only [hl, (abs_le.mp hy₄).1], by linarith only [hr, (abs_le.mp hy₄).2]⟩
    have hf := mul_le_mul (hFlower y hy₁ hy₄) (jensen_retained_lower hl hr hq ht hp hy₄ hz)
      (by norm_num : (0 : ℝ) ≤ 1/2) (hFn y)
    rw [gap_formula F hl₀ hr₀ hq ht hp hs hi]
    exact (show (C*(19/1000))*y^2 = (C*y^2)*((19/500)*(1/2)) by ring).trans_le
      (mul_le_mul_of_nonneg_left hf (mul_nonneg hc.le (sq_nonneg y)))
  have compare : (∫ y in -l..r, gap D l r a b q t y) < ∫ y in -l..r, gap F l r a b q t y := by
    by_cases h : q+t+p ≤ 0
    · apply (integral_gain_exceeds_loss (a:=1) (b:=4) hl hr hδ₀ hδ hc (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (intGap hFI) (intGap hDI)
        (fun _ hy => nonneg hy) ?_ cut loss).2
      intro y hy
      have hy₀ : 0 ≤ y := by linarith only [hy.1]
      exact retained y ((abs_of_nonneg hy₀).symm ▸ hy.1) ((abs_of_nonneg hy₀).symm ▸ hy.2)
        (mul_nonpos_of_nonpos_of_nonneg h hy₀)
    · apply (integral_gain_exceeds_loss (a:=-4) (b:=-1) hl hr hδ₀ hδ hc (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (intGap hFI) (intGap hDI)
        (fun _ hy => nonneg hy) ?_ cut loss).2
      intro y hy
      have hy₀ : y ≤ 0 := by linarith only [hy.2]
      apply retained y
      · rw [abs_of_nonpos hy₀]; linarith only [hy.2]
      · rw [abs_of_nonpos hy₀]; linarith only [hy.1]
      · exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (lt_of_not_ge h)) hy₀
  rw [evalGap hDI, evalGap hFI] at compare
  simp only [smul_eq_mul]
  change slopeMoment (fun y => F y-D y) l r p < _
  rw [df p hp, df q hq, df t ht]
  linarith only [compare]
end Krzyz.HandChord
end
noncomputable section
namespace Krzyz.HandChord
open MeasureTheory Set
open scoped Real
theorem sqrt_ratio_left {A B : ℝ} (hA : 0 ≤ A) :
    √(A*B)/A = √B/√A := by
  rw [Real.sqrt_mul hA]
  calc
    _ = (√A*√B)/(√A*√A) := by rw [Real.mul_self_sqrt hA]
    _ = _ := by
      by_cases hz : √A = 0
      · simp [hz]
      · field_simp [hz]
theorem slope_integrable (k : ℝ → ℝ) (hk : Continuous k) {l r p : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hp : p ∈ Icc (-1/r) (1/l)) :
    IntervalIntegrable (slopeIntegrand k l r p) volume (-l) r := by
  have ho : -l ≤ r := by linarith only [hl,hr]
  have invdist (c : ℝ) : IntervalIntegrable (fun y : ℝ => (√|y-c|)⁻¹) volume (-l) r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ho).mpr
      (RightHalfPlaneVerticalIntegral.integrableOn_inv_sqrt_distance_Icc ho c)
  apply IntervalIntegrable.continuousOn_mul (g := k) _ hk.continuousOn
  change IntervalIntegrable (fun y => normalizedRoot l r y/(1+p*y)) volume (-l) r
  rcases eq_or_lt_of_le hp.1 with h | hlow
  · subst p
    have hI := (invdist r).continuousOn_mul (g:=fun y : ℝ => √(1+y/l)*√r) (by fun_prop)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ho] at hI ⊢
    refine hI.congr_fun (fun y hy => ?_) measurableSet_Icc
    have hy' : 0 ≤ r-y := sub_nonneg.mpr hy.2
    have he : 1-y/r = (r-y)/r := by field_simp [hr.ne']
    have hden : 1+(-1/r)*y = 1-y/r := by ring
    change (√(1+y/l)*√r)*(√|y-r|)⁻¹ =
      √((1+y/l)*(1-y/r))/(1+(-1/r)*y)
    rw [hden, mul_comm (1+y/l) (1-y/r), he, sqrt_ratio_left (div_nonneg hy' hr.le),
      Real.sqrt_div hy', div_div_eq_mul_div, abs_of_nonpos (sub_nonpos.mpr hy.2), neg_sub,
      div_eq_mul_inv (√(1+y/l)*√r) (√(r-y))]
  rcases lt_or_eq_of_le hp.2 with hupp | h
  · have hden : ∀ y ∈ uIcc (-l) r, 1+p*y ≠ 0 := by
      rw [uIcc_of_le ho]
      intro y hy
      rcases eq_or_lt_of_le hy.1 with h | h₁
      · subst y
        have hh := (lt_div_iff₀ hl).mp hupp
        linarith only [hh]
      rcases lt_or_eq_of_le hy.2 with h₂ | h
      · exact (slope_den_pos hl hr hp ⟨h₁,h₂⟩).ne'
      · subst y
        have hh := (div_lt_iff₀ hr).mp hlow
        linarith only [hh]
    apply ContinuousOn.intervalIntegrable
    exact (show Continuous (normalizedRoot l r) by unfold normalizedRoot; fun_prop).continuousOn.div
      (by fun_prop) hden
  · subst p
    have hI := (invdist (-l)).continuousOn_mul (g:=fun y : ℝ => √(1-y/r)*√l) (by fun_prop)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ho] at hI ⊢
    refine hI.congr_fun (fun y hy => ?_) measurableSet_Icc
    have hy' : 0 ≤ l+y := by linarith only [hy.1]
    have he : 1+y/l = (l+y)/l := by field_simp [hl.ne']
    have hden : 1+(1/l)*y = 1+y/l := by ring
    have habs : |y- -l| = l+y := by
      rw [sub_neg_eq_add, add_comm y l, abs_of_nonneg hy']
    change (√(1-y/r)*√l)*(√|y- -l|)⁻¹ =
      √((1+y/l)*(1-y/r))/(1+(1/l)*y)
    rw [hden, he, sqrt_ratio_left (div_nonneg hy' hl.le), Real.sqrt_div hy',
      div_div_eq_mul_div, habs, div_eq_mul_inv (√(1-y/r)*√l) (√(l+y))]
theorem actual_slope_strictConvex {l r : ℝ} (hl : 27/5 ≤ l) (hr : 27/5 ≤ r) :
    StrictConvexOn ℝ (Icc (-1/r) (1/l))
      (slopeMoment (fun y => gapExterior y-gapDeficit y) l r) := by
  have hl₀ : 0 < l := by linarith only [hl]
  have hr₀ : 0 < r := by linarith only [hr]
  exact strictConvexOn_of_profile_bounds hl hr ReferenceProfile.contactRadius_pos.le
    contactRadius_le_curvature_cutoff gapExterior gapDeficit gapExterior_nonneg
    (fun _ _ hy => gapExterior_retained hy) (fun _ hy => gapDeficit_eq_zero hy) gapDeficit_le_two
    (fun _ hp => slope_integrable _ continuous_gapExterior hl₀ hr₀ hp)
    (fun _ hp => slope_integrable _ continuous_gapDeficit hl₀ hr₀ hp)
end Krzyz.HandChord
end
namespace Krzyz.HandEstimates
open Set Filter
open scoped Topology
noncomputable def endpointAtSquare (h k u : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt ((h^2+u)*(k^2+u))+h*k-u)/(2*(h^2+u)))
noncomputable def boundaryValue (L x : ℝ) : ℝ := Real.sqrt ((L-x)/x)
noncomputable def boundaryRate (L x : ℝ) : ℝ := -L/(2*x*(L-x))
noncomputable def boundarySlope (L x : ℝ) : ℝ := boundaryValue L x * boundaryRate L x
noncomputable def boundaryCurvature (h k : ℝ) : ℝ :=
  Real.sqrt (k/h)*(h+k)*(3*k-h)/(4*h^2*k^2)
theorem root_rate {f : ℝ → ℝ} {x r : ℝ} (h : HasDerivAt f (f x*r) x) (hp : 0 < f x) :
    HasDerivAt (fun y => Real.sqrt (f y)) (Real.sqrt (f x)*(r/2)) x := by
  have heq : Real.sqrt (f x)*(r/2) = (f x*r)/(2*Real.sqrt (f x)) := by
    apply (eq_div_iff (mul_pos (by norm_num) (Real.sqrt_pos.2 hp)).ne').2
    nlinarith only [congrArg (fun z : ℝ => z*r) (Real.sq_sqrt hp.le)]
  rw [heq]
  exact h.sqrt hp.ne'
theorem boundary_derivatives {L x : ℝ} (hx : 0 < x) (hk : 0 < L-x) :
    HasDerivAt (boundaryValue L) (boundarySlope L x) x ∧
    HasDerivAt (boundarySlope L) (boundaryCurvature x (L-x)) x := by
  let k := L-x
  have hk' : k ≠ 0 := hk.ne'
  have dK : HasDerivAt (fun y : ℝ => L-y) (-1) x := (hasDerivAt_id' x).const_sub L
  have dR : HasDerivAt (fun y : ℝ => (L-y)/y) (((L-x)/x)*(-L/(x*k))) x := by
    apply HasDerivAt.congr_deriv (dK.fun_div (hasDerivAt_id' x) hx.ne')
    change (-1*x-(L-x)*1)/x^2 = (L-x)/x*(-L/(x*(L-x)))
    field_simp [hx.ne', hk.ne']
    ring
  have dW : HasDerivAt (boundaryValue L) (boundarySlope L x) x := by
    have dr := root_rate dR (div_pos hk hx)
    apply HasDerivAt.congr_deriv dr
    change Real.sqrt ((L-x)/x)*(-L/(x*k)/2) = Real.sqrt ((L-x)/x)*(-L/(2*x*(L-x)))
    apply congrArg (Real.sqrt ((L-x)/x) * ·)
    dsimp only [k]
    field_simp [hx.ne', hk.ne']
  have dd : HasDerivAt (fun y : ℝ => 2*y*(L-y)) (2*k-2*x) x := by
    apply HasDerivAt.congr_deriv (((hasDerivAt_id' x).const_mul 2).mul dK)
    change 2*1*(L-x)+(2*x)*(-1) = 2*(L-x)-2*x
    ring
  have dq : HasDerivAt (boundaryRate L) (-(-L)*(2*k-2*x)/(2*x*k)^2) x := by
    apply HasDerivAt.congr_deriv ((hasDerivAt_const x (-L)).fun_div dd
      (mul_pos (mul_pos (by norm_num) hx) hk).ne')
    change (0*(2*x*k)-(-L)*(2*k-2*x))/(2*x*k)^2 = _
    ring
  refine ⟨dW, ?_⟩
  apply HasDerivAt.congr_deriv (dW.mul dq)
  dsimp only [boundaryCurvature, boundarySlope, boundaryValue, boundaryRate, k]
  field_simp [hx.ne', hk.ne']
  ring
theorem endpoint_squared_height_deriv {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    HasDerivAt (endpointAtSquare h k) (-boundaryCurvature h k/2) 0 := by
  let X := fun u : ℝ => Real.sqrt ((h^2+u)*(k^2+u))
  let N := fun u : ℝ => X u+h*k-u
  let D := fun u : ℝ => 2*(h^2+u)
  have X0 : X 0 = h*k := by dsimp [X]; rw [add_zero, add_zero, ← mul_pow, Real.sqrt_sq (mul_pos hh hk).le]
  have N0 : N 0 = 2*h*k := by dsimp only [N]; rw [X0]; ring
  have D0 : D 0 = 2*h^2 := by simp [D]
  have Dz : D 0 ≠ 0 := by rw [D0]; positivity
  have da : HasDerivAt (fun u : ℝ => h^2+u) 1 0 := (hasDerivAt_id' 0).const_add _
  have dc : HasDerivAt (fun u : ℝ => k^2+u) 1 0 := (hasDerivAt_id' 0).const_add _
  have dX : HasDerivAt X ((h^2+k^2)/(2*h*k)) 0 := by
    have hp : 0 < (h^2+(0:ℝ))*(k^2+0) := by positivity
    apply HasDerivAt.congr_deriv ((da.mul dc).sqrt hp.ne')
    change (1*(k^2+0)+(h^2+0)*1)/(2*X 0) = (h^2+k^2)/(2*h*k)
    rw [X0]
    ring
  have dN := (dX.add_const (h*k)).sub (hasDerivAt_id' (0:ℝ))
  have dD := da.const_mul 2
  let r := -(h+k)*(3*k-h)/(4*h^2*k^2)
  have dR : HasDerivAt (fun u => N u/D u) ((N 0/D 0)*r) 0 := by
    apply HasDerivAt.congr_deriv (dN.fun_div dD Dz)
    change (((h^2+k^2)/(2*h*k)-1)*D 0-N 0*(2*1))/(D 0)^2 = (N 0/D 0)*r
    rw [N0, D0]
    dsimp only [r]
    field_simp [hh.ne', hk.ne']
    ring
  have rat : N 0/D 0 = k/h := by rw [N0,D0]; field_simp [hh.ne']
  have dr := root_rate dR (rat ▸ div_pos hk hh)
  apply HasDerivAt.congr_deriv dr
  rw [rat]
  unfold boundaryCurvature r
  ring
theorem boundary_curvature_nonneg {f : ℝ → ℝ} {q : ℝ}
    (hd : HasDerivAt f (-q/2) 0) (h : ∀ v : ℝ, 0 < v → f (v^2) ≤ f 0) : 0 ≤ q := by
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.1 hd).2
  have hneg : -q/2 ≤ 0 := le_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0 < u := hu
    have hh := h (Real.sqrt u) (Real.sqrt_pos.2 hu')
    rw [Real.sq_sqrt hu'.le] at hh
    rw [slope_def_field, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hh) hu'.le)
  linarith only [hneg]
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open Set
theorem endpoint_sum_convex_of_vertical_comparison {ι : Type*} [Fintype ι]
    {D : Set ℝ} (hD : Convex ℝ D) (L : ℝ) (c a d : ι → ℝ)
    (horient : ∀ i, d i * d i = 1)
    (hpos : ∀ y ∈ D, ∀ i, 0 < a i+d i*y ∧ 0 < L-(a i+d i*y))
    (hvert : ∀ y ∈ D, ∀ v : ℝ, 0 < v →
      (∑ i, c i*endpointWeight (a i+d i*y) (L-(a i+d i*y)) v) ≤
      ∑ i, c i*endpointWeight (a i+d i*y) (L-(a i+d i*y)) 0) :
    ConvexOn ℝ D (fun y => ∑ i, c i*boundaryValue L (a i+d i*y)) := by
  let X := fun (i : ι) (y : ℝ) => a i+d i*y
  let Q := fun (i : ι) (y : ℝ) => boundaryCurvature (X i y) (L-X i y)
  let f' := fun y => ∑ i, (c i*d i)*boundarySlope L (X i y)
  let f'' := fun y => ∑ i, c i * Q i y
  have dX (i : ι) (y : ℝ) : HasDerivAt (X i) (d i) y := by
    simpa [X] using ((hasDerivAt_id' y).const_mul (d i)).const_add (a i)
  have hf (y : ℝ) (hy : y ∈ D) :
      HasDerivAt (fun x => ∑ i, c i*boundaryValue L (X i x)) (f' y) y := by
    apply HasDerivAt.fun_sum
    intro i _
    obtain ⟨h, k⟩ := hpos y hy i
    have hbase := (boundary_derivatives h k).1.comp y (dX i y)
    apply HasDerivAt.congr_deriv (hbase.const_mul (c i))
    ring
  have hf' (y : ℝ) (hy : y ∈ D) : HasDerivAt f' (f'' y) y := by
    apply HasDerivAt.fun_sum
    intro i _
    obtain ⟨h, k⟩ := hpos y hy i
    have hbase := (boundary_derivatives h k).2.comp y (dX i y)
    apply HasDerivAt.congr_deriv (hbase.const_mul (c i*d i))
    change (c i*d i)*(Q i y*d i) = c i*Q i y
    rw [show (c i*d i)*(Q i y*d i) = c i*Q i y*(d i*d i) by ring, horient, mul_one]
  apply convexOn_of_hasDerivWithinAt2_nonneg hD
    (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hf y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => (hf' y (interior_subset hy)).hasDerivWithinAt)
  intro y hy
  have hclosed : y ∈ D := interior_subset hy
  let V := fun u : ℝ => ∑ i, c i*endpointAtSquare (X i y) (L-X i y) u
  have dV : HasDerivAt V (∑ i, c i*(-Q i y/2)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    obtain ⟨h, k⟩ := hpos y hclosed i
    exact (endpoint_squared_height_deriv h k).const_mul (c i)
  have heq : (∑ i, c i*(-Q i y/2)) = -f'' y /2 := by
    calc
      _ = ∑ i, (c i*Q i y)*(-(1/2:ℝ)) := Finset.sum_congr rfl (fun i _ => by ring)
      _ = (∑ i, c i*Q i y)*(-(1/2:ℝ)) := (Finset.sum_mul ..).symm
      _ = _ := by dsimp only [f'']; ring
  rw [heq] at dV
  apply boundary_curvature_nonneg dV
  intro v hv
  simpa only [V, X, endpointWeight, endpointAtSquare, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] using hvert y hclosed v hv
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open Set Krzyz.OuterPair
structure CoreDistances (L lj rj li ri δ : ℝ) : Prop where
  left_total : lj+rj = L
  reflected_total : li+ri = L
  left : δ < lj
  right : δ < rj
  reflected_left : δ < li
  reflected_right : δ < ri
theorem actualCoreDistances {m j : ℕ} {α β : ℝ} (hj : 1 ≤ j) (hhalf : 2*j ≤ m)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000) :
    let T := 2*Real.pi
    CoreDistances (gapSpan T α β m) (gapDistance T α j) (gapDistance T β (m-j))
      (gapDistance T α (m-j)) (gapDistance T β j) (Real.pi/2-1) := by
  have hb (n : ℕ) (hn : 1 ≤ n) (s : ℝ) (hs : |s| ≤ 881/1000) :
      Real.pi/2-1 < gapDistance (2*Real.pi) s n := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp := mul_le_mul_of_nonneg_right hn' (show 0 ≤ 2*Real.pi by positivity)
    unfold gapDistance
    linarith only [hp, (abs_le.mp hs).2, Real.pi_gt_three]
  have hcast : ((m-j : ℕ) : ℝ) = (m : ℝ)-(j : ℝ) := Nat.cast_sub (by omega)
  have hi : 1 ≤ m-j := by omega
  refine ⟨?_, ?_, hb j hj α hα, hb _ hi β hβ, hb _ hi α hα, hb j hj β hβ⟩ <;>
    unfold gapDistance gapSpan <;> rw [hcast] <;> ring
theorem reflectedPair_core {L t lj rj li ri δ : ℝ} (h : CoreDistances L lj rj li ri δ)
    (vert : ∀ y ∈ Icc (-δ) δ, ∀ v : ℝ, 0 < v →
      reflectedPair L t lj li (lj+y) (rj-y) (ri+y) (li-y) v ≤
      reflectedPair L t lj li (lj+y) (rj-y) (ri+y) (li-y) 0) :
    ConvexOn ℝ (Icc (-δ) δ) (fun y => reflectedPair L t lj li (lj+y) (rj-y) (ri+y) (li-y) 0) := by
  let a : Fin 4 → ℝ := ![lj,rj,li,ri]
  let d : Fin 4 → ℝ := ![1,-1,-1,1]
  let c : Fin 4 → ℝ := ![leftCoefficient L t lj,rightCoefficient L t lj,
    leftCoefficient L t li,rightCoefficient L t li]
  have horient (i : Fin 4) : d i*d i = 1 := by fin_cases i <;> norm_num [d]
  have hp (y : ℝ) (hy : y ∈ Icc (-δ) δ) (i : Fin 4) :
      0 < a i+d i*y ∧ 0 < L-(a i+d i*y) := by
    fin_cases i <;> dsimp [a,d] <;> constructor <;>
      linarith only [h.left_total,h.reflected_total,h.left,h.right,h.reflected_left,
        h.reflected_right,hy.1,hy.2]
  have hsum (y v : ℝ) :
      (∑ i, c i * endpointWeight (a i+d i*y) (L-(a i+d i*y)) v) =
        reflectedPair L t lj li (lj+y) (rj-y) (ri+y) (li-y) v := by
    have h1 : L-(lj+y) = rj-y := by linarith only [h.left_total]
    have h2 : L-(rj-y) = lj+y := by linarith only [h.left_total]
    have h3 : L-(li-y) = ri+y := by linarith only [h.reflected_total]
    have h4 : L-(ri+y) = li-y := by linarith only [h.reflected_total]
    simp [Fin.sum_univ_succ, a, c, d, reflectedPair, ← sub_eq_add_neg, h1, h2, h3, h4, add_assoc]
  have hconv := endpoint_sum_convex_of_vertical_comparison (convex_Icc (-δ) δ) L c a d
    horient hp (fun y hy v hv => by rw [hsum y v, hsum y 0]; exact vert y hy v hv)
  apply hconv.congr
  intro y hy
  have hboundary : (∑ i, c i * boundaryValue L (a i+d i*y)) =
      ∑ i, c i * endpointWeight (a i+d i*y) (L-(a i+d i*y)) 0 := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x => c i*x) (endpointWeight_zero (hp y hy i).1 (hp y hy i).2).symm
  exact hboundary.trans (hsum y 0)
theorem reflected_boundary_core_of_vertical {L t l r a b δ : ℝ}
    (htotal : l+r = L) (hreflected : a+b = L)
    (hl : δ < l) (hr : δ < r) (ha : δ < a) (hb : δ < b)
    (vert : ∀ y ∈ Icc (-δ) δ, ∀ v : ℝ, 0 < v →
      reflectedPair L t l a (l+y) (r-y) (b+y) (a-y) v ≤
      reflectedPair L t l a (l+y) (r-y) (b+y) (a-y) 0) :
    ConvexOn ℝ (Icc (-δ) δ) (fun y => reflectedPair L t l a (l+y) (r-y) (b+y) (a-y) 0) :=
  reflectedPair_core ⟨htotal, hreflected, hl, hr, ha, hb⟩ vert
theorem physicalPair_core_of_vertical {m j : ℕ} {α β t : ℝ}
    (hj : 1 ≤ j) (hhalf : 2*j ≤ m) (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000)
    (vert : ∀ y : ℝ, |y| ≤ Real.pi/2-1 → ∀ v : ℝ, 0 < v →
      physicalPair m j α β y t v ≤ physicalPair m j α β y t 0) :
    ConvexOn ℝ (Icc (-(Real.pi/2-1)) (Real.pi/2-1)) (fun y => physicalPair m j α β y t 0) := by
  apply reflectedPair_core (t := t) (actualCoreDistances hj hhalf hα hβ)
  exact fun y hy v hv => vert y (abs_le.mpr hy) v hv
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open MeasureTheory Set Krzyz.HandChord Krzyz.HandAddendum Krzyz.ReferenceProfile
open Krzyz.ReferenceResidual Krzyz.ReferenceNear
theorem weight_nonnegative {L s x : ℝ} (hL : 0 < L) (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc 0 L) :
    0 ≤ handWeight L (-s) x := by
  have hd : 1- -s*(2*x/L-1) = (1-s)+2*s*(x/L) := by ring
  rw [handWeight,hd]
  exact div_nonneg (Real.sqrt_nonneg _) (add_nonneg (sub_nonneg.2 hs.2)
    (mul_nonneg (mul_nonneg (by norm_num) hs.1) (div_nonneg hx.1 hL.le)))
theorem integrable_hand_weight {L s : ℝ} (hL : 0 < L) (hs : s ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (handWeight L (-s)) volume 0 L := by
  have hi := ((Krzyz.RightHalfPlaneVerticalIntegral.integrableOn_inv_sqrt_distance_Icc hL.le 0).mono_set
    Ioo_subset_Icc_self).const_mul (L*Real.sqrt L)
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).2
  have hmeas : Measurable (handWeight L (-s)) := by unfold handWeight; fun_prop
  apply hi.mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 L) measurableSet_Ioo] with x hx
  have hq : x/L ≤ 1 := (div_le_one hL).2 hx.2.le
  have hq0 := div_pos hx.1 hL
  have hd : x/L ≤ 1- -s*(2*x/L-1) := by
    apply sub_nonneg.mp
    rw [show 1- -s*(2*x/L-1)-x/L = (1-s)*(1-x/L)+s*(x/L) by ring]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hq)) (mul_nonneg hs.1 hq0.le)
  have htop : Real.sqrt (x*(L-x)) ≤ Real.sqrt x*Real.sqrt L := by
    rw [Real.sqrt_mul hx.1.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hx.1])) (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg (weight_nonnegative hL hs ⟨hx.1.le, hx.2.le⟩)]
  apply (div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) htop hq0 hd).trans
  rw [sub_zero,abs_of_pos hx.1]
  change Real.sqrt x*Real.sqrt L/(x/L) ≤ L*Real.sqrt L*(Real.sqrt x)⁻¹
  apply le_of_eq
  field_simp [hL.ne',hx.1.ne',(Real.sqrt_pos.2 hx.1).ne']
  rw [Real.sq_sqrt hx.1.le]
theorem bounded_weight_product {L s B : ℝ} (hL : 0 < L) (hs : s ∈ Icc (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    IntervalIntegrable (fun x => f x*handWeight L (-s) x) volume 0 L := by
  have hi := (integrable_hand_weight hL hs).const_mul B
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le] at hi ⊢
  apply hi.mono' ((hf.mul (by unfold handWeight; fun_prop)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 L) measurableSet_Ioc] with x hx
  change ‖f x * handWeight L (-s) x‖ ≤ B * handWeight L (-s) x
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (weight_nonnegative hL hs ⟨hx.1.le,hx.2⟩)]
  exact mul_le_mul_of_nonneg_right (hB x) (weight_nonnegative hL hs ⟨hx.1.le,hx.2⟩)
theorem abs_spanLoad_le (m : ℕ) (z : ℝ) : |spanLoad m z| ≤ (m:ℝ)+2 := by
  unfold spanLoad
  split_ifs
  · have h0 := Finset.sum_nonneg (s := Finset.range m) (fun j _ => exterior_nonneg (rayDistance z j))
    have h1 := Finset.sum_le_sum (s := Finset.range m) (fun j _ => exterior_le_one (rayDistance z j))
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h1
    have hc : contact (latticeDistance z) ≤ 2 := by
      unfold contact
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [sq_nonneg (contactParameter (latticeDistance z))]
    exact abs_le.2 ⟨by linarith only [hc,h0,Nat.cast_nonneg (α:=ℝ) m],
      by linarith only [h1,one_le_contact (latticeDistance z)]⟩
  · simp only [abs_zero]
    positivity
theorem integral_shift_gap {L s l : ℝ} (hL : 0 < L) (hs : 0 < s) (hs' : s ≤ 1) :
    (∫ x in (0:ℝ)..L, gapKernel (x-l)*handWeight L (-s) x) =
      L/(2*s)*contribution gapKernel l (L-l) (poleFromSlope L s) := by
  let t := poleFromSlope L s
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hL.le (sub_nonneg.2 hs')) (by positivity)
  let f := fun y : ℝ => gapKernel y * (Real.sqrt ((l+y)*(L-l-y))/(l+y+t))
  have hshift := intervalIntegral.integral_comp_add_right (f:=f) (a:=(0:ℝ)) (b:=L) (-l)
  rw [zero_add, ← sub_eq_add_neg] at hshift
  change _ = L/(2*s)*(∫ y in -l..L-l, f y)
  rw [← hshift,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le hL.le
  intro x hx
  have hden : 1- -s*(2*x/L-1) = 2*s*(x+t)/L := by
    dsimp only [t,poleFromSlope]
    field_simp [hL.ne',hs.ne']
    ring
  change gapKernel (x-l)*(Real.sqrt (x*(L-x))/(1- -s*(2*x/L-1))) =
    L/(2*s)*(gapKernel (x+ -l)*(Real.sqrt ((l+(x+ -l))*(L-l-(x+ -l)))/(l+(x+ -l)+t)))
  rw [← sub_eq_add_neg,show l+(x-l)=x by ring,show L-l-(x-l)=L-x by ring,hden]
  field_simp [hs.ne',hL.ne',(add_pos_of_pos_of_nonneg hx.1 ht).ne']
theorem handMoment_le_signed_gap_sum {n : ℕ} {α β s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hL : 0 < spanLength (n+1) α β) :
    let L := spanLength (n+1) α β
    handMoment (n+1) α β (-s) ≤ L/(2*s)*∑ j ∈ Finset.range n,
      contribution gapKernel (internalGapCenter (j+1)-α) (L-(internalGapCenter (j+1)-α)) (poleFromSlope L s) := by
  let L := spanLength (n+1) α β
  let l := fun j => internalGapCenter (j+1)-α
  have hload : IntervalIntegrable (fun x => spanLoad (n+1) (α+x)*handWeight L (-s) x) volume 0 L :=
    bounded_weight_product hL ⟨hs.le,hs'⟩
    ((Krzyz.ReferenceFiniteAngular.measurable_spanLoad (n+1)).comp (measurable_const.add measurable_id))
    (fun x => abs_spanLoad_le (n+1) (α+x))
  have hm (j : ℕ) : Measurable (fun x => gapKernel (x-l j)) :=
    (continuous_gapExterior.sub continuous_gapDeficit).measurable.comp (measurable_id.sub measurable_const)
  have hgap (j : ℕ) : IntervalIntegrable (fun x => gapKernel (x-l j)*handWeight L (-s) x) volume 0 L := by
    apply bounded_weight_product hL ⟨hs.le,hs'⟩ (hm j) (B := 2)
    intro x
    have he : gapExterior (x-l j) ≤ 1 := exterior_le_one _
    unfold gapKernel
    exact abs_le.2 ⟨by linarith only [gapExterior_nonneg (x-l j),gapDeficit_le_two (x-l j)],
      by linarith only [gapDeficit_nonneg (x-l j),he]⟩
  have hsum : IntervalIntegrable (fun x => ∑ j ∈ Finset.range n, gapKernel (x-l j)*handWeight L (-s) x)
      volume 0 L := by
    have heq : (∑ j ∈ Finset.range n, fun x : ℝ => gapKernel (x-l j)*handWeight L (-s) x) =
        fun x : ℝ => ∑ j ∈ Finset.range n, gapKernel (x-l j)*handWeight L (-s) x := by
      funext x
      simp only [Finset.sum_apply]
    rw [← heq]
    exact IntervalIntegrable.sum (Finset.range n) (fun j _ => hgap j)
  change (∫ x in (0:ℝ)..L, spanLoad (n+1) (α+x)*handWeight L (-s) x) ≤ _
  calc
    _ ≤ ∫ x in (0:ℝ)..L, ∑ j ∈ Finset.range n, gapKernel (x-l j)*handWeight L (-s) x := by
      apply intervalIntegral.integral_mono_on hL.le hload hsum
      intro x hx
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (weight_nonnegative hL ⟨hs.le,hs'⟩ hx)
      apply (spanLoad_le_internal_gaps n (α+x)).trans_eq
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg gapKernel (by dsimp only [l]; ring)
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun j _ => hgap j),Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => integral_shift_gap hL hs hs')
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open MeasureTheory Set
theorem endpointWeight_zero_total (h k : ℝ) : endpointWeight h k 0 = Real.sqrt (k/h) := by
  unfold endpointWeight
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, sub_zero]
  rw [← mul_pow, Real.sqrt_sq_eq_abs]
  by_cases hh : h = 0
  · simp [hh]
  by_cases hhk : 0 ≤ h*k
  · rw [abs_of_nonneg hhk]
    congr 1
    field_simp [hh]
    ring
  · rw [abs_of_nonpos (le_of_not_ge hhk),neg_add_cancel,zero_div,Real.sqrt_zero]
    apply (Real.sqrt_eq_zero_of_nonpos _).symm
    rw [show k/h = (h*k)/h^2 by field_simp [hh]]
    exact div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hhk) (sq_nonneg _)
noncomputable def spanEdge (h k y : ℝ) := Real.sqrt ((k-y)/(h+y))
theorem spanEdge_support {h k : ℝ} (hh : 0 < h) (hk : 0 < k) {y : ℝ}
    (hy : y ∉ Ioo (-h) k) : spanEdge h k y = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  by_cases hl : -h < y
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le_of_not_gt (fun hz => hy ⟨hl,hz⟩)))
      (by linarith only [hl])
  · have hy' : y ≤ -h := le_of_not_gt hl
    exact div_nonpos_of_nonneg_of_nonpos (by linarith only [hy',hh,hk]) (by linarith only [hy'])
theorem spanEdge_integrable {h k : ℝ} (hh : 0 < h) (hk : 0 < k) : Integrable (spanEdge h k) := by
  have hab : -h ≤ k := by linarith only [hh,hk]
  have hloc := ((Krzyz.RightHalfPlaneVerticalIntegral.integrableOn_inv_sqrt_distance_Icc hab (-h)).mono_set
    Ioo_subset_Icc_self).const_mul (Real.sqrt (h+k))
  have hm : Measurable (spanEdge h k) := by unfold spanEdge; fun_prop
  have hmem : IntegrableOn (spanEdge h k) (Ioo (-h) k) := by
    apply hloc.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo (-h) k) measurableSet_Ioo] with y hy
    have hpos : 0 < h+y := by linarith only [hy.1]
    rw [spanEdge, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div (sub_pos.2 hy.2).le,
      sub_neg_eq_add, add_comm y h, abs_of_nonneg hpos.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [hy.1])) (Real.sqrt_nonneg _)
  have hc : (Ioo (-h) k).indicator (spanEdge h k) = spanEdge h k := by
    funext y
    by_cases hy : y ∈ Ioo (-h) k
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, spanEdge_support hh hk hy]
  rw [← hc]
  exact hmem.integrable_indicator measurableSet_Ioo
theorem line_weight_integrable {W : ℝ → ℝ} {v : ℝ} (hv : 0 < v) (hW : Integrable W) :
    Integrable (fun y => lineKernel v y*W y) := by
  have hP : Measurable (lineKernel v) := by unfold lineKernel; fun_prop
  apply (hW.norm.const_mul (1/(Real.pi*v))).mono' (hP.aestronglyMeasurable.mul hW.aestronglyMeasurable)
  filter_upwards with y
  have hp : 0 ≤ lineKernel v y := div_nonneg hv.le (by positivity)
  have hmax : lineKernel v y ≤ 1/(Real.pi*v) := by
    apply (div_le_div_iff₀ (by positivity) (mul_pos Real.pi_pos hv)).2
    nlinarith only [mul_nonneg Real.pi_pos.le (sq_nonneg y)]
  rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right hmax (norm_nonneg _)
theorem full_edge_integral {h k v : ℝ} (hh : 0 < h) (hk : 0 < k) (hv : 0 < v) :
    (∫ y, lineKernel v y*spanEdge h k y) = endpointWeight h k v := by
  rw [← poisson_endpoint_weight hh hk hv]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  change lineKernel v y*spanEdge h k y = 0
  rw [spanEdge_support hh hk hy,mul_zero]
theorem full_edge_integral_reflect {h k v : ℝ} (hh : 0 < h) (hk : 0 < k) (hv : 0 < v) :
    (∫ y, lineKernel v y*spanEdge h k (-y)) = endpointWeight h k v := by
  have he := integral_neg_eq_self (fun y : ℝ => lineKernel v y*spanEdge h k y) volume
  simpa only [lineKernel,neg_sq] using he.trans (full_edge_integral hh hk hv)
noncomputable def chordPair (l r a b c d f g y : ℝ) :=
  c*spanEdge l r y + d*spanEdge r l (-y) + (f*spanEdge a b (-y)+g*spanEdge b a y)
theorem reflected_boundary_eq (L t l r a b y : ℝ) :
    reflectedPair L t l a (l+y) (r-y) (b+y) (a-y) 0 =
      chordPair l r a b (leftCoefficient L t l) (rightCoefficient L t l)
        (leftCoefficient L t a) (rightCoefficient L t a) y := by
  simp only [reflectedPair,chordPair,endpointWeight_zero_total,spanEdge,sub_neg_eq_add,← sub_eq_add_neg]
theorem chordPair_integrable {l r a b : ℝ} (hl : 0 < l) (hr : 0 < r) (ha : 0 < a)
    (hb : 0 < b) (c d f g : ℝ) : Integrable (chordPair l r a b c d f g) :=
  (((spanEdge_integrable hl hr).const_mul c).add ((spanEdge_integrable hr hl).comp_neg.const_mul d)).add
    (((spanEdge_integrable ha hb).comp_neg.const_mul f).add ((spanEdge_integrable hb ha).const_mul g))
theorem integral_add_four {F G H K : ℝ → ℝ} (hF : Integrable F) (hG : Integrable G)
    (hH : Integrable H) (hK : Integrable K) :
    (∫ y, F y+G y+(H y+K y)) = (∫ y, F y)+(∫ y, G y)+((∫ y, H y)+(∫ y, K y)) := by
  calc
    _ = (∫ y, F y+G y)+(∫ y, H y+K y) := integral_add (hF.add hG) (hH.add hK)
    _ = _ := by rw [integral_add hF hG,integral_add hH hK]
theorem reflected_pair_poisson_integral {l r a b v : ℝ} (hl : 0 < l) (hr : 0 < r)
    (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) (L t : ℝ) :
    (∫ y, lineKernel v y * reflectedPair L t l a (l+y) (r-y) (b+y) (a-y) 0) =
      reflectedPair L t l a l r b a v := by
  let c := leftCoefficient L t l
  let d := rightCoefficient L t l
  let f := leftCoefficient L t a
  let g := rightCoefficient L t a
  let P := lineKernel v
  have h1 := (line_weight_integrable hv (spanEdge_integrable hl hr)).const_mul c
  have h2 := (line_weight_integrable hv (spanEdge_integrable hr hl).comp_neg).const_mul d
  have h3 := (line_weight_integrable hv (spanEdge_integrable ha hb).comp_neg).const_mul f
  have h4 := (line_weight_integrable hv (spanEdge_integrable hb ha)).const_mul g
  have heq (y : ℝ) : P y*reflectedPair L t l a (l+y) (r-y) (b+y) (a-y) 0 =
      c*(P y*spanEdge l r y)+d*(P y*spanEdge r l (-y)) +
        (f*(P y*spanEdge a b (-y))+g*(P y*spanEdge b a y)) := by
    rw [reflected_boundary_eq]
    dsimp only [chordPair,c,d,f,g]
    ring
  change (∫ y, P y*_) = _
  simp_rw [heq]
  dsimp only [P]
  rw [integral_add_four h1 h2 h3 h4]
  simp only [integral_const_mul,full_edge_integral hl hr hv,full_edge_integral_reflect hr hl hv,
    full_edge_integral_reflect ha hb hv,full_edge_integral hb ha hv,reflectedPair,c,d,f,g]
open Krzyz.HandChord Krzyz.ReferenceProfile
theorem reflected_signed_gap_integral {l r a b L t : ℝ} (hl : 0 < l) (hr : 0 < r)
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (ht : 0 ≤ t)
    (hcont : ContinuousOn (fun y => reflectedPair L t l a (l+y) (r-y) (b+y) (a-y) 0)
      (Icc (-contactRadius) contactRadius))
    (hconv : ConvexOn ℝ (Icc (-contactRadius) contactRadius)
      (fun y => reflectedPair L t l a (l+y) (r-y) (b+y) (a-y) 0))
    (hvert : ∀ v : ℝ, 0 < v → reflectedPair L t l a l r b a v < reflectedPair L t l a l r b a 0) :
    (∫ y, (gapExterior y-gapDeficit y)*reflectedPair L t l a (l+y) (r-y) (b+y) (a-y) 0) < 0 := by
  let W := fun y => reflectedPair L t l a (l+y) (r-y) (b+y) (a-y) 0
  have hwi : Integrable W := by
    dsimp only [W]
    simp_rw [reflected_boundary_eq]
    exact chordPair_integrable hl hr ha hb _ _ _ _
  have hwm : Measurable W := by
    dsimp only [W]
    simp_rw [reflected_boundary_eq]
    unfold chordPair spanEdge
    fun_prop
  have hwp (y : ℝ) : 0 ≤ W y := by
    unfold W reflectedPair endpointWeight leftCoefficient rightCoefficient
    positivity
  have hcomp (v : ℝ) (hv : 0 < v) : (∫ y, lineKernel v y*W y) < W 0 := by
    dsimp only [W]
    rw [reflected_pair_poisson_integral hl hr ha hb hv]
    simpa only [add_zero, sub_zero] using hvert v hv
  have hs := actual_signed_gap_negative hwm hwi hwp hcont hconv hcomp
  have hFi : Integrable (fun y => gapExterior y*W y) := by
    apply hwi.mono' (continuous_gapExterior.measurable.mul hwm).aestronglyMeasurable
    filter_upwards with y
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (gapExterior_nonneg _) (hwp _))]
    have hbound : gapExterior y ≤ 1 := exterior_le_one _
    calc
      gapExterior y*W y ≤ 1*W y := mul_le_mul_of_nonneg_right hbound (hwp y)
      _ = W y := one_mul _
  have hDi : Integrable (fun y => gapDeficit y*W y) := by
    apply (hwi.const_mul 2).mono' (continuous_gapDeficit.measurable.mul hwm).aestronglyMeasurable
    filter_upwards with y
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (gapDeficit_nonneg _) (hwp _))]
    exact mul_le_mul_of_nonneg_right (gapDeficit_le_two _) (hwp y)
  change (∫ y, (gapExterior y-gapDeficit y)*W y) < 0
  simp only [sub_mul]
  rw [integral_sub hFi hDi]
  exact hs
theorem gap_edge_integrable {W : ℝ → ℝ} (hW : Integrable W) :
    Integrable (fun y => gapKernel y*W y) := by
  have hk : Measurable gapKernel := (continuous_gapExterior.sub continuous_gapDeficit).measurable
  apply (hW.norm.const_mul 2).mono' (hk.aestronglyMeasurable.mul hW.aestronglyMeasurable)
  filter_upwards with y
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hf : gapExterior y ≤ 1 := exterior_le_one _
  exact abs_le.2 ⟨by unfold gapKernel; linarith only [gapExterior_nonneg y,gapDeficit_le_two y],
    by unfold gapKernel; linarith only [gapDeficit_nonneg y,hf]⟩
theorem edge_left {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    (∫ y, gapKernel y*spanEdge h k y) = leftEndpoint gapKernel h k := by
  unfold leftEndpoint
  rw [intervalIntegral.integral_of_le (show -h ≤ k by linarith only [hh,hk]), integral_Ioc_eq_integral_Ioo]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  change gapKernel y*spanEdge h k y = 0
  rw [spanEdge_support hh hk hy,mul_zero]
theorem edge_left_reflect {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    (∫ y, gapKernel y*spanEdge h k (-y)) = leftEndpoint gapKernel h k := by
  have h := integral_neg_eq_self (fun y : ℝ => gapKernel y*spanEdge h k y) volume
  have heven (y : ℝ) : gapKernel (-y) = gapKernel y := by simp [gapKernel,gapExterior,gapDeficit]
  simpa only [heven] using h.trans (edge_left hh hk)
theorem right_eq_left_swap {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    rightEndpoint gapKernel h k = leftEndpoint gapKernel k h := by
  rw [← edge_left_reflect hk hh, rightEndpoint, intervalIntegral.integral_of_le
    (show -h ≤ k by linarith only [hh,hk]), integral_Ioc_eq_integral_Ioo]
  have he (y : ℝ) : Real.sqrt ((h+y)/(k-y)) = spanEdge k h (-y) := by
    simp only [spanEdge,sub_neg_eq_add,← sub_eq_add_neg]
  simp_rw [he]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hout : -y ∉ Ioo (-k) h := by
    intro hn
    exact hy ⟨by linarith only [hn.2],by linarith only [hn.1]⟩
  rw [spanEdge_support hk hh hout,mul_zero]
theorem integrated_chord_pair {l r a b : ℝ} (hl : 0 < l) (hr : 0 < r) (ha : 0 < a)
    (hb : 0 < b) (c d f g : ℝ) :
    (∫ y, gapKernel y*chordPair l r a b c d f g y) =
      c*leftEndpoint gapKernel l r + d*rightEndpoint gapKernel l r +
        (f*leftEndpoint gapKernel a b + g*rightEndpoint gapKernel a b) := by
  have h1 := (gap_edge_integrable (spanEdge_integrable hl hr)).const_mul c
  have h2 := (gap_edge_integrable (spanEdge_integrable hr hl).comp_neg).const_mul d
  have h3 := (gap_edge_integrable (spanEdge_integrable ha hb).comp_neg).const_mul f
  have h4 := (gap_edge_integrable (spanEdge_integrable hb ha)).const_mul g
  have he (y : ℝ) : gapKernel y*chordPair l r a b c d f g y =
      c*(gapKernel y*spanEdge l r y)+d*(gapKernel y*spanEdge r l (-y))+
        (f*(gapKernel y*spanEdge a b (-y))+g*(gapKernel y*spanEdge b a y)) := by unfold chordPair; ring
  simp_rw [he]
  rw [integral_add_four h1 h2 h3 h4]
  simp only [integral_const_mul,edge_left hl hr,edge_left_reflect hr hl,
    edge_left_reflect ha hb,edge_left hb ha,right_eq_left_swap hl hr,right_eq_left_swap ha hb]
theorem paired_contribution_negative {l r a b L t : ℝ}
    (hl : 27/5 ≤ l) (hr : 27/5 ≤ r) (ha : 27/5 ≤ a) (hb : 27/5 ≤ b)
    (hfirst : l+r = L) (hsecond : a+b = L) (ht : 0 ≤ t)
    (hcont : ContinuousOn (fun y => reflectedPair L t l a (l+y) (r-y) (b+y) (a-y) 0)
      (Icc (-contactRadius) contactRadius))
    (hconv : ConvexOn ℝ (Icc (-contactRadius) contactRadius)
      (fun y => reflectedPair L t l a (l+y) (r-y) (b+y) (a-y) 0))
    (hvert : ∀ v : ℝ, 0 < v → reflectedPair L t l a l r b a v < reflectedPair L t l a l r b a 0) :
    contribution gapKernel l r t + contribution gapKernel a b t < 0 := by
  have hl' : 0 < l := by linarith only [hl]
  have hr' : 0 < r := by linarith only [hr]
  have ha' : 0 < a := by linarith only [ha]
  have hb' : 0 < b := by linarith only [hb]
  have hL : 0 < L := by linarith only [hl',hr',hfirst]
  have h := reflected_signed_gap_integral hl' hr' ha' hb' hL ht hcont hconv hvert
  change (∫ y, gapKernel y*reflectedPair L t l a (l+y) (r-y) (b+y) (a-y) 0) < 0 at h
  simp_rw [reflected_boundary_eq] at h
  rw [integrated_chord_pair hl' hr' ha' hb'] at h
  have hleft := contribution_le_chord gapKernel hl' hr' ht (actual_slope_strictConvex hl hr).convexOn
  have hright := contribution_le_chord gapKernel ha' hb' ht (actual_slope_strictConvex ha hb).convexOn
  apply lt_of_le_of_lt (add_le_add hleft hright)
  simpa only [leftCoefficient, rightCoefficient, hfirst, hsecond,
    show L-l=r by linarith only [hfirst],show L-a=b by linarith only [hsecond]] using h
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open Set Krzyz.HandChord Krzyz.HandAddendum Krzyz.ReferenceProfile Krzyz.ReferenceNear
open Krzyz.OuterPair
theorem spanLength_eq_gapSpan (m : ℕ) (α β : ℝ) :
    spanLength m α β = gapSpan (2*Real.pi) α β m := by
  unfold spanLength gapSpan
  ring
theorem reflected_boundary_core_continuous {l r a b L t : ℝ}
    (hl : 27/5 ≤ l) (hr : 27/5 ≤ r) (ha : 27/5 ≤ a) (hb : 27/5 ≤ b) :
    ContinuousOn (fun y => reflectedPair L t l a (l+y) (r-y) (b+y) (a-y) 0)
      (Icc (-contactRadius) contactRadius) := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  change -(Real.pi/2-1) ≤ y ∧ y ≤ Real.pi/2-1 at hy
  have h1 : l+y ≠ 0 := ne_of_gt (by linarith only [hl,hy.1,Real.pi_lt_four])
  have h2 : r-y ≠ 0 := ne_of_gt (by linarith only [hr,hy.2,Real.pi_lt_four])
  have h3 : a-y ≠ 0 := ne_of_gt (by linarith only [ha,hy.2,Real.pi_lt_four])
  have h4 : b+y ≠ 0 := ne_of_gt (by linarith only [hb,hy.1,Real.pi_lt_four])
  simp_rw [reflectedPair, endpointWeight_zero_total]
  fun_prop (disch := assumption)
theorem signed_gap_pair_negative_of_vertical
    {m j : ℕ} {α β t : ℝ} (hj : 1 ≤ j) (hhalf : 2*j ≤ m)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000) (ht : 0 ≤ t)
    (vert : ∀ y : ℝ, |y| ≤ Real.pi/2-1 → ∀ v : ℝ, 0 < v →
      physicalPair m j α β y t v < physicalPair m j α β y t 0) :
    let L := spanLength m α β
    let g := fun k => contribution gapKernel (internalGapCenter k-α) (L-(internalGapCenter k-α)) t
    g j + g (m-j) < 0 := by
  let T := 2*Real.pi
  let L := gapSpan T α β m
  let l := gapDistance T α j
  let r := gapDistance T β (m-j)
  let a := gapDistance T α (m-j)
  let b := gapDistance T β j
  have bound (n : ℕ) (hn : 1 ≤ n) (u : ℝ) (hu : |u| ≤ 881/1000) :
      27/5 ≤ gapDistance T u n := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hp := mul_le_mul_of_nonneg_right hn' (show 0 ≤ T by dsimp [T]; positivity)
    unfold gapDistance
    dsimp only [T] at hp ⊢
    linarith only [hp, (abs_le.mp hu).2, Real.pi_gt_d6]
  have hi : 1 ≤ m-j := by omega
  have hl := bound j hj α hα
  have hr := bound (m-j) hi β hβ
  have ha := bound (m-j) hi α hα
  have hb := bound j hj β hβ
  have hcast : ((m-j : ℕ) : ℝ) = (m:ℝ)-(j:ℝ) := Nat.cast_sub (by omega)
  have hfirst : l+r = L := by dsimp [l,r,L,gapDistance,gapSpan]; rw [hcast]; ring
  have hsecond : a+b = L := by dsimp [a,b,L,gapDistance,gapSpan]; rw [hcast]; ring
  change contribution gapKernel l (spanLength m α β-l) t +
    contribution gapKernel a (spanLength m α β-a) t < 0
  rw [show spanLength m α β = L from spanLength_eq_gapSpan ..,
    show L-l=r by linarith only [hfirst], show L-a=b by linarith only [hsecond]]
  apply paired_contribution_negative hl hr ha hb hfirst hsecond ht
  · exact reflected_boundary_core_continuous hl hr ha hb
  · exact physicalPair_core_of_vertical hj hhalf hα hβ (fun y hy v hv => (vert y hy v hv).le)
  · intro v hv
    have h := vert 0 (by rw [abs_zero]; linarith only [Real.pi_gt_three]) v hv
    simpa only [physicalPair, add_zero, sub_zero] using h
theorem paired_range_sum_negative {n : ℕ} (hn : 0 < n) (g : ℕ → ℝ)
    (hp : ∀ j : ℕ, 1 ≤ j → 2*j ≤ n+1 → g j+g (n+1-j) < 0) :
    (∑ k ∈ Finset.range n, g (k+1)) < 0 := by
  let f := fun k => g (k+1)
  have hpair (k : ℕ) (hk : k ∈ Finset.range n) : f k+f (n-1-k) < 0 := by
    have hkn := Finset.mem_range.mp hk
    change g (k+1)+g (n-1-k+1) < 0
    rw [show n-1-k+1 = n+1-(k+1) by omega]
    by_cases hhalf : 2*(k+1) ≤ n+1
    · exact hp (k+1) (by omega) hhalf
    · rw [add_comm]
      have h := hp (n+1-(k+1)) (by omega) (by omega)
      rw [show n+1-(n+1-(k+1)) = k+1 by omega] at h
      exact h
  have hne : (Finset.range n).Nonempty := ⟨0,Finset.mem_range.mpr hn⟩
  have hsum := Finset.sum_lt_sum_of_nonempty (g := fun _ => (0:ℝ)) hne hpair
  rw [Finset.sum_add_distrib,Finset.sum_range_reflect,Finset.sum_const_zero] at hsum
  change (∑ k ∈ Finset.range n, f k) < 0
  linarith only [hsum]
theorem handMoment_negative_of_vertical {m : ℕ} {α β s : ℝ}
    (hm : 2 ≤ m) (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000)
    (hs : 0 < s) (hs' : s ≤ 1)
    (vert : ∀ j : ℕ, 1 ≤ j → 2*j ≤ m → ∀ y : ℝ, |y| ≤ Real.pi/2-1 →
      ∀ v : ℝ, 0 < v →
        physicalPair m j α β y (poleFromSlope (spanLength m α β) s) v <
        physicalPair m j α β y (poleFromSlope (spanLength m α β) s) 0) :
    handMoment m α β (-s) < 0 := by
  cases m with
  | zero => omega
  | succ n =>
    let L := spanLength (n+1) α β
    let t := poleFromSlope L s
    let g := fun j => contribution gapKernel (internalGapCenter j-α) (L-(internalGapCenter j-α)) t
    have hm' : (2:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hm
    have hL : 0 < L := by
      change 0 < spanLength (n+1) α β
      rw [spanLength_eq_gapSpan]
      unfold gapSpan
      linarith only [mul_le_mul_of_nonneg_right hm' (show 0 ≤ 2*Real.pi by positivity),
        (abs_le.mp hα).2,(abs_le.mp hβ).2,Real.pi_gt_three]
    have ht : 0 ≤ t := div_nonneg (mul_nonneg hL.le (sub_nonneg.mpr hs')) (by positivity)
    have hsum := paired_range_sum_negative (n:=n) (by omega) g (fun j hj hh =>
      signed_gap_pair_negative_of_vertical hj hh hα hβ ht (vert j hj hh))
    exact (handMoment_le_signed_gap_sum hs hs' hL).trans_lt
      (mul_neg_of_pos_of_neg (div_pos hL (by positivity)) hsum)
theorem residual_handMoment_negative {m : ℕ} {α β s : ℝ}
    (hm : 4 ≤ m) (hm' : m ≤ 29) (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000)
    (hs : 0 < s) (hs' : s ≤ 1) (hresidual : ¬ slopeTailTest (spanLength m α β) s) :
    handMoment m α β (-s) < 0 := by
  rw [spanLength_eq_gapSpan] at hresidual
  apply handMoment_negative_of_vertical (by omega) hα hβ hs hs'
  intro j hj hh y hy v hv
  rw [spanLength_eq_gapSpan]
  exact inequality_thirteen_at_slope hm hm' hj hh hα hβ hy hs hs' hv hresidual
theorem small_span_handMoment_negative {m : ℕ} {α β s : ℝ}
    (hm : 2 ≤ m) (hm' : m ≤ 3) (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000)
    (hs : 0 < s) (hs' : s ≤ 1) : handMoment m α β (-s) < 0 := by
  apply handMoment_negative_of_vertical hm hα hβ hs hs'
  intro j hj hh y hy v hv
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hL : 0 < spanLength m α β := by
    rw [spanLength_eq_gapSpan]
    unfold gapSpan
    linarith only [mul_le_mul_of_nonneg_right hmR (show 0 ≤ 2*Real.pi by positivity),
      (abs_le.mp hα).2,(abs_le.mp hβ).2,Real.pi_gt_three]
  exact middle_span_pair_lt hm hh (by omega) hα hβ hy
    (div_nonneg (mul_nonneg hL.le (sub_nonneg.mpr hs')) (by positivity)) hv
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open Set MeasureTheory Krzyz.HandChord Krzyz.HandAddendum Krzyz.ReferenceProfile
open Krzyz.ReferenceResidual Krzyz.ReferenceNear Krzyz.OuterPair
theorem middle_leftEndpoint_neg {l r : ℝ}
    (hl : 27/5 ≤ l) (hr : 27/5 ≤ r)
    (hlm : (l+r)/4+contactRadius < l) (hrm : (l+r)/4+contactRadius < r) :
    leftEndpoint gapKernel l r < 0 := by
  let L := l+r
  have hl' : 0 < l := by linarith only [hl]
  have hr' : 0 < r := by linarith only [hr]
  have hL : 0 < L := add_pos hl' hr'
  have hL4 : 0 < (l+r)/4 := by positivity
  have hleft : leftCoefficient L 0 l = 1 := by
    simp [leftCoefficient, hL.ne', hl'.ne']
  have hright : rightCoefficient L 0 l = 0 := by simp [rightCoefficient]
  have vert (y : ℝ) (hy : y ∈ Icc (-contactRadius) contactRadius) (v : ℝ) (hv : 0 < v) :
      reflectedPair L 0 l l (l+y) (r-y) (r+y) (l-y) v <
      reflectedPair L 0 l l (l+y) (r-y) (r+y) (l-y) 0 := by
    have h1 : 0 < l+y := by linarith only [hL4, hlm, hy.1]
    have h2 : 0 < r-y := by linarith only [hL4, hrm, hy.2]
    have h3 : 0 < l-y := by linarith only [hL4, hlm, hy.2]
    have h4 : 0 < r+y := by linarith only [hL4, hrm, hy.1]
    have hm1 : l+y ≤ 3*(r-y) := by linarith only [hrm,hy.2]
    have hm2 : l-y ≤ 3*(r+y) := by linarith only [hrm,hy.1]
    simpa only [reflectedPair,hleft,hright,one_mul,zero_mul,add_zero] using
      add_lt_add (middle_weight_lt h1 h2 hv hm1) (middle_weight_lt h3 h4 hv hm2)
  have hc := reflected_boundary_core_of_vertical (L:=L) (t:=0) (l:=l) (a:=l)
    (r:=r) (b:=r) rfl rfl (by linarith only [hlm,hL4]) (by linarith only [hrm,hL4])
    (by linarith only [hlm,hL4]) (by linarith only [hrm,hL4])
    (fun y hy v hv => (vert y hy v hv).le)
  have hx := paired_contribution_negative hl hr hl hr (L:=L) (t:=0) rfl rfl le_rfl
    (reflected_boundary_core_continuous hl hr hl hr) hc (fun v hv => by
      have h := vert 0 ⟨neg_nonpos.mpr contactRadius_pos.le, contactRadius_pos.le⟩ v hv
      simpa only [add_zero,sub_zero] using h)
  rw [contribution_zero gapKernel hl' hr'] at hx
  linarith only [hx]
noncomputable def unweightedGap (l r : ℝ) : ℝ :=
  ∫ y in -l..r, gapKernel y * Real.sqrt ((l+y)*(r-y))
theorem middle_unweightedGap_negative {l r : ℝ}
    (hl : 27/5 ≤ l) (hr : 27/5 ≤ r)
    (hlm : (l+r)/4+contactRadius < l) (hrm : (l+r)/4+contactRadius < r) :
    unweightedGap l r < 0 := by
  have hl' : 0 < l := by linarith only [hl]
  have hr' : 0 < r := by linarith only [hr]
  have hL := add_pos hl' hr'
  have hle := middle_leftEndpoint_neg hl hr hlm hrm
  have hre : rightEndpoint gapKernel l r < 0 := by
    rw [right_eq_left_swap hl' hr']
    exact middle_leftEndpoint_neg hr hl (by rwa [add_comm r l]) (by rwa [add_comm r l])
  rw [← scaled_left_endpoint gapKernel hl' hr'] at hle
  rw [← scaled_right_endpoint gapKernel hl' hr'] at hre
  have hleft := neg_of_mul_neg_right hle (by positivity)
  have hright := neg_of_mul_neg_right hre (by positivity)
  have hends : -1/r ≤ 1/l := le_trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hr'.le)
    (one_div_pos.mpr hl').le
  have hs : l/(l+r)+r/(l+r) = 1 := by field_simp [hL.ne']
  have hb : l/(l+r)*(1/l)+r/(l+r)*(-1/r) = 0 := by field_simp [hL.ne',hl'.ne',hr'.ne']; ring
  have hc := (actual_slope_strictConvex hl hr).convexOn.2 (right_mem_Icc.mpr hends)
    (left_mem_Icc.mpr hends) (div_pos hl' hL).le (div_pos hr' hL).le hs
  simp only [smul_eq_mul, hb] at hc
  have hzero := lt_of_le_of_lt hc (add_neg (mul_neg_of_pos_of_neg (div_pos hl' hL) hleft)
    (mul_neg_of_pos_of_neg (div_pos hr' hL) hright))
  have hscale : unweightedGap l r = Real.sqrt (l*r)*slopeMoment gapKernel l r 0 := by
    rw [unweightedGap,slopeMoment,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    have hid : (l*r)*((1+y/l)*(1-y/r)) = (l+y)*(r-y) := by
      field_simp [hl'.ne',hr'.ne']
    simp only [zero_mul,add_zero,div_one,normalizedRoot]
    rw [← hid, Real.sqrt_mul (mul_pos hl' hr').le]
    ring
  rw [hscale]
  exact mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (mul_pos hl' hr')) hzero
theorem unweighted_shift (L l : ℝ) :
    (∫ x in (0:ℝ)..L, gapKernel (x-l)*Real.sqrt (x*(L-x))) = unweightedGap l (L-l) := by
  let f := fun y : ℝ => gapKernel y*Real.sqrt ((l+y)*(L-l-y))
  have h := intervalIntegral.integral_comp_add_right (f:=f) (a:=(0:ℝ)) (b:=L) (-l)
  rw [zero_add,← sub_eq_add_neg] at h
  change _ = ∫ y in -l..L-l, f y
  rw [← h]
  apply intervalIntegral.integral_congr
  intro x _
  change gapKernel (x-l)*Real.sqrt (x*(L-x)) =
    gapKernel (x+ -l)*Real.sqrt ((l+(x+ -l))*(L-l-(x+ -l)))
  rw [← sub_eq_add_neg,show l+(x-l)=x by ring,show L-l-(x-l)=L-x by ring]
theorem small_unweighted_gap {m j : ℕ} {α β : ℝ}
    (hm : m ≤ 3) (hj : 1 ≤ j) (hjm : j < m)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000) :
    let L := spanLength m α β
    let l := internalGapCenter j-α
    unweightedGap l (L-l) < 0 := by
  let T := 2*Real.pi
  let L := gapSpan T α β m
  let l := gapDistance T α j
  let r := gapDistance T β (m-j)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hcast : ((m-j : ℕ) : ℝ) = (m:ℝ)-(j:ℝ) := Nat.cast_sub (by omega)
  have hsum : l+r = L := by dsimp [l,r,L,gapDistance,gapSpan]; rw [hcast]; ring
  have hm' : (m:ℝ) ≤ 3 := by exact_mod_cast hm
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hi' : (1:ℝ) ≤ ((m-j:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m-j by omega)
  have hM := mul_le_mul_of_nonneg_right hm' hT
  have hJ := mul_le_mul_of_nonneg_right hj' hT
  have hI := mul_le_mul_of_nonneg_right hi' hT
  dsimp only [T] at hM hJ hI
  have hl : 27/5 ≤ l := by
    dsimp [l,gapDistance,T]; linarith only [hJ,(abs_le.mp hα).2,Real.pi_gt_d6]
  have hr : 27/5 ≤ r := by
    dsimp [r,gapDistance,T]; linarith only [hI,(abs_le.mp hβ).2,Real.pi_gt_d6]
  have hlm : (l+r)/4+contactRadius < l := by
    rw [hsum]; dsimp [L,l,gapSpan,gapDistance,T,contactRadius]
    linarith only [hM,hJ,(abs_le.mp hα).2,(abs_le.mp hβ).1]
  have hrm : (l+r)/4+contactRadius < r := by
    rw [hsum]; dsimp [L,r,gapSpan,gapDistance,T,contactRadius]
    linarith only [hM,hI,(abs_le.mp hβ).2,(abs_le.mp hα).1]
  change unweightedGap l (spanLength m α β-l) < 0
  rw [show spanLength m α β = L from spanLength_eq_gapSpan ..,show L-l=r by linarith only [hsum]]
  exact middle_unweightedGap_negative hl hr hlm hrm
theorem small_span_zero_handMoment_negative {m : ℕ} {α β : ℝ}
    (hm : 2 ≤ m) (hm' : m ≤ 3) (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000) :
    handMoment m α β 0 < 0 := by
  cases m with
  | zero => omega
  | succ n =>
    let L := spanLength (n+1) α β
    let l := fun j => internalGapCenter (j+1)-α
    let f := fun (j : ℕ) (x : ℝ) => gapKernel (x-l j)*Real.sqrt (x*(L-x))
    have hmR : (2:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hm
    have hL : 0 < L := by
      change 0 < spanLength (n+1) α β
      rw [spanLength_eq_gapSpan]
      unfold gapSpan
      linarith only [mul_le_mul_of_nonneg_right hmR (show 0 ≤ 2*Real.pi by positivity),
        (abs_le.mp hα).2,(abs_le.mp hβ).2,Real.pi_gt_three]
    have hload : IntervalIntegrable (fun x => spanLoad (n+1) (α+x)*Real.sqrt (x*(L-x))) volume 0 L := by
      simpa only [neg_zero, handWeight, zero_mul, sub_zero, div_one, Function.comp_apply,
        Pi.add_apply, id_eq] using
        (bounded_weight_product hL (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
          ((Krzyz.ReferenceFiniteAngular.measurable_spanLoad (n+1)).comp (measurable_const.add measurable_id))
          (fun x => abs_spanLoad_le (n+1) (α+x)))
    have hk : Continuous gapKernel := continuous_gapExterior.sub continuous_gapDeficit
    have hFi (j : ℕ) : IntervalIntegrable (f j) volume 0 L := by
      have hc : Continuous (f j) := (hk.comp (continuous_id.sub continuous_const)).mul
        (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id)))
      exact hc.intervalIntegrable ..
    have hsign (j : ℕ) (hj : j ∈ Finset.range n) : (∫ x in (0:ℝ)..L, f j x) < 0 := by
      rw [show (∫ x in (0:ℝ)..L, f j x) = unweightedGap (l j) (L-l j) from unweighted_shift L (l j)]
      exact small_unweighted_gap hm' (by omega) (by have := Finset.mem_range.mp hj; omega) hα hβ
    have hne : (Finset.range n).Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
    have htot := Finset.sum_lt_sum_of_nonempty (g := fun _ => (0:ℝ)) hne hsign
    have hsumInt : IntervalIntegrable (fun x => ∑ j ∈ Finset.range n, f j x) volume 0 L := by
      have hfun : (fun x => ∑ j ∈ Finset.range n, f j x) = ∑ j ∈ Finset.range n, f j := by
        funext x
        simp only [Finset.sum_apply]
      rw [hfun]
      exact IntervalIntegrable.sum (Finset.range n) (fun j _ => hFi j)
    rw [Finset.sum_const_zero] at htot
    change (∫ x in (0:ℝ)..L, spanLoad (n+1) (α+x)*handWeight L 0 x) < 0
    simp only [handWeight,zero_mul,sub_zero,div_one]
    calc
      _ ≤ ∫ x in (0:ℝ)..L, ∑ j ∈ Finset.range n, f j x := by
        apply intervalIntegral.integral_mono_on hL.le hload hsumInt
        intro x _
        simp only [f,← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        have hshift (j : ℕ) : α+x-internalGapCenter (j+1) = x-l j := by dsimp only [l]; ring
        simpa only [hshift] using spanLoad_le_internal_gaps n (α+x)
      _ = _ := intervalIntegral.integral_finsetSum (fun j _ => hFi j)
      _ < 0 := htot
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open HandAddendum ReferenceNear
theorem finite_span_handMoment_negative {m : ℕ} {α β s : ℝ} (hm : 2 ≤ m) (hm' : m ≤ 29)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000) (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    handMoment m α β (-s) < 0 := by
  by_cases hsmall : m ≤ 3
  · rcases eq_or_lt_of_le hs with he | hp
    · rw [← he,neg_zero]
      exact small_span_zero_handMoment_negative hm hsmall hα hβ
    · exact small_span_handMoment_negative hm hsmall hα hβ hp hs₁
  have hm₄ : 4 ≤ m := by omega
  have hlen : 233/10 ≤ spanLength m α β := by
    have hπ : (4:ℝ)*Real.pi ≤ (m:ℝ)*Real.pi :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm₄) Real.pi_pos.le
    unfold spanLength
    linarith only [hπ,(abs_le.1 hα).2,(abs_le.1 hβ).2,Real.pi_gt_d6]
  by_cases hdirect : slopeTailTest (spanLength m α β) s
  · exact negative_moment_of_direct_test hα hβ hs (by linarith only [hlen]) hdirect
  have hpos : 0 < s := by
    apply lt_of_le_of_ne hs
    intro he
    apply hdirect
    rw [← he]
    exact direct_tail_at_zero hlen
  exact residual_handMoment_negative hm₄ hm' hα hβ hpos hs₁ hdirect
end Krzyz.HandEstimates

end Source_KrzyzFiniteSpanEstimates

-- Source file: KrzyzHandProof.lean
section Source_KrzyzHandProof

namespace Krzyz.HandAddendum
open Set HandEstimates ReferenceNear
theorem nonpositive_parameter_hand_moments {m : ℕ} {α β u : ℝ} (hm : 2 ≤ m)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000) (hu : u ∈ Icc (-1) 0) :
    handMoment m α β u < 0 := by
  let s := -u
  have hs : 0 ≤ s := neg_nonneg.mpr hu.2
  have hs₁ : s ≤ 1 := by dsimp only [s]; linarith only [hu.1]
  suffices h : handMoment m α β (-s) < 0 by simpa only [s,neg_neg] using h
  by_cases hlarge : 30 ≤ m
  · exact large_span_handMoment_negative hlarge hα hβ hs hs₁
  · exact finite_span_handMoment_negative hm (by omega) hα hβ hs hs₁
theorem conjecture : Krzyz.Conjecture :=
  conjecture_of_nonpositive_parameter_hand_moments nonpositive_parameter_hand_moments
end Krzyz.HandAddendum

end Source_KrzyzHandProof

-- Source file: KrzyzPublicStatement.lean
section Source_KrzyzPublicStatement

namespace Krzyz.StatementCheck
theorem coefficient_and_equality_of_norm_le_one (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f disk) (hnz : ∀ z ∈ disk, f z ≠ 0)
    (hbound : ∀ z ∈ disk, ‖f z‖ ≤ 1) (n : ℕ) (hn : 0 < n) :
    ‖coeff n f‖ ≤ bound ∧ (‖coeff n f‖ = bound ↔ IsCanonical n f) := by
  by_cases he : ∃ z ∈ disk, ‖f z‖ = 1
  · obtain ⟨z,hz,heq⟩ := he
    have hmax : IsMaxOn (norm ∘ f) disk z := isMaxOn_iff.mpr fun w hw => by
      simpa only [Function.comp_def, heq] using hbound w hw
    have hc : Set.EqOn f (fun _ => f z) disk :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        Metric.isPreconnected_ball Metric.isOpen_ball hd hz hmax
    have hzcoeff : coeff n f = 0 := by
      rw [coeff_eq_of_eqOn hc n, coeff, iteratedDeriv_const, if_neg hn.ne', zero_div]
    have hb : 0 < bound := div_pos (by norm_num) (Real.exp_pos _)
    refine ⟨by rw [hzcoeff,norm_zero]; exact hb.le,
      ⟨?_, norm_coeff_eq_bound_of_isCanonical hn⟩⟩
    intro h
    rw [hzcoeff,norm_zero] at h
    exact (hb.ne h).elim
  · apply HandAddendum.conjecture n hn f
    exact ⟨hd, fun z hz => ⟨hnz z hz, lt_of_le_of_ne (hbound z hz) (fun h => he ⟨z,hz,h⟩)⟩⟩
theorem truthMines_coefficient_bound :
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
    ∀ n : ℕ, 1 ≤ n →
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ 2 / Real.exp 1 := by
  intro f hd hnz hbound n hn
  exact (coefficient_and_equality_of_norm_le_one f hd hnz hbound n hn).1
end Krzyz.StatementCheck

end Source_KrzyzPublicStatement
