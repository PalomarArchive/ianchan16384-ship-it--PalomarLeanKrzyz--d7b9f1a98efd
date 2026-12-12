module

public import Krzyz.AnalyticFoundations

/-! # Extremizers, normalization and stationary phase -/

@[expose] public section

set_option maxHeartbeats 1600000

noncomputable section Replay_MixedContourPhaseZeros
namespace Krzyz.MixedContourPhaseZeros
open Complex Set Filter Metric AtomMotion ContourAtomMotion
open scoped Topology
variable {ι : Type*} [Fintype ι]
theorem analyticAt_phaseDeriv_off_atoms (n : ℕ) (p : Shape ι) {z : ℂ}
    (hz : ∀ i, site (p.1 i) ≠ z) :
    AnalyticAt ℂ (phaseDeriv n p) z := by
  unfold phaseDeriv
  apply analyticAt_const.add
  refine (analyticAt_id.div_const (c := (n : ℂ))).mul ?_
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.div ((analyticAt_const.sub analyticAt_id).pow 2)
    (pow_ne_zero _ (sub_ne_zero.mpr (hz i)))
theorem exists_phase_zero_data (n : ℕ) (p : Shape ι) (c : Contour)
    (ha : ∀ z ∈ closedBall c.center c.radius, ∀ i, site (p.1 i) ≠ z)
    (hf : ∀ z ∈ sphere c.center c.radius, phaseDeriv n p z ≠ 0) :
    AnalyticOnNhd ℂ (phaseDeriv n p) (closedBall c.center c.radius) ∧
      ∃ (S : Finset ℂ) (m : ℂ → ℕ),
        (∀ z ∈ S, z ∈ ball c.center c.radius) ∧
        (∀ z ∈ S, analyticOrderAt (phaseDeriv n p) z = m z) ∧
        (∀ z ∈ S, 0 < m z) ∧
        (∀ z ∈ closedBall c.center c.radius, z ∉ S → phaseDeriv n p z ≠ 0) := by
  classical
  let d := phaseDeriv n p
  let K := closedBall c.center c.radius
  let A := Set.range fun i => site (p.1 i)
  let U := Aᶜ
  have hU : IsConnected U := by
    have hA : A.Countable := (Set.finite_range _).countable
    apply hA.isConnected_compl_of_one_lt_rank
    rw [Complex.rank_real_complex]
    norm_num
  have hD : AnalyticOnNhd ℂ d U := by
    intro z hz
    apply analyticAt_phaseDeriv_off_atoms
    intro i he
    exact hz ⟨i, he⟩
  have h0 : (0 : ℂ) ∈ U := by
    rintro ⟨i, hi⟩
    exact (Complex.exp_ne_zero _) hi
  have hd0 : d 0 ≠ 0 := by simp [d, phaseDeriv]
  have hKU : K ⊆ U := by
    intro z hz h
    obtain ⟨i, hi⟩ := h
    exact ha z hz i hi
  have hfinite := (isCompact_closedBall c.center c.radius).finite_sdiff_of_mem_codiscreteWithin
    ((Filter.codiscreteWithin_mono hKU) (hD.preimage_zero_mem_codiscreteWithin hd0 h0 hU))
  let S := hfinite.toFinset
  let m : ℂ → ℕ := analyticOrderNatAt d
  have hmem (z : ℂ) : z ∈ S ↔ z ∈ K ∧ d z = 0 := by
    change z ∈ hfinite.toFinset ↔ _
    rw [Set.Finite.mem_toFinset]
    simp only [K, Set.mem_sdiff, mem_preimage, mem_compl_iff, mem_singleton_iff, not_not]
  have horder0 : analyticOrderAt d 0 = 0 := (hD 0 h0).analyticOrderAt_eq_zero.mpr hd0
  have hfiniteOrder (z : ℂ) (hz : z ∈ S) : analyticOrderAt d z ≠ ⊤ := by
    apply hD.analyticOrderAt_ne_top_of_isPreconnected hU.isPreconnected h0
      (hKU ((hmem z).mp hz).1)
    rw [horder0]
    exact ENat.zero_ne_top
  have hm (z : ℂ) (hz : z ∈ S) : analyticOrderAt d z = m z :=
    (Nat.cast_analyticOrderNatAt (hfiniteOrder z hz)).symm
  refine ⟨fun z hz => hD z (hKU hz), S, m, ?_, hm, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzK, hzd⟩ := (hmem z).mp hz
    apply mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hzK) ?_)
    intro hboundary
    exact hf z (mem_sphere.mpr hboundary) hzd
  · intro z hz
    have hzero := ((hD z (hKU ((hmem z).mp hz).1)).analyticOrderAt_ne_zero).mpr ((hmem z).mp hz).2
    by_contra! h
    exact hzero (by rw [hm z hz, Nat.eq_zero_of_le_zero h, Nat.cast_zero])
  · intro z hz hnot hzero
    exact hnot ((hmem z).mpr ⟨hz, hzero⟩)
omit [Fintype ι] in
theorem continuousAt_site_sub {p : Shape ι} {z : ℂ} (i : ι) :
    ContinuousAt (fun q : Shape ι × ℂ => site (q.1.1 i) - q.2) (p, z) := by
  unfold site
  fun_prop
theorem continuousAt_phaseDeriv_joint (n : ℕ) {p : Shape ι} {z : ℂ}
    (hz : ∀ i, site (p.1 i) ≠ z) :
    ContinuousAt (fun q : Shape ι × ℂ => phaseDeriv n q.1 q.2) (p, z) := by
  let a (i : ι) (q : Shape ι × ℂ) :=
    2 * (q.1.2 i : ℂ) * site (q.1.1 i) / (site (q.1.1 i) - q.2) ^ 2
  have ha (i : ι) : ContinuousAt (a i) (p, z) := by
    unfold a
    refine ContinuousAt.div ?_ ((continuousAt_site_sub i).pow 2)
      (pow_ne_zero _ (sub_ne_zero.mpr (hz i)))
    unfold site
    fun_prop
  have hsum (S : Finset ι) :
      ContinuousAt (fun q : Shape ι × ℂ => ∑ i ∈ S, a i q) (p, z) := by
    classical
    induction S using Finset.induction_on with
    | empty =>
        simpa using (continuousAt_const : ContinuousAt (fun _ : Shape ι × ℂ => (0 : ℂ)) (p, z))
    | insert i S hi ih =>
        simp only [Finset.sum_insert hi]
        exact (ha i).add ih
  unfold phaseDeriv
  exact continuousAt_const.add
    ((continuous_snd.continuousAt.div_const (n : ℂ)).mul (hsum Finset.univ))
theorem eventually_joint_off_atoms {p : Shape ι} {z : ℂ}
    (hz : ∀ i, site (p.1 i) ≠ z) :
    ∀ᶠ q : Shape ι × ℂ in 𝓝 (p, z), ∀ i, site (q.1.1 i) ≠ q.2 := by
  apply eventually_all.mpr
  intro i
  exact ((continuousAt_site_sub i).eventually_ne (sub_ne_zero.mpr (hz i))).mono
    fun q h => sub_ne_zero.mp h
theorem eventually_compact_off_atoms {p : Shape ι} {K : Set ℂ} (hK : IsCompact K)
    (hz : ∀ z ∈ K, ∀ i, site (p.1 i) ≠ z) :
    ∀ᶠ q in 𝓝 p, ∀ z ∈ K, ∀ i, site (q.1 i) ≠ z :=
  hK.eventually_forall_of_forall_eventually fun z h => eventually_joint_off_atoms (hz z h)
theorem eventually_compact_phase_regular (n : ℕ) {p : Shape ι} {K : Set ℂ}
    (hK : IsCompact K)
    (hz : ∀ z ∈ K, (∀ i, site (p.1 i) ≠ z) ∧ phaseDeriv n p z ≠ 0) :
    ∀ᶠ q in 𝓝 p, ∀ z ∈ K, (∀ i, site (q.1 i) ≠ z) ∧ phaseDeriv n q z ≠ 0 := by
  apply hK.eventually_forall_of_forall_eventually
  intro z h
  exact (eventually_joint_off_atoms (hz z h).1).and
    ((continuousAt_phaseDeriv_joint n (hz z h).1).eventually_ne (hz z h).2)
end Krzyz.MixedContourPhaseZeros
end Replay_MixedContourPhaseZeros
noncomputable section Replay_RealDualSign
namespace Krzyz.Proofs.RealDualSign
open Complex Filter Metric Set ContourReflection
open scoped ComplexConjugate Topology
def kernel (a w : ℂ) : ℂ := (a+w)/(a-w)
theorem hasDerivAt_kernel {a w : ℂ} (ha : a ≠ w) :
    HasDerivAt (kernel a) (2*a/(a-w)^2) w := by
  have hNum : HasDerivAt (fun z : ℂ => a+z) (0+1) w :=
    (hasDerivAt_const w a).fun_add (hasDerivAt_id w)
  have hDen : HasDerivAt (fun z : ℂ => a-z) (0-1) w :=
    (hasDerivAt_const w a).fun_sub (hasDerivAt_id w)
  exact ((hNum.fun_div hDen (sub_ne_zero.mpr ha)).congr_deriv (by ring))
theorem angular_kernel {a w : ℂ} (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (haw : a ≠ w)
    {n : ℕ} (hn : n ≠ 0) :
    (I*w/(n:ℂ)) * ((-I) * (2*a/(a-w)^2)) =
      ((-2 / ((n:ℝ) * ‖a-w‖^2) : ℝ) : ℂ) := by
  have ha0 : a ≠ 0 := by intro e; simp [e] at ha
  have hw0 : w ≠ 0 := by intro e; simp [e] at hw
  have hna : conj a = a⁻¹ := by
    apply mul_right_cancel₀ ha0
    rw [Complex.conj_mul',ha,inv_mul_cancel₀ ha0]
    norm_num
  have hnw : conj w = w⁻¹ := by
    apply mul_right_cancel₀ hw0
    rw [Complex.conj_mul',hw,inv_mul_cancel₀ hw0]
    norm_num
  have hnorm : (a-w)^2 = -(a*w) * ((‖a-w‖:ℂ)^2) := by
    rw [← Complex.conj_mul', map_sub, hna, hnw]
    field_simp [ha0,hw0]
    ring
  have hn0 : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hN : (‖a-w‖:ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (sub_ne_zero.mpr haw)
  rw [hnorm, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  simp only [Complex.ofReal_ofNat]
  field_simp [ha0,hw0,hn0,hN]
  ring_nf
  simp [Complex.I_sq]
theorem angular_sum_neg {κ : Type*} [Fintype κ] (a : κ → ℂ) (m : κ → ℝ)
    {n : ℕ} (hn : n ≠ 0) {w : ℂ} (hw : ‖w‖ = 1) (ha : ∀ i, ‖a i‖ = 1)
    (haw : ∀ i, a i ≠ w) (hm : ∀ i, 0 ≤ m i) (hmpos : ∃ i, 0 < m i)
    {F : ℂ → ℂ}
    (hF : F =ᶠ[𝓝 w] fun z => ∑ i, (-I) * ((m i : ℂ) * kernel (a i) z)) :
    ((I*w/(n:ℂ)) * deriv F w).re < 0 := by
  have hD : HasDerivAt (fun z => ∑ i, (-I) * ((m i : ℂ) * kernel (a i) z))
      (∑ i, (-I) * ((m i:ℂ) * (2*a i/(a i-w)^2))) w :=
    HasDerivAt.fun_sum fun i _ => ((hasDerivAt_kernel (haw i)).const_mul _).const_mul _
  rw [hF.deriv_eq, hD.deriv, Finset.mul_sum, Complex.re_sum]
  have hterm (i : κ) :
      ((I*w/(n:ℂ)) * ((-I) * ((m i:ℂ) * (2*a i/(a i-w)^2)))).re =
        m i * (-2 / ((n:ℝ) * ‖a i-w‖^2)) := by
    rw [show (I*w/(n:ℂ)) * ((-I) * ((m i:ℂ) * (2*a i/(a i-w)^2))) =
      (m i:ℂ) * ((I*w/(n:ℂ)) * ((-I) * (2*a i/(a i-w)^2))) by ring,
      angular_kernel (ha i) hw (haw i) hn, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hterm]
  obtain ⟨j,hj⟩ := hmpos
  have hDneg (i : κ) : -2 / ((n:ℝ) * ‖a i-w‖^2) < 0 := by
    exact div_neg_of_neg_of_pos (by norm_num)
      (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn)
        (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (haw i))) _))
  exact Finset.sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hm i) (hDneg i).le)
    ⟨j, Finset.mem_univ _, mul_neg_of_pos_of_neg hj (hDneg j)⟩
theorem not_crossing_of_regular_dual {w : ℂ} {n : ℕ} {F Y R d V : ℂ → ℂ}
    (hF : F =ᶠ[𝓝 w] fun z => Y z + R z)
    (hY : DifferentiableAt ℂ Y w) (hR : DifferentiableAt ℂ R w)
    (hstationary : (I*w/(n:ℂ)) * deriv Y w = d w * V w)
    (hflat : deriv R w = 0)
    (hneg : ((I*w/(n:ℂ)) * deriv F w).re < 0) :
    d w ≠ 0 := by
  intro hd
  rw [hF.deriv_eq, deriv_fun_add hY hR, hflat, add_zero, hstationary, hd, zero_mul,
    Complex.zero_re] at hneg
  exact (lt_irrefl 0) hneg
theorem anti_reflected_residual_constant (H : ℂ → ℂ)
    (hA : AnalyticOnNhd ℂ H (closedBall (0 : ℂ) 1))
    (hRef : ∀ w : ℂ, w ≠ 0 → conj (H (reflect w)) = -H w) :
    ∀ w : ℂ, H w = H 0 := by
  have hin (w : ℂ) (h : w ∉ closedBall (0 : ℂ) 1) : reflect w ∈ closedBall (0 : ℂ) 1 := by
    have hw : 1 < ‖w‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using h
    have hr : ‖reflect w‖ < 1 := by
      rwa [show ‖reflect w‖ = ‖w‖⁻¹ by simp [reflect], inv_lt_one₀ (zero_lt_one.trans hw)]
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact hr.le)
  have hDiff : Differentiable ℂ H := by
    intro w
    by_cases hmem : w ∈ closedBall (0 : ℂ) 1
    · exact (hA w hmem).differentiableAt
    · have hw : w ≠ 0 := fun e => hmem (e ▸ mem_closedBall_self zero_le_one)
      have hF := (hA (reflect w) (hin w hmem)).differentiableAt
      have hq : DifferentiableAt ℂ (conj ∘ H ∘ conj) w⁻¹ :=
        differentiableAt_conj_conj_iff.mpr (by simpa only [reflect, map_inv₀] using hF)
      have hcomp : DifferentiableAt ℂ (fun z => -(conj (H (conj z⁻¹)))) w :=
        (hq.comp w (differentiableAt_id.inv hw)).neg
      apply hcomp.congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hw] with z hz
      rw [show conj z⁻¹ = reflect z by simp [reflect, map_inv₀], hRef z hz, neg_neg]
  have hCompact := (isCompact_closedBall (0 : ℂ) (1 : ℝ)).image hDiff.continuous
  obtain ⟨M,hM⟩ := hCompact.isBounded.exists_norm_le
  have hb : Bornology.IsBounded (Set.range H) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨M,?_⟩
    rintro _ ⟨w,rfl⟩
    by_cases hw : w ∈ closedBall (0 : ℂ) 1
    · exact hM _ ⟨w,hw,rfl⟩
    · have hw0 : w ≠ 0 := fun e => hw (e ▸ mem_closedBall_self zero_le_one)
      have he := congrArg norm (hRef w hw0)
      rw [norm_conj,norm_neg] at he
      rw [← he]
      exact hM _ ⟨reflect w,hin w hw,rfl⟩
  intro w
  exact hDiff.apply_eq_apply_of_bounded hb w 0
theorem mass_nonneg_of_quadratic {a k : ℂ} (h0 : a ≠ 0)
    (hre : conj ((-I) * k / (2*a)) = (-I) * k / (2*a))
    (hquad : (I * k / (2*a)).re ≤ 0) :
    ∃ m : ℝ, 0 ≤ m ∧ (m : ℂ) * (-2*a) = I*k := by
  let x := (-I)*k/(2*a)
  have he : x = -(I*k/(2*a)) := by simp [x,neg_mul,neg_div]
  have hm : 0 ≤ x.re := by rw [he,Complex.neg_re]; exact neg_nonneg.mpr hquad
  have him : x.im = 0 := by
    have h := congrArg Complex.im hre
    change (conj x).im = x.im at h
    rw [Complex.conj_im] at h
    linarith
  have hcast : (x.re : ℂ) = x := by
    apply Complex.ext
    · simp
    · simp [him]
  refine ⟨x.re,hm,?_⟩
  rw [hcast]
  dsimp [x]
  field_simp [h0]
end Krzyz.Proofs.RealDualSign
end Replay_RealDualSign
noncomputable section Replay_RealPhaseCurvature
namespace Krzyz.Proofs.RealPhaseCurvature
open Complex Filter AtomMotion ContourAtomMotion
open scoped ComplexConjugate Topology
def phaseTerm (a w : ℂ) : ℂ := a*w/(a-w)^2
theorem angular_first {a w : ℂ} (h : a ≠ w) :
    I*w*deriv (phaseTerm a) w = I*a*w*(a+w)/(a-w)^3 := by
  have hden := sub_ne_zero.mpr h
  have hnum : HasDerivAt (fun x : ℂ => a*x) a w := by
    simpa only [mul_one] using (hasDerivAt_id' w).const_mul a
  have hd : HasDerivAt (fun x : ℂ => a-x) (-1) w := by
    simpa only [zero_sub] using (hasDerivAt_const w a).fun_sub (hasDerivAt_id' w)
  have hDiff : HasDerivAt (phaseTerm a) _ w :=
    hnum.fun_div (hd.pow 2) (pow_ne_zero _ hden)
  rw [hDiff.deriv]
  field_simp [hden]
  ring
theorem angular_second {a w : ℂ} (h : a ≠ w) :
    I*w*deriv (fun x => I*x*deriv (phaseTerm a) x) w =
      -(a*w*(a^2+4*a*w+w^2))/(a-w)^4 := by
  have hden := sub_ne_zero.mpr h
  have hEq : (fun x => I*x*deriv (phaseTerm a) x) =ᶠ[𝓝 w]
      fun x => I*a*x*(a+x)/(a-x)^3 := by
    filter_upwards [eventually_ne_nhds h.symm] with x hx
    exact angular_first hx.symm
  have hnum : HasDerivAt (fun x : ℂ => I*a*x*(a+x))
      (I*a*(a+w) + I*a*w) w := by
    simpa only [mul_one, zero_add] using (((hasDerivAt_id' w).const_mul (I*a)).fun_mul
      ((hasDerivAt_const w a).fun_add (hasDerivAt_id' w)))
  have hd : HasDerivAt (fun x : ℂ => a-x) (-1) w := by
    simpa only [zero_sub] using (hasDerivAt_const w a).fun_sub (hasDerivAt_id' w)
  have hDiff : HasDerivAt (fun x => I * a * x * (a + x) / (a - x) ^ 3) _ w :=
    hnum.fun_div (hd.pow 3) (pow_ne_zero _ hden)
  rw [hEq.deriv_eq,hDiff.deriv]
  field_simp [hden]
  ring_nf
  simp only [Complex.I_sq]
  ring
theorem angular_second_neg {a w : ℂ} (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (hne : a ≠ w) :
    ((I*w)*deriv (fun z => I*z*deriv (phaseTerm a) z) w).re < 0 := by
  have ha0 : a ≠ 0 := by intro e; simp [e] at ha
  have hw0 : w ≠ 0 := by intro e; simp [e] at hw
  have hca : conj a = a⁻¹ := by
    apply mul_right_cancel₀ ha0
    rw [Complex.conj_mul',ha,inv_mul_cancel₀ ha0]
    norm_num
  have hcw : conj w = w⁻¹ := by
    apply mul_right_cancel₀ hw0
    rw [Complex.conj_mul',hw,inv_mul_cancel₀ hw0]
    norm_num
  let L : ℝ := ‖a-w‖^2
  have hnorm : (a-w)^2 = -(a*w) * (L:ℂ) := by
    change _ = -(a*w) * ((‖a-w‖^2:ℝ):ℂ)
    rw [Complex.ofReal_pow, ← Complex.conj_mul',map_sub,hca,hcw]
    (field_simp [ha0,hw0]; ring)
  have hL : 0 < L := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _
  have hL6 : L < 6 := by
    have ht := norm_sub_le a w
    rw [ha,hw] at ht
    dsimp [L]
    nlinarith [norm_nonneg (a-w)]
  have hL0 : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hp : a^2+4*a*w+w^2 = a*w*(6-(L:ℂ)) := by
    linear_combination hnorm
  rw [angular_second hne,hp,show (a-w)^4 = ((a-w)^2)^2 by ring,hnorm]
  have hE : -(a*w*(a*w*(6-(L:ℂ))))/(-(a*w)*(L:ℂ))^2 =
      ((-(6-L)/L^2 : ℝ):ℂ) := by
    push_cast
    field_simp [ha0,hw0,hL0]
  rw [hE,Complex.ofReal_re]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hL6)) (pow_pos hL _)
theorem angular_phase_second_neg {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι) (hm : ∀ i, 0 < p.2 i)
    {w : ℂ} (hw : ‖w‖ = 1) (ha : ∀ i, site (p.1 i) ≠ w) :
    ((I*w)*deriv (fun z => I*z*deriv (phaseDeriv n p) z) w).re < 0 := by
  let c (i : ι) : ℝ := 2 * p.2 i / n
  let f (i : ι) := phaseTerm (site (p.1 i))
  have hc (i : ι) : 0 < c i :=
    div_pos (mul_pos (by norm_num) (hm i)) (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have hF : phaseDeriv n p = fun z => 1 + ∑ i, (c i:ℂ)*f i z := by
    funext z
    unfold phaseDeriv
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [c,f,phaseTerm,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
    ring
  have hAnalytic (i : ι) {z : ℂ} (hze : site (p.1 i) ≠ z) : AnalyticAt ℂ (f i) z :=
    (analyticAt_const.mul analyticAt_id).div ((analyticAt_const.sub analyticAt_id).pow _)
      (pow_ne_zero _ (sub_ne_zero.mpr hze))
  have hNear : ∀ᶠ z in 𝓝 w, ∀ i, site (p.1 i) ≠ z := by
    apply eventually_all.mpr
    intro i
    exact (eventually_ne_nhds (ha i).symm).mono fun _ e => e.symm
  have hE : (fun z => I*z*deriv (phaseDeriv n p) z) =ᶠ[𝓝 w] fun z =>
      ∑ i, (c i:ℂ)*(I*z*deriv (f i) z) := by
    filter_upwards [hNear] with z hz
    have hD : HasDerivAt (fun y => 1 + ∑ i, (c i:ℂ)*f i y)
        (∑ i,(c i:ℂ)*deriv (f i) z) z :=
      (HasDerivAt.fun_sum fun i _ => ((hAnalytic i (hz i)).differentiableAt.hasDerivAt).const_mul _).const_add _
    rw [hF,hD.deriv,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  let Q (i : ι) (z : ℂ) := I*z*deriv (f i) z
  have hQa (i : ι) : AnalyticAt ℂ (Q i) w :=
    (analyticAt_const.mul analyticAt_id).mul (hAnalytic i (ha i)).deriv
  have hD : HasDerivAt (fun z => ∑ i, (c i:ℂ)*Q i z)
      (∑ i, (c i:ℂ)*deriv (Q i) w) w :=
    HasDerivAt.fun_sum fun i _ => (hQa i).differentiableAt.hasDerivAt.const_mul _
  rw [hE.deriv_eq,hD.deriv,Finset.mul_sum,Complex.re_sum]
  have ht (i : ι) : (I*w*((c i:ℂ)*deriv (Q i) w)).re < 0 := by
    rw [show I*w*((c i:ℂ)*deriv (Q i) w) = (c i:ℂ)*(I*w*deriv (Q i) w) by ring,
      Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_neg_of_pos_of_neg (hc i) (angular_second_neg (norm_site _) hw (ha i))
  let i : ι := Classical.choice inferInstance
  exact Finset.sum_neg' (fun j _ => (ht j).le) ⟨i,Finset.mem_univ _,ht i⟩
theorem analyticOrder_eq_one_or_two {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι) (hm : ∀ i, 0 < p.2 i)
    {w : ℂ} (hw : ‖w‖ = 1) (ha : ∀ i, site (p.1 i) ≠ w)
    (hz : phaseDeriv n p w = 0) :
    analyticOrderAt (phaseDeriv n p) w = 1 ∨ analyticOrderAt (phaseDeriv n p) w = 2 := by
  have hA := MixedContourPhaseZeros.analyticAt_phaseDeriv_off_atoms n p ha
  have hBound : analyticOrderAt (phaseDeriv n p) w ≤ ((2 : ℕ) : ℕ∞) := by
    by_contra! he
    have h3 : (3 : ℕ) ≤ analyticOrderAt (phaseDeriv n p) w := by
      simpa only [← Nat.cast_add_one] using (ENat.coe_add_one_le_iff (m := 2)).mpr he
    have hV := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA).mp h3
    have h1 : deriv (phaseDeriv n p) w = 0 := by simpa only [iteratedDeriv_one] using hV 1 (by decide)
    have h2 : deriv (deriv (phaseDeriv n p)) w = 0 := by
      simpa only [iteratedDeriv_succ',iteratedDeriv_one,iteratedDeriv_zero] using hV 2 (by decide)
    have hAng : HasDerivAt (fun z => I*z*deriv (phaseDeriv n p) z)
        (I * deriv (phaseDeriv n p) w + I*w*deriv (deriv (phaseDeriv n p)) w) w :=
      by simpa only [mul_one] using
        ((hasDerivAt_id' w).const_mul I).fun_mul hA.deriv.differentiableAt.hasDerivAt
    have hNeg := angular_phase_second_neg n hn p hm hw ha
    simp only [hAng.deriv,h1,h2,mul_zero,add_zero,Complex.zero_re,lt_irrefl] at hNeg
  have hNonzero := analyticOrderAt_ne_zero.mpr ⟨hA,hz⟩
  obtain ⟨k,hk,hk2⟩ := ENat.le_coe_iff.mp hBound
  have hk0 : k ≠ 0 := by intro he; exact hNonzero (by simpa [he] using hk)
  have hk' : k = 1 ∨ k = 2 := by omega
  rcases hk' with h | h
  · left; simpa [h] using hk
  · right; simpa [h] using hk
end Krzyz.Proofs.RealPhaseCurvature
end Replay_RealPhaseCurvature
noncomputable section Replay_RealPhaseZeroSet
namespace Krzyz.Proofs.RealPhaseZeroSet
open Complex Polynomial Set Filter AtomMotion ContourAtomMotion
open scoped Topology Polynomial
def atomDenominator {ι : Type*} (p : Shape ι) (i : ι) : ℂ[X] :=
  (C (site (p.1 i)) - X) ^ 2
def phaseDenominator {ι : Type*} [Fintype ι] (p : Shape ι) : ℂ[X] :=
  ∏ i, atomDenominator p i
def phaseCorrection {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) : ℂ[X] := by
  classical
  exact (X * C ((n : ℂ)⁻¹)) *
    ∑ i, C (2 * (p.2 i : ℂ) * site (p.1 i)) * ∏ j ∈ Finset.univ.erase i, atomDenominator p j
def phaseNumerator {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) : ℂ[X] :=
  phaseDenominator p + phaseCorrection n p
theorem eval_atomDenominator {ι : Type*} (p : Shape ι) (i : ι) (z : ℂ) :
    (atomDenominator p i).eval z = (site (p.1 i) - z) ^ 2 := by simp [atomDenominator]
theorem eval_denominator_ne_zero {ι : Type*} [Fintype ι] (p : Shape ι) {z : ℂ}
    (hz : ∀ i, site (p.1 i) ≠ z) : (phaseDenominator p).eval z ≠ 0 := by
  rw [phaseDenominator, eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by
    rw [eval_atomDenominator]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hz i))
theorem eval_numerator_off_atoms {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) {z : ℂ}
    (hz : ∀ i, site (p.1 i) ≠ z) :
    (phaseNumerator n p).eval z = (phaseDenominator p).eval z * phaseDeriv n p z := by
  classical
  let W := phaseDenominator p
  have hTerm (i : ι) :
      W.eval z / (site (p.1 i) - z) ^ 2 =
        (∏ j ∈ Finset.univ.erase i, atomDenominator p j).eval z := by
    have hProd : W = (∏ j ∈ Finset.univ.erase i, atomDenominator p j) * atomDenominator p i :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    rw [hProd, eval_mul, eval_atomDenominator]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (sub_ne_zero.mpr (hz i)))
  change (W + phaseCorrection n p).eval z = W.eval z * phaseDeriv n p z
  unfold phaseCorrection phaseDeriv
  simp only [eval_add, eval_mul, eval_X, eval_C, eval_finsetSum]
  rw [mul_add, mul_one]
  congr 1
  rw [show W.eval z * (z / (n : ℂ) * ∑ i,
      2 * (p.2 i : ℂ) * site (p.1 i) / (site (p.1 i) - z) ^ 2) =
    (z * (n : ℂ)⁻¹) * ∑ i, W.eval z *
      (2 * (p.2 i : ℂ) * site (p.1 i) / (site (p.1 i) - z) ^ 2) by
    rw [← Finset.mul_sum, div_eq_mul_inv]; ring]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← hTerm]
  ring
theorem phaseNumerator_ne_zero {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) :
    phaseNumerator n p ≠ 0 := by
  have hzero (i : ι) : site (p.1 i) ≠ 0 := Complex.exp_ne_zero _
  have h := eval_numerator_off_atoms n p hzero
  have hev : (phaseNumerator n p).eval 0 = (phaseDenominator p).eval 0 := by
    simpa only [phaseDeriv, zero_div, zero_mul, add_zero, mul_one] using h
  intro he
  rw [he, eval_zero] at hev
  exact eval_denominator_ne_zero p hzero hev.symm
theorem phase_zeros_finite {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Shape ι) :
    Set.Finite {z : ℂ | (∀ i, site (p.1 i) ≠ z) ∧ phaseDeriv n p z = 0} := by
  classical
  apply ((phaseNumerator n p).roots.toFinset.finite_toSet).subset
  intro z hz
  have hz' : (∀ i, site (p.1 i) ≠ z) ∧ phaseDeriv n p z = 0 := hz
  have hN : (phaseNumerator n p).eval z = 0 := by
    rw [eval_numerator_off_atoms n p hz'.1, hz'.2, mul_zero]
  exact Multiset.mem_toFinset.mpr ((mem_roots (phaseNumerator_ne_zero n p)).mpr hN)
theorem atomDenominator_eq {ι : Type*} (p : Shape ι) (i : ι) :
    atomDenominator p i = (X - C (site (p.1 i))) ^ 2 := by
  unfold atomDenominator
  ring
theorem atomDenominator_monic {ι : Type*} (p : Shape ι) (i : ι) :
    (atomDenominator p i).Monic := by
  rw [atomDenominator_eq]
  exact (monic_X_sub_C _).pow _
theorem natDegree_atomDenominator {ι : Type*} (p : Shape ι) (i : ι) :
    (atomDenominator p i).natDegree = 2 := by
  rw [atomDenominator_eq, Polynomial.natDegree_pow, natDegree_X_sub_C, mul_one]
theorem natDegree_phaseNumerator {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (p : Shape ι) : (phaseNumerator n p).natDegree = 2 * Fintype.card ι := by
  classical
  have hDen : (phaseDenominator p).natDegree = 2 * Fintype.card ι := by
    rw [phaseDenominator, natDegree_prod_of_monic _ _ (fun i _ => atomDenominator_monic p i)]
    simp [natDegree_atomDenominator, Nat.mul_comm]
  have hCorr : (phaseCorrection n p).natDegree ≤ 1 + 2 * (Fintype.card ι - 1) := by
    unfold phaseCorrection
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
    · exact natDegree_mul_le.trans (by simp)
    · apply natDegree_sum_le_of_forall_le
      intro i _
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, zero_add, natDegree_prod_of_monic _ _ (fun j _ => atomDenominator_monic p j)]
      simp [natDegree_atomDenominator, Finset.card_erase_of_mem (Finset.mem_univ i), Nat.mul_comm]
  have hlt : (phaseCorrection n p).natDegree < (phaseDenominator p).natDegree := by
    rw [hDen]
    have hc : 0 < Fintype.card ι := Fintype.card_pos
    omega
  rw [phaseNumerator, natDegree_add_eq_left_of_natDegree_lt hlt, hDen]
theorem eval_numerator_at_site_ne_zero {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : n ≠ 0) (p : Shape ι) (hm : ∀ i, 0 < p.2 i)
    (hs : Function.Injective fun i => site (p.1 i)) (i : ι) :
    (phaseNumerator n p).eval (site (p.1 i)) ≠ 0 := by
  classical
  let a := site (p.1 i)
  have hAt : (atomDenominator p i).eval a = 0 := by simp [a, eval_atomDenominator]
  have hD : (phaseDenominator p).eval a = 0 := by
    rw [phaseDenominator, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hAt
  have hA : a ≠ 0 := Complex.exp_ne_zero _
  have hN : ((n : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn)
  change (phaseNumerator n p).eval a ≠ 0
  simp only [phaseNumerator, phaseCorrection, eval_add, eval_mul, eval_X, eval_C,
    eval_finsetSum, hD, zero_add]
  rw [Finset.sum_eq_single i]
  · have hmass : (p.2 i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hm i).ne'
    have hProd : (∏ j ∈ Finset.univ.erase i, atomDenominator p j).eval a ≠ 0 := by
      rw [eval_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      rw [eval_atomDenominator]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hs h))
    exact mul_ne_zero (mul_ne_zero hA hN) (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hmass) hA) hProd)
  · intro j _ hj
    have hij : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ i⟩
    rw [eval_prod, Finset.prod_eq_zero hij hAt, mul_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim
theorem phase_zero_card_of_simple {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} (hn : n ≠ 0) (p : Shape ι) (hm : ∀ i, 0 < p.2 i)
    (hs : Function.Injective fun i => site (p.1 i))
    (hsimple : ∀ z, (∀ i, site (p.1 i) ≠ z) → phaseDeriv n p z = 0 →
      analyticOrderAt (phaseDeriv n p) z = 1) :
    ∃ Z : Finset ℂ, Z.card = 2 * Fintype.card ι ∧
      ∀ z, z ∈ Z ↔ (∀ i, site (p.1 i) ≠ z) ∧ phaseDeriv n p z = 0 := by
  classical
  let N := phaseNumerator n p
  let W := phaseDenominator p
  have hN : N ≠ 0 := phaseNumerator_ne_zero n p
  have hmem (z : ℂ) : z ∈ N.roots ↔ (∀ i, site (p.1 i) ≠ z) ∧ phaseDeriv n p z = 0 := by
    rw [mem_roots hN, IsRoot.def]
    constructor
    · intro he
      have ha (i : ι) : site (p.1 i) ≠ z := by
        intro hi
        exact eval_numerator_at_site_ne_zero hn p hm hs i (hi.symm ▸ he)
      refine ⟨ha, ?_⟩
      change (phaseNumerator n p).eval z = 0 at he
      rw [eval_numerator_off_atoms n p ha] at he
      exact (mul_eq_zero.mp he).resolve_left (eval_denominator_ne_zero p ha)
    · rintro ⟨ha, hd⟩
      change (phaseNumerator n p).eval z = 0
      rw [eval_numerator_off_atoms n p ha, hd, mul_zero]
  have hDeriv (z : ℂ) (hz : z ∈ N.roots) : N.derivative.eval z ≠ 0 := by
    obtain ⟨ha, hd⟩ := (hmem z).1 hz
    have hA := MixedContourPhaseZeros.analyticAt_phaseDeriv_off_atoms n p ha
    have hDo : analyticOrderAt (deriv (phaseDeriv n p)) z = (0 : ℕ∞) :=
      analyticOrderAt_deriv_of_pos hA (n := 0) (by simpa only [Nat.cast_zero, zero_add] using hsimple z ha hd)
    have hdne := hA.deriv.analyticOrderAt_eq_zero.mp hDo
    have hNear : ∀ᶠ w in 𝓝 z, ∀ i, site (p.1 i) ≠ w := by
      apply eventually_all.mpr
      intro i
      exact (eventually_ne_nhds (ha i).symm).mono fun _ hw => hw.symm
    have hEq : (fun w => N.eval w) =ᶠ[𝓝 z] fun w => W.eval w * phaseDeriv n p w :=
      hNear.mono fun _ hw => eval_numerator_off_atoms n p hw
    have hWd := (W.hasDerivAt z).fun_mul hA.differentiableAt.hasDerivAt
    rw [← (N.hasDerivAt z).deriv, hEq.deriv_eq, hWd.deriv, hd, mul_zero, zero_add]
    exact mul_ne_zero (eval_denominator_ne_zero p ha) hdne
  have hnd : N.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    by_contra! h
    rw [count_roots] at h
    have hTwo := (one_lt_rootMultiplicity_iff_isRoot hN).mp h
    exact hDeriv z ((mem_roots hN).mpr hTwo.1) hTwo.2
  refine ⟨N.roots.toFinset, ?_, fun z => Multiset.mem_toFinset.trans (hmem z)⟩
  rw [Multiset.toFinset_card_of_nodup hnd, ← (IsAlgClosed.splits N).natDegree_eq_card_roots]
  exact natDegree_phaseNumerator n p
end Krzyz.Proofs.RealPhaseZeroSet
end Replay_RealPhaseZeroSet
noncomputable section Replay_SameDiskYForcing
namespace Krzyz.Proofs.SameDiskYForcing
open Complex Metric Set Filter AtomMotion ContourAtomMotion ContourReflection
open FourierDefectMotion FixedTraceJets PhysicalObjectiveJets PhysicalYFourier
  MarkedPhysicalProjection PhysicalYForcing PhysicalInteriorPhase DiskProjectionGerms
open scoped ComplexConjugate ContDiff Topology
theorem project_eq_actual_trace {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} {n : ℕ} {p : Shape ι}
    (hs : Safe C n p) (k : σ) (M : OnContour (C k))
    (G : ℂ → ℂ) (hG : ∀ z : sphere (C k).center (C k).radius, G z = M z)
    (h0 : ∀ z : sphere (C k).center (C k).radius, (z : ℂ) ≠ 0)
    {w : ℂ} (hw : w ∉ sphere (C k).center (C k).radius) :
    MeromorphicProjector.project (C k).center (C k).radius
      (fun u => G u / phaseDeriv n p u * lowerSpatial n p u) w =
    projectTrace (C k) w ((M * lowerSpatialTrace n (C k) h0 p) *
      Ring.inverse (phaseMap (C k) n p)) := by
  rw [projectTrace_eq_project hs k w (fun z he => hw (he ▸ z.property))]
  unfold MeromorphicProjector.project
  congr 1
  apply circleIntegral.integral_congr (C k).nonneg
  intro u hu
  dsimp only
  let z : sphere (C k).center (C k).radius := ⟨u, hu⟩
  rw [extend_apply _ _ hu]
  change _ = _ * (((M * lowerSpatialTrace n (C k) h0 p) *
    Ring.inverse (phaseMap (C k) n p)) z)
  rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply,
    lowerSpatialTrace_apply, phaseMap_inverse_apply_of_safe hs k z, ← hG z]
  change _ = _ * ((G u * lowerSpatial n p u) * (phaseDeriv n p u)⁻¹)
  simp only [div_eq_mul_inv]
  ring
theorem iteratedDeriv_jointProject_same_disk {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} {α : ℝ → Shape ι} {n : ℕ} {t : ℝ}
    (hs : Safe C n (α t)) (hsafe : ∀ᶠ x in 𝓝 t, Safe C n (α x))
    (hα : ContDiffAt ℝ ∞ α t) (M : ∀ k, OnContour (C k))
    (G S : σ → ℂ → ℂ) (j : ℕ)
    (hG : ∀ k (z : sphere (C k).center (C k).radius), G k z = M k z)
    (hS : ∀ k (z : sphere (C k).center (C k).radius),
      S k z = iteratedDeriv j (fun x => lowerSpatial n (α x) z / phaseDeriv n (α x) z) t)
    (hGhol : ∀ k, DifferentiableOn ℂ (G k) (closedBall (C k).center (C k).radius))
    (hShol : ∀ k, DifferentiableOn ℂ (S k) (closedBall (C k).center (C k).radius))
    (hr : ∀ k, 0 < (C k).radius)
    (h0 : ∀ k, (0 : ℂ) ∉ closedBall (C k).center (C k).radius)
    (k₀ : σ) {w : ℂ} (hin : w ∈ ball (C k₀).center (C k₀).radius)
    (hout : ∀ k, k ≠ k₀ → w ∉ closedBall (C k).center (C k).radius)
    (hinr : reflect w ∈ ball (C k₀).center (C k₀).radius)
    (houtr : ∀ k, k ≠ k₀ → reflect w ∉ closedBall (C k).center (C k).radius) :
    iteratedDeriv j (fun x =>
      jointProject C G (phaseDeriv n (α x)) (lowerSpatial n (α x)) w) t =
      -(G k₀ w * S k₀ w) - conj (G k₀ (reflect w) * S k₀ (reflect w)) := by
  classical
  let hnz (k : σ) (z : sphere (C k).center (C k).radius) := (hs k z).1
  let H (k : σ) (x : ℝ) := lowerSpatialTrace n (C k) (hnz k) (α x)
  let Q (k : σ) (x : ℝ) := (M k * H k x) * Ring.inverse (phaseMap (C k) n (α x))
  let R (k : σ) (u : ℂ) (x : ℝ) := projectTrace (C k) u (Q k x)
  let J (k : σ) (x : ℝ) := (R k w x + conj (R k (reflect w) x))
  have hH (k : σ) : ContDiffAt ℝ ∞ (H k) t :=
    (smooth_lowerSpatialTrace n (C k) (hnz k)).contDiffAt.comp t hα
  have hR (k : σ) (u : ℂ) : ContDiffAt ℝ j (R k u) t :=
    (projectTrace (C k) u).contDiff.contDiffAt.comp t
      (contDiffAt_infty.mp (smooth_density hs k (contDiffAt_const.mul (hH k)) hα) j)
  have hc (k : σ) : ContDiffAt ℝ j (fun x => conj (R k (reflect w) x)) t :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp t (hR k (reflect w))
  have hoff (k : σ) : w ∉ sphere (C k).center (C k).radius := by
    by_cases hk : k = k₀
    · subst k
      exact ne_of_lt hin
    · exact fun hz => hout k hk (sphere_subset_closedBall hz)
  have hoffr (k : σ) : reflect w ∉ sphere (C k).center (C k).radius := by
    by_cases hk : k = k₀
    · subst k
      exact ne_of_lt hinr
    · exact fun hz => houtr k hk (sphere_subset_closedBall hz)
  have he : (fun x => jointProject C G (phaseDeriv n (α x)) (lowerSpatial n (α x)) w) =ᶠ[𝓝 t]
      fun x => ∑ k, J k x := by
    filter_upwards [hsafe] with x hx
    simp only [jointProject, sharp_lowerSpatial, J, R, Q, H]
    apply Finset.sum_congr rfl
    intro k _
    rw [project_eq_actual_trace hx k (M k) (G k) (hG k) (hnz k) (hoff k),
      project_eq_actual_trace hx k (M k) (G k) (hG k) (hnz k)
        (hoffr k)]
  have hS' (k : σ) (z : sphere (C k).center (C k).radius) :
      S k z = iteratedDeriv j (fun x => H k x z / phaseDeriv n (α x) z) t := by
    simpa only [H, lowerSpatialTrace_apply] using hS k z
  have hJ (k : σ) : iteratedDeriv j (J k) t =
      iteratedDeriv j (R k w) t + conj (iteratedDeriv j (R k (reflect w)) t) := by
    rw [show J k = fun x => R k w x + conj (R k (reflect w) x) from rfl,
      iteratedDeriv_fun_add (hR k w) (hc k)]
    congr 1
    change iteratedDeriv j ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ R k (reflect w)) t = _
    rw [iteratedDeriv_eq_iteratedFDeriv,
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).iteratedFDeriv_comp_left (hR k (reflect w)) le_rfl]
    rfl
  have hJs (k : σ) : ContDiffAt ℝ j (J k) t := (hR k w).add (hc k)
  have ht := corrected_jet_eq_zero_of_holomorphic_quotient hs hsafe hα M H hH
      j G S hG hS' hGhol hShol hr h0 k₀ hin hout
  have htr := corrected_jet_eq_zero_of_holomorphic_quotient hs hsafe hα M H hH
      j G S hG hS' hGhol hShol hr h0 k₀ hinr houtr
  change (∑ k, iteratedDeriv j (R k w) t) + G k₀ w * S k₀ w = 0 at ht
  change (∑ k, iteratedDeriv j (R k (reflect w)) t) +
      G k₀ (reflect w) * S k₀ (reflect w) = 0 at htr
  rw [he.iteratedDeriv_eq j, iteratedDeriv_fun_sum (fun k _ => hJs k)]
  simp_rw [hJ]
  rw [Finset.sum_add_distrib, ← map_sum, eq_neg_of_add_eq_zero_left ht,
    eq_neg_of_add_eq_zero_left htr, map_neg, sub_eq_add_neg]
theorem mark_eq_folded_mark_add_slope_raw_inside {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} (G : ∀ i, OnContour (C i)) {n : ℕ} {p : Shape ι}
    (hs : Safe C n p) (F : κ → ℂ → ℂ)
    (htrace : ∀ i (u : sphere (C i).center (C i).radius), F i u = G i u)
    (hF : ∀ i, DifferentiableOn ℂ (F i) (closedBall (C i).center (C i).radius))
    (hr : ∀ i, 0 < (C i).radius)
    (hz : ∀ i, (0 : ℂ) ∉ closedBall (C i).center (C i).radius)
    (j : κ) {w : ℂ} (hin : w ∈ ball (C j).center (C j).radius)
    (ho : ∀ i, i ≠ j → w ∉ closedBall (C i).center (C i).radius)
    (hinr : reflect w ∈ ball (C j).center (C j).radius)
    (hor : ∀ i, i ≠ j → reflect w ∉ closedBall (C i).center (C i).radius)
    (ha : ∀ i, site (p.1 i) ≠ w) :
    physicalMark C G n p w = F j w + conj (F j (reflect w)) + phaseDeriv n p w * pairedVelocity C G n p w := by
  have h0 : w ≠ 0 := fun he => hz j (he ▸ ball_subset_closedBall hin)
  have hw (i : κ) (u : sphere (C i).center (C i).radius) : w ≠ (u : ℂ) := by
    intro e
    by_cases h : i = j
    · subst i
      exact (ne_of_lt hin) (e ▸ u.property)
    · exact ho i h (e ▸ sphere_subset_closedBall u.property)
  have hrw (i : κ) (u : sphere (C i).center (C i).radius) : reflect w ≠ (u:ℂ) := by
    intro e
    by_cases h : i = j
    · subst i
      exact (ne_of_lt hinr) (e ▸ u.property)
    · exact hor i h (e ▸ sphere_subset_closedBall u.property)
  have hraw := corrected_eq_zero_of_holomorphic hs G F htrace hF hr hz j hin ho
  have href := corrected_eq_zero_of_holomorphic hs G F htrace hF hr hz j hinr hor
  rw [mark_eq_slope_raw_sub_projection G hs h0 ha hw hrw, paired]
  have hrefC := congrArg conj href
  simp only [map_add, map_zero] at hrefC
  linear_combination -hraw - hrefC
end Krzyz.Proofs.SameDiskYForcing
end Replay_SameDiskYForcing
noncomputable section Replay_SameDiskTransport
namespace Krzyz.Proofs.SameDiskTransport
open Complex Filter Set Metric AtomMotion ContourAtomMotion ContourReflection
open PhysicalCubic PhysicalStationaryY PhysicalInteriorPhase MixedAtomicPhase
  PhysicalYForcing PhysicalYFourier PhysicalFourierMixed FourierDefectMotion
  MovingQuotientJets SpatialCoefficientSplit PhysicalRegularTransport AtomicQuotientJets
open PhysicalCubicTransport (quotient)
open Krzyz.Proofs.SameDiskYForcing
open scoped ContDiff Topology ComplexConjugate
variable {ι σ : Type*} [Fintype ι] [Fintype σ]
structure Geometry (P : PairedPath ι σ) (t : ℝ) where
  pole : σ → ℂ
  poleInterior : ∀ k, pole k ∈ ball (P.C k).center (P.C k).radius
  sameDisk : ∀ k w, w ∈ ball (P.C k).center (P.C k).radius →
    reflect w ∈ ball (P.C k).center (P.C k).radius
  otherExterior : ∀ j w, w ∈ closedBall (P.C j).center (P.C j).radius →
    ∀ k, k ≠ j → w ∉ closedBall (P.C k).center (P.C k).radius
  offAtom : ∀ j w, w ∈ closedBall (P.C j).center (P.C j).radius →
    ∀ i, site ((P.α t).1 i) ≠ w
  slopeNonzero : ∀ j w, w ∈ closedBall (P.C j).center (P.C j).radius →
    w ≠ pole j → phaseDeriv P.n (P.α t) w ≠ 0
theorem lower_timeJet_of_folded_quotient (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    (D : Geometry P t) (q : ℕ) (S : σ → ℂ → ℂ)
    (hS : ∀ k w, w ∈ closedBall (P.C k).center (P.C k).radius →
      w ≠ D.pole k → S k w = quotientJet P t q w)
    (hSreg : ∀ k, DifferentiableOn ℂ (S k) (closedBall (P.C k).center (P.C k).radius))
    (j : σ) {w : ℂ} (hin : w ∈ ball (P.C j).center (P.C j).radius)
    (hnc : w ≠ D.pole j)
    (href : conj (S j (reflect w)) = S j w) :
    timeDeriv (Y (fun s => lowerPart P.n (diskFunction (P.α s)))) t (q+1) w =
      -ObjectiveResidue.jetMul (fun i => markJet P.C P.G P.n P.α t i w)
        (fun i => quotientJet P t i w) q + iteratedDeriv q (scalarCorrection P) t := by
  let d (s : ℝ) := phaseDeriv P.n (P.α s)
  let B (s : ℝ) := physicalMark P.C P.G P.n (P.α s)
  let J (s : ℝ) := lowerSpatial P.n (P.α s)
  let Q (s : ℝ) := J s w / d s w
  let H (s : ℝ) := jointProject P.C P.mark (d s) (J s) w
  let Yw (s : ℝ) := Y (fun x => lowerPart P.n (diskFunction (P.α x))) s w
  have hcl := ball_subset_closedBall hin
  have hw : w ≠ 0 := fun he => P.omitZero j (he ▸ hcl)
  have ha := D.offAtom j w hcl
  have hd := D.slopeNonzero j w hcl hnc
  have hα := P.smooth.contDiffAt (P.timeOpen.mem_nhds ht)
  have hs : ∀ᶠ s in 𝓝 t, Safe P.C P.n (P.α s) := by
    filter_upwards [P.timeOpen.mem_nhds ht] with s hs
    exact P.safe s hs
  let U : Set ℂ := {z | z ≠ 0} ∩ ⋂ i, {z | site ((P.α t).1 i) ≠ z}
  have hU : IsOpen U := (isOpen_ne_fun continuous_id continuous_const).inter
    (isOpen_iInter_of_finite fun _ => isOpen_ne_fun continuous_const continuous_id)
  have hwU : w ∈ U := ⟨hw, mem_iInter.mpr ha⟩
  have hD : ContDiffAt ℝ ∞ (fun s => d s w) t :=
    (AtomicQuotientJets.phaseDeriv_jets P.n hα hU (fun _ hz => mem_iInter.mp hz.2)).smooth w hwU
  have hJ : ContDiffAt ℝ ∞ (fun s => J s w) t :=
    (Yspatial_jets P.n hα hU (fun _ hz => hz.1)).smooth w hwU
  have hQ : ContDiffAt ℝ ∞ Q t := by
    have he : d t w ≠ 0 := hd
    simpa only [Q, div_eq_mul_inv] using hJ.mul (hD.fun_inv he)
  have hB : ContDiffAt ℝ ∞ (fun s => B s w) t :=
    (physical_mark_jets P.C P.G P.n hα (P.safe t ht) hU
      (fun _ hz => mem_iInter.mp hz.2)).smooth w hwU
  have ho (i : σ) : w ∉ sphere (P.C i).center (P.C i).radius := by
    by_cases h : i = j
    · subst i
      exact ne_of_lt hin
    · exact fun hh => D.otherExterior j w hcl i h (sphere_subset_closedBall hh)
  have hinr := D.sameDisk j w hin
  have houtr := D.otherExterior j (reflect w) (ball_subset_closedBall hinr)
  have hor (i : σ) : reflect w ∉ sphere (P.C i).center (P.C i).radius := by
    by_cases h : i = j
    · subst i
      exact ne_of_lt hinr
    · exact fun hh => houtr i h (sphere_subset_closedBall hh)
  let Gfold := P.mark j w + conj (P.mark j (reflect w))
  have haf : ∀ᶠ s in 𝓝 t, ∀ i, site ((P.α s).1 i) ≠ w := by
    apply eventually_all.mpr
    intro i
    have hc : ContDiffAt ℝ ∞ (fun s => site ((P.α s).1 i)) t := by
      change ContDiffAt ℝ ∞ (fun s => exp (ofRealCLM ((P.α s).1 i) * I)) t
      fun_prop
    exact hc.continuousAt.eventually_ne (ha i)
  have hy : deriv Yw =ᶠ[𝓝 t] fun s =>
      (Gfold - B s w) * Q s + H s + scalarCorrection P s := by
    filter_upwards [P.timeOpen.mem_nhds ht, haf, hD.continuousAt.eventually_ne hd]
      with s hsT has' hds'
    have hy := hasDerivAt_Y_paired_motion P.G P.hn P.timeOpen hsT (P.smooth.of_le (by norm_num))
      P.ode (P.safe s hsT) P.rpos P.rlt P.mark P.trace P.hol P.pos P.omitZero P.exterior
      P.reflectedExterior P.insideSources hw (fun i u he => ho i (he ▸ u.property))
      (fun i u he => hor i (he ▸ u.property))
    have he := mark_eq_folded_mark_add_slope_raw_inside P.G (P.safe s hsT) P.mark P.trace P.hol P.pos
      P.omitZero j hin (D.otherExterior j w hcl) hinr houtr has'
    change deriv Yw s = _
    change HasDerivAt Yw (-(pairedVelocity _ _ _ _ w) * J s w + H s +
      scalarCorrection P s) s at hy
    rw [hy.deriv]
    have hcore : -(pairedVelocity P.C P.G P.n (P.α s) w) * J s w =
        (Gfold - B s w) * Q s := by
      let v := pairedVelocity P.C P.G P.n (P.α s) w
      have hd' : d s w ≠ 0 := hds'
      have hc : Gfold - B s w = (-v) * d s w := by
        change Gfold - physicalMark P.C P.G P.n (P.α s) w = _
        rw [he]
        change Gfold - (Gfold + d s w * v) = _
        ring
      change (-v) * J s w = (Gfold - B s w) * (J s w / d s w)
      rw [hc, mul_assoc, mul_div_cancel₀ _ hd']
    rw [hcore]
  have hrim (k : σ) (z : sphere (P.C k).center (P.C k).radius) :
      S k z = iteratedDeriv q (fun s => J s z / d s z) t := by
    apply hS k _ (sphere_subset_closedBall z.property)
    intro hz
    exact (ne_of_lt (D.poleInterior k)) (hz ▸ z.property)
  have hproj : iteratedDeriv q H t = -(Gfold * S j w) := by
    rw [iteratedDeriv_jointProject_same_disk (P.safe t ht) hs hα P.G P.mark S q P.trace
      hrim P.hol hSreg P.pos P.omitZero j hin
      (D.otherExterior j w hcl) hinr houtr, map_mul, href]
    dsimp [Gfold]
    ring
  have hHs : ContDiffAt ℝ q H t :=
    contDiffAt_infty.mp (smooth_jointProject_lowerSpatial (P.safe t ht) hs hα P.G P.mark
      P.trace ho hor) q
  have hCs : ContDiffAt ℝ q (scalarCorrection P) t :=
    contDiffAt_infty.mp (PhysicalYCorrection.smooth_scalarCorrection (P.safe t ht) hs hα
      P.G P.mark P.trace) q
  have hBs : ContDiffAt ℝ q (fun s => B s w) t := contDiffAt_infty.mp hB q
  have hQs : ContDiffAt ℝ q Q t := contDiffAt_infty.mp hQ q
  have hms : ContDiffAt ℝ q (fun s => (Gfold - B s w) * Q s) t :=
    (contDiffAt_const.sub hBs).mul hQs
  have hmul :
      iteratedDeriv q (fun s => (Gfold - B s w) * Q s) t =
      Gfold * quotientJet P t q w -
        ObjectiveResidue.jetMul (fun i => markJet P.C P.G P.n P.α t i w)
          (fun i => quotientJet P t i w) q := by
    have he : (fun s => (Gfold - B s w) * Q s) =
        fun s => Gfold * Q s - B s w * Q s := by
      funext s
      exact sub_mul _ _ _
    rw [he, iteratedDeriv_fun_sub (contDiffAt_const.mul hQs) (hBs.mul hQs),
      iteratedDeriv_const_mul_field, ObjectiveTaylor.iteratedDeriv_mul_eq_jetMul hBs hQs]
    rfl
  change iteratedDeriv (q + 1) Yw t = _
  rw [iteratedDeriv_succ', hy.iteratedDeriv_eq q,
    iteratedDeriv_fun_add (hms.add hHs) hCs, iteratedDeriv_fun_add hms hHs,
    hmul, hproj, hS j w hcl hnc]
  ring
structure StationaryData (P : PairedPath ι σ) (t : ℝ) extends Geometry P t where
  V : σ → ℂ → ℂ
  R : σ → ℂ → ℂ
  regularV : ∀ k, DifferentiableOn ℂ (V k) (closedBall (P.C k).center (P.C k).radius)
  regularR : ∀ k {z}, z ∈ closedBall (P.C k).center (P.C k).radius →
    z ≠ pole k → AnalyticAt ℂ (R k) z
  stationary : ∀ k z, z ∈ closedBall (P.C k).center (P.C k).radius →
    lowerSpatial P.n (P.α t) z = phaseDeriv P.n (P.α t) z * V k z
  angularV : ∀ k z, z ∈ closedBall (P.C k).center (P.C k).radius →
    z ≠ pole k → I * z / (P.n : ℂ) * deriv (V k) z = phaseDeriv P.n (P.α t) z * R k z
  reflectV : ∀ k z, z ∈ ball (P.C k).center (P.C k).radius →
    conj (V k (reflect z)) = V k z
theorem hasDerivAt_quotient_stationary_interior (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    (D : StationaryData P t) (j : σ) {w : ℂ} (hin : w ∈ ball (P.C j).center (P.C j).radius)
    (hnotcenter : w ≠ D.pole j) :
    HasDerivAt (fun s => lowerSpatial P.n (P.α s) w / phaseDeriv P.n (P.α s) w)
      (-physicalMark P.C P.G P.n (P.α t) w * D.R j w) t := by
  let B := physicalMark P.C P.G P.n (P.α t)
  let d := phaseDeriv P.n (P.α t)
  let a : ℂ := I * w / (P.n : ℂ)
  let J := lowerSpatial P.n (P.α t)
  have hcl := ball_subset_closedBall hin
  have hw : w ≠ 0 := fun e => P.omitZero j (e ▸ hcl)
  have hd : d w ≠ 0 := D.slopeNonzero j w hcl hnotcenter
  have hα : ContDiffAt ℝ ∞ P.α t :=
    P.smooth.contDiffAt (P.timeOpen.mem_nhds ht)
  have hslope := slope_time_derivative P.C P.G P.n (P.ode t ht) (D.offAtom j w hcl)
  have hB : DifferentiableAt ℂ B w :=
    (analytic_mark_fixed P.C P.G P.n (P.α t) (D.offAtom j w hcl)).differentiableAt
  have hV : DifferentiableAt ℂ (D.V j) w :=
    (D.regularV j w hcl).differentiableAt
      (mem_of_superset (isOpen_ball.mem_nhds hin) ball_subset_closedBall)
  have hY : timeDeriv (Y (fun u => lowerPart P.n (diskFunction (P.α u)))) t 1 =ᶠ[𝓝 w]
      fun z => -B z * D.V j z + scalarCorrection P t := by
    filter_upwards [isOpen_ball.mem_nhds hin, eventually_ne_nhds hnotcenter] with z hz hp
    have hq (k : σ) (u : ℂ) (hu : u ∈ closedBall (P.C k).center (P.C k).radius)
        (hp' : u ≠ D.pole k) : D.V k u = quotientJet P t 0 u := by
      simp only [quotientJet, iteratedDeriv_zero]
      exact (div_eq_iff (D.slopeNonzero k u hu hp')).mpr
        ((D.stationary k u hu).trans (mul_comm _ _)) |>.symm
    have h := lower_timeJet_of_folded_quotient P ht D.toGeometry 0 D.V hq D.regularV
      j hz hp (D.reflectV j z hz)
    simpa [ObjectiveResidue.jetMul, markJet, B, ← hq j z (ball_subset_closedBall hz) hp] using h
  have hD : HasDerivAt (fun z => -B z * D.V j z + scalarCorrection P t)
      (-deriv B w * D.V j w + -B w * deriv (D.V j) w) w :=
    (hB.hasDerivAt.neg.mul hV.hasDerivAt).add_const (scalarCorrection P t)
  have hN := angular_timeDeriv_Y P.n hα 1 hw
  have ha : 2 * (I / (2 * (P.n : ℂ))) * w = a := by
    have hn : (P.n : ℂ) ≠ 0 := by exact_mod_cast P.hn
    dsimp [a]
    field_simp [hn]
  rw [ha, Filter.EventuallyEq.deriv_eq hY, hD.deriv] at hN
  simp only [timeDeriv, iteratedDeriv_one] at hN
  change a * _ = deriv (fun s => lowerSpatial P.n (P.α s) w) t at hN
  have hJM : HasDerivAt (fun s => lowerSpatial P.n (P.α s) w)
      (a * (-deriv B w * D.V j w + -B w * deriv (D.V j) w)) t := by
    rw [hN]
    have hO : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne_fun continuous_id continuous_const
    have hJ := Yspatial_jets P.n hα hO (fun _ hz => hz)
    exact ((hJ.smooth w hw).differentiableAt (by simp)).hasDerivAt
  have hq : HasDerivAt (fun s => lowerSpatial P.n (P.α s) w / phaseDeriv P.n (P.α s) w)
      (((a * (-deriv B w * D.V j w + -B w * deriv (D.V j) w)) * d w -
        J w * (-a * deriv B w)) / d w ^ 2) t := by
    exact hJM.fun_div hslope hd
  have hst : J w = d w * D.V j w := D.stationary j w hcl
  have hang : a * deriv (D.V j) w = d w * D.R j w := D.angularV j w hcl hnotcenter
  have hval : -B w * D.R j w =
      ((a * (-deriv B w * D.V j w + -B w * deriv (D.V j) w)) * d w -
        J w * (-a * deriv B w)) / d w ^ 2 := by
    rw [hst]
    calc
      _ = (-B w * (d w * D.R j w) * d w) / d w ^ 2 := by
        rw [show -B w * (d w * D.R j w) * d w = (-B w * D.R j w) * d w ^ 2 by ring,
          mul_div_cancel_right₀ _ (pow_ne_zero 2 hd)]
      _ = _ := by rw [← hang]; ring
  change HasDerivAt _ (-B w * D.R j w) t
  rw [hval]
  exact hq
theorem hasDerivAt_quotient_stationary (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    (D : StationaryData P t) (j : σ) {w : ℂ} (hcl : w ∈ closedBall (P.C j).center (P.C j).radius)
    (hnotcenter : w ≠ D.pole j) :
    HasDerivAt (fun s => lowerSpatial P.n (P.α s) w / phaseDeriv P.n (P.α s) w)
      (-physicalMark P.C P.G P.n (P.α t) w * D.R j w) t := by
  let K := closedBall (P.C j).center (P.C j).radius
  let Ω := ball (P.C j).center (P.C j).radius \ {D.pole j}
  let B := physicalMark P.C P.G P.n (P.α t)
  let Q (s : ℝ) (z : ℂ) := lowerSpatial P.n (P.α s) z / phaseDeriv P.n (P.α s) z
  let L (z : ℂ) := deriv (fun s => Q s z) t
  let R (z : ℂ) := -B z * D.R j z
  have hα : ContDiffAt ℝ ∞ P.α t := P.smooth.contDiffAt (P.timeOpen.mem_nhds ht)
  let E : Set ℂ := {z | z ≠ 0} ∩ ⋂ i, {z | site ((P.α t).1 i) ≠ z}
  have hE : IsOpen E := (isOpen_ne_fun continuous_id continuous_const).inter
    (isOpen_iInter_of_finite fun _ => isOpen_ne_fun continuous_const continuous_id)
  have hsite (z : ℂ) (hz : z ∈ E) : ∀ i, site ((P.α t).1 i) ≠ z := mem_iInter.mp hz.2
  have dJ := phaseDeriv_jets P.n hα hE hsite
  let O := {z ∈ E | phaseDeriv P.n (P.α t) z ≠ 0}
  have hO : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hcont : ContinuousAt (phaseDeriv P.n (P.α t)) z := by
      have he : timeDeriv (fun s u => phaseDeriv P.n (P.α s) u) t 0 =
          phaseDeriv P.n (P.α t) := by
        funext u
        simp only [timeDeriv, iteratedDeriv_zero]
      rw [← he]
      exact (dJ.analytic 0 z hz.1).continuousAt
    exact inter_mem (hE.mem_nhds hz.1) (hcont.eventually_ne hz.2)
  have hwO : w ∈ O := ⟨⟨fun e => P.omitZero j (e ▸ hcl), mem_iInter.mpr (D.offAtom j w hcl)⟩,
    D.slopeNonzero j w hcl hnotcenter⟩
  have dO := phaseDeriv_jets P.n hα hO (fun z hz => hsite z hz.1)
  have nO := Yspatial_jets P.n hα hO (fun _ hz => hz.1.1)
  have qO : Jets t O Q := by
    simpa only [Q, lowerSpatial, div_eq_mul_inv] using nO.mul hO (dO.inv hO (fun _ hz => hz.2))
  have hL : ContinuousAt L w := by
    have he : timeDeriv Q t 1 = L := by
      funext z
      simp only [timeDeriv, iteratedDeriv_one, L]
    rw [← he]
    exact (qO.analytic 1 w hwO).continuousAt
  have hR : ContinuousWithinAt R K w := by
    have hb : ContinuousWithinAt B K w :=
      (analytic_mark_fixed P.C P.G P.n (P.α t) (D.offAtom j w hcl)).continuousAt.continuousWithinAt
    exact hb.neg.mul ((D.regularR j hcl hnotcenter).continuousAt.continuousWithinAt)
  have heq : EqOn L R Ω := by
    intro z hz
    exact (hasDerivAt_quotient_stationary_interior P ht D j hz.1 hz.2).deriv
  have hwcl : w ∈ closure Ω := by
    have hh : w ∈ closure (ball (P.C j).center (P.C j).radius) := by
      rw [closure_ball _ (P.pos j).ne']
      exact hcl
    rw [mem_closure_iff_frequently] at hh ⊢
    exact ((eventually_ne_nhds hnotcenter).and_frequently hh).mono fun z hz => ⟨hz.2, hz.1⟩
  have hEq : L w = R w := by
    haveI : (𝓝[Ω] w).NeBot := mem_closure_iff_clusterPt.mp hwcl
    exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[Ω] w) hL.continuousWithinAt
      (hR.mono (fun _ hz => ball_subset_closedBall hz.1))
      (heq.eventuallyEq_of_mem self_mem_nhdsWithin)
  have hder : HasDerivAt (fun s => Q s w) (L w) t :=
    ((qO.smooth w hwO).differentiableAt (by simp)).hasDerivAt
  rw [hEq] at hder
  exact hder
structure FirstQuotientExtension {P : PairedPath ι σ} {t : ℝ} (D : StationaryData P t) where
  S : σ → ℂ → ℂ
  regular : ∀ k, DifferentiableOn ℂ (S k) (closedBall (P.C k).center (P.C k).radius)
  agrees : ∀ k z, z ∈ closedBall (P.C k).center (P.C k).radius → z ≠ D.pole k →
    S k z = -physicalMark P.C P.G P.n (P.α t) z * D.R k z
  reflected : ∀ k z, z ∈ ball (P.C k).center (P.C k).radius →
    conj (S k (reflect z)) = S k z
theorem second_Y (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T) (D : StationaryData P t)
    (E : FirstQuotientExtension D)
    (j : σ) {w : ℂ} (hin : w ∈ ball (P.C j).center (P.C j).radius)
    (hnc : w ≠ D.pole j) :
    timeDeriv (Y (fun s => lowerPart P.n (diskFunction (P.α s)))) t 2 w =
      -markJet P.C P.G P.n P.α t 1 w * D.V j w +
        (physicalMark P.C P.G P.n (P.α t) w)^2 * D.R j w + deriv (scalarCorrection P) t := by
  let B := physicalMark P.C P.G P.n (P.α t)
  let S := E.S
  have hSt (i : σ) (z : ℂ) (hz : z ∈ closedBall (P.C i).center (P.C i).radius)
      (hn : z ≠ D.pole i) : S i z = quotientJet P t 1 z := by
    rw [show S i z = -B z * D.R i z from E.agrees i z hz hn]
    simpa only [quotientJet, iteratedDeriv_one] using
      (hasDerivAt_quotient_stationary P ht D i hz hn).deriv.symm
  have hcl := ball_subset_closedBall hin
  have hd := D.slopeNonzero j w hcl hnc
  have hq0 : PhysicalRegularTransport.quotientJet P t 0 w = D.V j w := by
    change lowerSpatial _ _ w / phaseDeriv _ _ w = _
    exact (div_eq_iff hd).mpr (by rw [D.stationary j w hcl, mul_comm])
  have hq1 := (hSt j w hcl hnc).symm
  have h := lower_timeJet_of_folded_quotient P ht D.toGeometry 1 S hSt E.regular j hin hnc
    (E.reflected j w hin)
  simp only [ObjectiveResidue.jetMul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self,
    iteratedDeriv_one, hq0, hq1] at h
  have hS := E.agrees j w hcl hnc
  change S j w = _ at hS
  rw [hS] at h
  refine h.trans ?_
  dsimp only [markJet, B]
  rw [iteratedDeriv_zero]
  ring
theorem cubic_cancellation {a d V Vz R Rz B Bz K Kz S : ℂ} (hd : d ≠ 0)
    (hV : a*Vz = d*R)
    (hN : a*(-Kz*V - K*Vz + 2*B*Bz*R + B^2*Rz) =
      d*S + 2*(-a*Bz)*(-B*R) + (-a*Kz)*V) :
    S = B^2 * (a*Rz) / d - K*R := by
  field_simp [hd]
  linear_combination -hN - K * hV
theorem second_quotient_interior (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    (D : StationaryData P t)
    (E : FirstQuotientExtension D) (j : σ) {w : ℂ} (hin : w ∈ ball (P.C j).center (P.C j).radius)
    (hnc : w ≠ D.pole j) :
    timeDeriv (quotient P) t 2 w =
      (physicalMark P.C P.G P.n (P.α t) w)^2 *
        ((I*w/(P.n:ℂ)) * deriv (D.R j) w) / phaseDeriv P.n (P.α t) w -
      markJet P.C P.G P.n P.α t 1 w * D.R j w := by
  let a := I*w/(P.n:ℂ)
  let B := physicalMark P.C P.G P.n (P.α t)
  let K := markJet P.C P.G P.n P.α t 1
  let d s := phaseDeriv P.n (P.α s) w
  let J s := lowerSpatial P.n (P.α s) w
  let Q s := quotient P s w
  let YF := Y (fun s => lowerPart P.n (diskFunction (P.α s)))
  have hcl := ball_subset_closedBall hin
  have ha := D.offAtom j w hcl
  have hw : w ≠ 0 := fun he => P.omitZero j (he ▸ hcl)
  have hd : d t ≠ 0 := D.slopeNonzero j w hcl hnc
  have hα := P.smooth.contDiffAt (P.timeOpen.mem_nhds ht)
  have hB := (analytic_mark_fixed P.C P.G P.n (P.α t) ha).differentiableAt
  have hK := (analytic_markJet P.C P.G P.n hα (P.safe t ht) 1 ha).differentiableAt
  have hV := (D.regularV j w hcl).differentiableAt
    (mem_of_superset (isOpen_ball.mem_nhds hin) ball_subset_closedBall)
  have hR := (D.regularR j hcl hnc).differentiableAt
  have hY : timeDeriv YF t 2 =ᶠ[𝓝 w] fun z =>
      -K z * D.V j z + B z^2 * D.R j z + deriv (scalarCorrection P) t := by
    filter_upwards [isOpen_ball.mem_nhds hin, eventually_ne_nhds hnc] with z hz hz'
    exact second_Y P ht D E j hz hz'
  have hf : HasDerivAt (fun z => -K z * D.V j z + B z^2 * D.R j z + deriv (scalarCorrection P) t)
      ((-deriv K w * D.V j w + -K w * deriv (D.V j) w) +
      ((2 : ℂ) * B w^(2-1) * deriv B w * D.R j w + B w^2 * deriv (D.R j) w)) w := by
    exact (((hK.hasDerivAt.neg.fun_mul hV.hasDerivAt).fun_add
      ((hB.hasDerivAt.fun_pow 2).fun_mul hR.hasDerivAt)).add_const _)
  have hJ := angular_timeDeriv_Y P.n hα 2 hw
  have ha' : 2*(I/(2*(P.n:ℂ)))*w = a := by
    dsimp only [a]
    have hnn : (P.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hn
    field_simp
  change 2*(I/(2*(P.n:ℂ)))*w * deriv (timeDeriv YF t 2) w = iteratedDeriv 2 J t at hJ
  rw [ha', hY.deriv_eq, hf.deriv] at hJ
  have hj2 : a * (-deriv K w * D.V j w - K w * deriv (D.V j) w +
      2 * B w * deriv B w * D.R j w + B w ^ 2 * deriv (D.R j) w) = iteratedDeriv 2 J t := by
    convert hJ using 1
    ring
  have hs1 : deriv d t = -a * deriv B w :=
    (slope_time_derivative P.C P.G P.n (P.ode t ht) ha).deriv
  have hs2 : iteratedDeriv 2 d t = -a * deriv K w := by
    have he := slope_succ_jet P.C P.G P.n P.timeOpen P.smooth P.safe P.ode ht ha 1
    change iteratedDeriv 2 d t = -a * realSpatial K w at he
    rw [realSpatial_eq_deriv hK] at he
    exact he
  obtain ⟨_, hqs, hds, _⟩ := PhysicalCubicTransport.spatial_jet_domains P ht hw ha hd
  have hq1 : deriv Q t = -B w * D.R j w :=
    (hasDerivAt_quotient_stationary P ht D j hcl hnc).deriv
  have hq0 : Q t = D.V j w := (div_eq_iff hd).mpr (by
    change lowerSpatial _ _ w = D.V j w * d t
    rw [D.stationary j w hcl, mul_comm])
  have he : (fun s => d s * Q s) =ᶠ[𝓝 t] J := by
    filter_upwards [hds.continuousAt.eventually_ne hd] with s hs
    change d s * (J s / d s) = J s
    change d s ≠ 0 at hs
    field_simp [hs]
  have hmul := (ObjectiveTaylor.iteratedDeriv_mul_eq_jetMul
    (contDiffAt_infty.mp hds 2) (contDiffAt_infty.mp hqs 2)).symm.trans (he.iteratedDeriv_eq 2)
  change ObjectiveResidue.jetMul (fun j => iteratedDeriv j d t)
    (fun j => iteratedDeriv j Q t) 2 = _ at hmul
  simp only [ObjectiveResidue.jetMul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, Nat.sub_zero, Nat.reduceSub,
    Nat.cast_one, Nat.cast_ofNat, one_mul, iteratedDeriv_zero, iteratedDeriv_one] at hmul
  apply cubic_cancellation (a := a) (B := B w) (Bz := deriv B w) (K := K w)
    (Kz := deriv K w) (S := iteratedDeriv 2 Q t) hd (D.angularV j w hcl hnc)
  refine hj2.trans (hmul.symm.trans ?_)
  rw [hs1, hs2, hq1, hq0]
  ring
theorem second_quotient_on_closedDisk (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    (D : StationaryData P t)
    (E : FirstQuotientExtension D) (j : σ)
    {w : ℂ} (hcl : w ∈ closedBall (P.C j).center (P.C j).radius)
    (hnc : w ≠ D.pole j) :
    timeDeriv (quotient P) t 2 w =
      (physicalMark P.C P.G P.n (P.α t) w)^2 *
        ((I*w/(P.n:ℂ)) * deriv (D.R j) w) / phaseDeriv P.n (P.α t) w -
      markJet P.C P.G P.n P.α t 1 w * D.R j w := by
  let U := ball (P.C j).center (P.C j).radius \ {D.pole j}
  have hw : w ≠ 0 := fun he => P.omitZero j (he ▸ hcl)
  have ha := D.offAtom j w hcl
  have hd := D.slopeNonzero j w hcl hnc
  have hα := P.smooth.contDiffAt (P.timeOpen.mem_nhds ht)
  have hleft := ((PhysicalCubicTransport.spatial_jet_domains P ht hw ha hd).1 2).continuousAt
  have hB := (analytic_mark_fixed P.C P.G P.n (P.α t) ha).continuousAt
  have hK := (analytic_markJet P.C P.G P.n hα (P.safe t ht) 1 ha).continuousAt
  have hD : ContinuousAt (phaseDeriv P.n (P.α t)) w := by
    unfold phaseDeriv
    fun_prop (disch := first | exact sub_ne_zero.mpr (ha _) | exact pow_ne_zero _ (sub_ne_zero.mpr (ha _)))
  have hr := D.regularR j hcl hnc
  have hright : ContinuousAt (fun z => (physicalMark P.C P.G P.n (P.α t) z)^2 *
        ((I*z/(P.n:ℂ)) * deriv (D.R j) z) / phaseDeriv P.n (P.α t) z -
      markJet P.C P.G P.n P.α t 1 z * D.R j z) w :=
    (((hB.pow 2).mul (((continuousAt_const.mul continuousAt_id).div_const _).mul
      hr.deriv.continuousAt)).div hD hd).sub (hK.mul hr.continuousAt)
  have hwcl : w ∈ closure U := by
    have hh : w ∈ closure (ball (P.C j).center (P.C j).radius) := by
      rw [closure_ball _ (P.pos j).ne']; exact hcl
    rw [mem_closure_iff_frequently] at hh ⊢
    exact ((eventually_ne_nhds hnc).and_frequently hh).mono fun z hz => ⟨hz.2, hz.1⟩
  haveI : (𝓝[U] w).NeBot := mem_closure_iff_clusterPt.mp hwcl
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[U] w) hleft.continuousWithinAt hright.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin (s := U) (a := w)] with z hz
  exact second_quotient_interior P ht D E j hz.1 hz.2
end Krzyz.Proofs.SameDiskTransport
end Replay_SameDiskTransport
noncomputable section Replay_SameDiskContact
namespace Krzyz.Proofs.SameDiskContact
open Complex Filter Metric Set AtomMotion ContourAtomMotion ContourReflection
open PhysicalCubic PhysicalStationaryY PhysicalObjectiveJets PhysicalYForcing
  PhysicalInteriorPhase MixedAtomicPhase FourierDefectMotion MovingQuotientJets
  FixedTraceJets DiskProjectionGerms AtomicReflectedEvolution Krzyz.Proofs.SameDiskTransport Krzyz.Proofs.SameDiskYForcing
open scoped Topology ComplexConjugate ContDiff
variable {ι σ : Type*} [Fintype ι] [Fintype σ]
set_option maxHeartbeats 1500000 in
theorem analytical_sharp {F : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hF : AnalyticAt ℂ F (reflect a)) : AnalyticAt ℂ (sharp F) a := by
  have hc : ContinuousAt reflect a := by
    unfold reflect
    exact continuous_star.continuousAt.inv₀ (by simpa using ha)
  rw [analyticAt_iff_eventually_differentiableAt] at hF ⊢
  filter_upwards [eventually_ne_nhds ha, hc hF] with w hw hfw
  change DifferentiableAt ℂ F (reflect w) at hfw
  have hq : DifferentiableAt ℂ (conj ∘ F ∘ conj) w⁻¹ :=
    differentiableAt_conj_conj_iff.mpr (by simpa only [reflect, map_inv₀] using hfw)
  have hcomp : DifferentiableAt ℂ (fun z => conj (F (conj z⁻¹))) w :=
    hq.comp w (differentiableAt_id.inv hw)
  have he : (fun z => conj (F (conj z⁻¹))) = sharp F := by
    funext z
    simp [sharp, reflect]
  exact he ▸ hcomp
set_option maxHeartbeats 1500000 in
theorem analytic_paired_raw
    (C : σ → Contour) (G : ∀ j, OnContour (C j)) (n : ℕ) (p : Shape ι)
    {w : ℂ} (hw : w ≠ 0)
    (ha : ∀ j, w ∉ sphere (C j).center (C j).radius)
    (har : ∀ j, reflect w ∉ sphere (C j).center (C j).radius) :
    AnalyticAt ℂ (pairedVelocity C G n p) w := by
  let Q (k : σ) := G k * Ring.inverse (phaseMap (C k) n p)
  have he : contourVelocity C G n p = rawSum C Q := by
    funext z
    unfold contourVelocity rawSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change _ * integrate (C k) (kernelMap (C k) z * G k *
      Ring.inverse (phaseMap (C k) n p)) = _ * integrate (C k) (kernelMap (C k) z * Q k)
    rw [mul_assoc (kernelMap (C k) z) (G k) (Ring.inverse (phaseMap (C k) n p))]
  unfold pairedVelocity paired
  rw [he]
  exact (analyticAt_rawSum C Q ha).add (analytical_sharp hw (analyticAt_rawSum C Q har))
set_option maxHeartbeats 1500000 in
theorem analytic_slope (n : ℕ) (p : Shape ι) {w : ℂ}
    (hoff : ∀ i, site (p.1 i) ≠ w) : AnalyticAt ℂ (phaseDeriv n p) w := by
  unfold phaseDeriv
  refine analyticAt_const.add (analyticAt_id.div_const.mul ?_)
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.div ((analyticAt_const.sub analyticAt_id).pow _)
    (pow_ne_zero _ (sub_ne_zero.mpr (hoff i)))
set_option maxHeartbeats 1500000 in
theorem exists_folded_contact_quotient (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    (D : Geometry P t) (j : σ)
    (hmark : AnalyticOnNhd ℂ (P.mark j) (closedBall (P.C j).center (P.C j).radius))
    (href : ∀ z ∈ closedBall (P.C j).center (P.C j).radius,
      reflect z ∈ closedBall (P.C j).center (P.C j).radius) :
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J (closedBall (P.C j).center (P.C j).radius) ∧
      ∀ z ∈ closedBall (P.C j).center (P.C j).radius, z ≠ D.pole j →
      (physicalMark P.C P.G P.n (P.α t) z - (P.mark j z + conj (P.mark j (reflect z)))) /
        phaseDeriv P.n (P.α t) z = J z := by
  let a := D.pole j
  let B := physicalMark P.C P.G P.n (P.α t)
  let d := phaseDeriv P.n (P.α t)
  let raw := pairedVelocity P.C P.G P.n (P.α t)
  let J : ℂ → ℂ := Function.update (fun z => (B z - (P.mark j z + conj (P.mark j (reflect z)))) / d z) a (raw a)
  have hin : a ∈ ball (P.C j).center (P.C j).radius := D.poleInterior j
  have hcl := ball_subset_closedBall hin
  have ha : a ≠ 0 := fun e => P.omitZero j (e ▸ hcl)
  refine ⟨J, ?_, fun z _ hz => ?_⟩
  · intro w hw
    by_cases hwa : w = a
    · subst w
      have haway (k : σ) : a ∉ sphere (P.C k).center (P.C k).radius := by
        by_cases hk : k = j
        · subst k
          exact ne_of_lt hin
        · exact fun hz => D.otherExterior j a hcl k hk (sphere_subset_closedBall hz)
      have hira := D.sameDisk j a hin
      have hawayr (k : σ) : reflect a ∉ sphere (P.C k).center (P.C k).radius := by
        by_cases hk : k = j
        · subst k
          exact ne_of_lt hira
        · exact fun hz => D.otherExterior j (reflect a) (ball_subset_closedBall hira) k hk
            (sphere_subset_closedBall hz)
      have hraw : AnalyticAt ℂ raw a := analytic_paired_raw P.C P.G P.n (P.α t) ha haway hawayr
      have hJ : AnalyticAt ℂ J a := by
        apply hraw.congr
        filter_upwards [isOpen_ball.mem_nhds hin] with z hz
        by_cases hza : z = a
        · subst z
          simp [J]
        · have hc := ball_subset_closedBall hz
          have he := mark_eq_folded_mark_add_slope_raw_inside P.G (P.safe t ht) P.mark P.trace
            P.hol P.pos P.omitZero j hz (D.otherExterior j z hc)
            (D.sameDisk j z hz)
            (D.otherExterior j (reflect z) (ball_subset_closedBall (D.sameDisk j z hz)))
            (D.offAtom j z hc)
          change B z = (P.mark j z + conj (P.mark j (reflect z))) + d z * raw z at he
          simp only [J, Function.update_of_ne hza, he, add_sub_cancel_left]
          exact (mul_div_cancel_left₀ _ (D.slopeNonzero j z hc hza)).symm
      exact hJ
    ·
      have hB := analytic_mark_fixed P.C P.G P.n (P.α t) (D.offAtom j w hw)
      have hd := analytic_slope P.n (P.α t) (D.offAtom j w hw)
      have hw0 : w ≠ 0 := fun e => P.omitZero j (e ▸ hw)
      have hfold := (hmark w hw).add (analytical_sharp hw0 (hmark (reflect w) (href w hw)))
      apply (hB.sub hfold |>.div hd (D.slopeNonzero j w hw hwa)).congr
      filter_upwards [eventually_ne_nhds hwa] with z hz
      simp [J, hz, B, d, sharp]
  · simp [J, hz, a, B, d]
set_option maxHeartbeats 1500000 in
theorem exists_first_quotient_extension (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    (D : StationaryData P t) (j : σ)
    (hmark : AnalyticOnNhd ℂ (P.mark j) (closedBall (P.C j).center (P.C j).radius))
    (hV : AnalyticOnNhd ℂ (D.V j) (closedBall (P.C j).center (P.C j).radius))
    (href : ∀ z ∈ closedBall (P.C j).center (P.C j).radius,
      reflect z ∈ closedBall (P.C j).center (P.C j).radius)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L (closedBall (P.C j).center (P.C j).radius))
    (hGR : ∀ z ∈ closedBall (P.C j).center (P.C j).radius, z ≠ D.pole j →
      L z = (P.mark j z + conj (P.mark j (reflect z))) * D.R j z) :
    ∃ S : ℂ → ℂ, AnalyticOnNhd ℂ S (closedBall (P.C j).center (P.C j).radius) ∧
      ∀ z ∈ closedBall (P.C j).center (P.C j).radius, z ≠ D.pole j →
        S z = -physicalMark P.C P.G P.n (P.α t) z * D.R j z := by
  obtain ⟨J, hJ, hcontact⟩ := exists_folded_contact_quotient P ht D.toGeometry j hmark href
  refine ⟨fun z => -(L z + J z * ((I * z / (P.n : ℂ)) * deriv (D.V j) z)), ?_, ?_⟩
  · intro z hz
    exact ((hL z hz).add ((hJ z hz).mul
      (((analyticAt_const.mul analyticAt_id).div_const).mul (hV z hz).deriv))).neg
  · intro z hz hp
    have hc := (div_eq_iff (D.slopeNonzero j z hz hp)).mp (hcontact z hz hp)
    dsimp only
    rw [hGR z hz hp, D.angularV j z hz hp]
    linear_combination (D.R j z) * hc
set_option maxHeartbeats 1500000 in
theorem first_quotient_extension_reflected (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    (D : StationaryData P t) (j : σ)
    (hpole : reflect (D.pole j) = D.pole j)
    (S : ℂ → ℂ) (hS : AnalyticOnNhd ℂ S (closedBall (P.C j).center (P.C j).radius))
    (hagree : ∀ z ∈ closedBall (P.C j).center (P.C j).radius, z ≠ D.pole j →
        S z = -physicalMark P.C P.G P.n (P.α t) z * D.R j z)
    (w : ℂ) (hw : w ∈ ball (P.C j).center (P.C j).radius) :
    conj (S (reflect w)) = S w := by
  have hpunc (z : ℂ) (hz : z ∈ ball (P.C j).center (P.C j).radius)
      (hp : z ≠ D.pole j) : conj (S (reflect z)) = S z := by
    have hcz := ball_subset_closedBall hz
    have hcr := ball_subset_closedBall (D.sameDisk j z hz)
    have h0 : z ≠ 0 := fun e => P.omitZero j (e ▸ hcz)
    have hpr : reflect z ≠ D.pole j := by
      intro e
      apply hp
      have er := congrArg reflect e
      simpa [reflect, map_inv₀] using er.trans hpole
    have hq := hasDerivAt_quotient_stationary P ht D j hcz hp
    have hqr := hasDerivAt_quotient_stationary P ht D j hcr hpr
    rw [← hagree z hcz hp] at hq
    rw [← hagree (reflect z) hcr hpr] at hqr
    have hα := P.smooth.contDiffAt (P.timeOpen.mem_nhds ht)
    have haf : ∀ᶠ s in 𝓝 t, ∀ i, site ((P.α s).1 i) ≠ z := by
      apply eventually_all.mpr
      intro i
      have hc : ContDiffAt ℝ ∞ (fun s => site ((P.α s).1 i)) t := by
        change ContDiffAt ℝ ∞ (fun s => exp (ofRealCLM ((P.α s).1 i) * I)) t
        fun_prop
      exact hc.continuousAt.eventually_ne (D.offAtom j z hcz i)
    have he : (fun s => conj (lowerSpatial P.n (P.α s) (reflect z) /
        phaseDeriv P.n (P.α s) (reflect z))) =ᶠ[𝓝 t] fun s =>
        lowerSpatial P.n (P.α s) z / phaseDeriv P.n (P.α s) z := by
      filter_upwards [haf] with s hs
      have hn : conj (lowerSpatial P.n (P.α s) (reflect z)) = lowerSpatial P.n (P.α s) z :=
        congrFun (sharp_lowerSpatial P.n (P.α s)) z
      rw [map_div₀, hn, phaseDeriv_reflect P.n (P.α s) h0 hs, conj_conj]
    have hc := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hqr
    exact (hc.congr_of_eventuallyEq he.symm).unique hq
  by_cases hp : w = D.pole j
  · subst w
    let U := ball (P.C j).center (P.C j).radius \ {D.pole j}
    have hU : U ∈ 𝓝[≠] (D.pole j) :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hw)) self_mem_nhdsWithin
    have h0 : D.pole j ≠ 0 := fun e => P.omitZero j (e ▸ ball_subset_closedBall hw)
    have hleft := (analytical_sharp h0 (hS _ (ball_subset_closedBall (D.sameDisk j _ hw)))).continuousAt
    have hright := (hS _ (ball_subset_closedBall hw)).continuousAt
    exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (D.pole j))
      (hleft.mono_left nhdsWithin_le_nhds) (hright.mono_left nhdsWithin_le_nhds)
      (Filter.mem_of_superset hU (fun z hz => hpunc z hz.1 hz.2))
  · exact hpunc w hw hp
set_option maxHeartbeats 1500000 in
theorem nonempty_firstQuotientExtension (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    (D : StationaryData P t)
    (hpole : ∀ k, reflect (D.pole k) = D.pole k)
    (hmark : ∀ k, AnalyticOnNhd ℂ (P.mark k) (closedBall (P.C k).center (P.C k).radius))
    (hV : ∀ k, AnalyticOnNhd ℂ (D.V k) (closedBall (P.C k).center (P.C k).radius))
    (href : ∀ k z, z ∈ closedBall (P.C k).center (P.C k).radius →
      reflect z ∈ closedBall (P.C k).center (P.C k).radius)
    (L : σ → ℂ → ℂ)
    (hL : ∀ k, AnalyticOnNhd ℂ (L k) (closedBall (P.C k).center (P.C k).radius))
    (hGR : ∀ k z, z ∈ closedBall (P.C k).center (P.C k).radius → z ≠ D.pole k →
      L k z = (P.mark k z + conj (P.mark k (reflect z))) * D.R k z) :
    Nonempty (FirstQuotientExtension D) := by
  classical
  choose S hS hAgree using fun k => exists_first_quotient_extension P ht D k
    (hmark k) (hV k) (href k) (L k) (hL k) (hGR k)
  exact ⟨⟨S, fun k z hz => (hS k z hz).differentiableAt.differentiableWithinAt,
    hAgree, fun k => first_quotient_extension_reflected P ht D k (hpole k) (S k)
      (hS k) (hAgree k)⟩⟩
end Krzyz.Proofs.SameDiskContact
end Replay_SameDiskContact
noncomputable section Replay_SameDiskCubicAlgebra
namespace Krzyz.Proofs.SameDiskCubicAlgebra
theorem cubic_correction {d a b bt g v r rz z g₀ b₀ r₁ : ℂ}
    (hd : d ≠ 0) (hb : b = g + d * v) (hg : g = z * g₀)
    (hbg : b + g = z * b₀) (hrz : z ^ 2 * rz = r₁) :
    g * (-bt * r + b ^ 2 * a * rz / d) - g ^ 3 * a * rz / d =
      -bt * (g * r) + v * g₀ * b₀ * a * r₁ := by
  calc
    _ = -bt * (g * r) + v * g * (b + g) * a * rz := by
      rw [hb]
      field_simp
      ring
    _ = _ := by
      rw [hbg, hg]
      linear_combination (v * g₀ * b₀ * a) * hrz
end Krzyz.Proofs.SameDiskCubicAlgebra
end Replay_SameDiskCubicAlgebra
noncomputable section Replay_SameDiskResidue
namespace Krzyz.Proofs.SameDiskResidue
open Complex Metric Set AtomMotion ContourAtomMotion ContourReflection
open PhysicalCubic PhysicalObjectiveJets PhysicalYForcing PhysicalInteriorPhase
  MixedAtomicPhase MovingQuotientJets SameDiskTransport SameDiskContact
open scoped Topology ComplexConjugate
theorem objective_cubic_eq_offCenter_simple_residue {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T) (D : Geometry P t)
    (F E : σ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) (closedBall (P.C k).center (P.C k).radius))
    (hE : ∀ k, DifferentiableOn ℂ (E k) (closedBall (P.C k).center (P.C k).radius))
    (he : ∀ k w, w ∈ sphere (P.C k).center (P.C k).radius →
      timeDeriv (fun s z => pairedNumerator P.n (P.α s) (P.mark k) z /
        phaseDeriv P.n (P.α s) z) t 2 w = (w - D.pole k)⁻¹ * F k w + E k w) :
    iteratedDeriv 3 P.objective t = ∑ k, (F k (D.pole k)).re := by
  unfold PairedPath.objective
  rw [iteratedDeriv_objective_eq_contour P.G P.hn P.timeOpen ht
      P.smooth P.ode P.safe P.rpos P.rlt P.mark P.trace P.hol P.pos P.omitZero P.exterior
      P.reflectedExterior P.insideSources 2]
  apply Finset.sum_congr rfl
  intro k _
  let c := (P.C k).center
  let r := (P.C k).radius
  let p := D.pole k
  have hi : p ∈ ball c r := D.poleInterior k
  have hM : CircleIntegrable (fun w => (w - p)⁻¹ * F k w) c r := by
    have hInv : ContinuousOn (fun w : ℂ => (w - p)⁻¹) (sphere c r) := by
      refine (continuousOn_id.sub continuousOn_const).inv₀ ?_
      intro z hz
      apply sub_ne_zero.mpr
      intro hzp
      change z = p at hzp
      subst z
      exact (ne_of_lt (mem_ball.mp hi)) (mem_sphere.mp hz)
    exact (hInv.mul ((hF k).continuousOn.mono sphere_subset_closedBall)).circleIntegrable
      (P.C k).nonneg
  have hJ := (hF k).mono closure_ball_subset_closedBall |>.diffContOnCl
  have hC := hJ.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hi
  rw [circleIntegral.integral_congr (P.C k).nonneg (he k),
    circleIntegral.integral_add hM
      (((hE k).continuousOn.mono sphere_subset_closedBall).circleIntegrable (P.C k).nonneg),
    ((hE k).mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero (P.C k).nonneg,
    add_zero]
  exact congrArg Complex.re (by simpa only [smul_eq_mul] using hC)
theorem cubic_at_double_phase_poles {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T) (D : StationaryData P t)
    (hmark : ∀ k, AnalyticOnNhd ℂ (P.mark k) (closedBall (P.C k).center (P.C k).radius))
    (href : ∀ k z, z ∈ closedBall (P.C k).center (P.C k).radius →
      reflect z ∈ closedBall (P.C k).center (P.C k).radius)
    (hreal : ∀ k z, z ∈ closedBall (P.C k).center (P.C k).radius →
      conj (P.mark k (reflect z)) = P.mark k z)
    (Q₁ : FirstQuotientExtension D)
    (U g₁ R₁ L : σ → ℂ → ℂ)
    (hU : ∀ k, AnalyticOnNhd ℂ (U k) (closedBall (P.C k).center (P.C k).radius))
    (hUn : ∀ k z, z ∈ closedBall (P.C k).center (P.C k).radius → U k z ≠ 0)
    (hg₁ : ∀ k, AnalyticOnNhd ℂ (g₁ k) (closedBall (P.C k).center (P.C k).radius))
    (hR₁ : ∀ k, AnalyticOnNhd ℂ (R₁ k) (closedBall (P.C k).center (P.C k).radius))
    (hL : ∀ k, AnalyticOnNhd ℂ (L k) (closedBall (P.C k).center (P.C k).radius))
    (hd : ∀ k z, z ∈ sphere (P.C k).center (P.C k).radius →
      phaseDeriv P.n (P.α t) z = (z - D.pole k)^2 * U k z)
    (hg : ∀ k z, z ∈ sphere (P.C k).center (P.C k).radius →
      2 * P.mark k z = (z - D.pole k) * g₁ k z)
    (hR : ∀ k z, z ∈ sphere (P.C k).center (P.C k).radius →
      (z - D.pole k)^2 * deriv (D.R k) z = R₁ k z)
    (hGR : ∀ k z, z ∈ sphere (P.C k).center (P.C k).radius →
      (2 * P.mark k z) * D.R k z = L k z) :
    iteratedDeriv 3 P.objective t =
      ∑ k, ((g₁ k (D.pole k))^3 * R₁ k (D.pole k) /
        ((2 * (P.n : ℂ)) * U k (D.pole k))).re := by
  classical
  choose J hJ hj using fun k => exists_folded_contact_quotient P ht D.toGeometry k (hmark k) (href k)
  let K := markJet P.C P.G P.n P.α t 1
  let N : ℂ := P.n
  let a (z : ℂ) := I * z / N
  let E k z := (-I / z) / 2 *
    (-K z * L k z + J k z * g₁ k z *
      (2 * g₁ k z + (z - D.pole k) * U k z * J k z) * a z * R₁ k z)
  let F k z := (g₁ k z)^3 * R₁ k z / ((2 * N) * U k z)
  have hn : N ≠ 0 := by
    change (P.n : ℂ) ≠ 0
    exact_mod_cast P.hn
  apply objective_cubic_eq_offCenter_simple_residue P ht D.toGeometry F E
  · intro k z hz
    exact ((((hg₁ k z hz).pow 3).mul (hR₁ k z hz)).div
      (analyticAt_const.mul (hU k z hz))
      (mul_ne_zero (mul_ne_zero (by norm_num) hn) (hUn k z hz))).differentiableAt.differentiableWithinAt
  · intro k z hz
    have h0 : z ≠ 0 := fun e => P.omitZero k (e ▸ hz)
    have hα := P.smooth.contDiffAt (P.timeOpen.mem_nhds ht)
    have hK := analytic_markJet P.C P.G P.n hα (P.safe t ht) 1 (D.offAtom k z hz)
    have ha : AnalyticAt ℂ a z := (analyticAt_const.mul analyticAt_id).div_const
    have hinner : AnalyticAt ℂ (fun u => -K u * L k u + J k u * g₁ k u *
        (2 * g₁ k u + (u - D.pole k) * U k u * J k u) * a u * R₁ k u) z := (hK.neg.mul (hL k z hz)).add
      (((((hJ k z hz).mul (hg₁ k z hz)).mul
        ((analyticAt_const.mul (hg₁ k z hz)).add
          (((analyticAt_id.sub analyticAt_const).mul (hU k z hz)).mul (hJ k z hz)))).mul ha).mul
            (hR₁ k z hz))
    exact (((analyticAt_const.div analyticAt_id h0).div_const).mul
      hinner).differentiableAt.differentiableWithinAt
  · intro k z hz
    have hc := sphere_subset_closedBall hz
    have hp : z ≠ D.pole k := fun e => (ne_of_lt (D.poleInterior k)) (e ▸ hz)
    have hz0 : z ≠ 0 := fun e => P.omitZero k (e ▸ hc)
    have hzP := sub_ne_zero.mpr hp
    let d := phaseDeriv P.n (P.α t) z
    let B := physicalMark P.C P.G P.n (P.α t) z
    let G := 2 * P.mark k z
    have hdn : d ≠ 0 := D.slopeNonzero k z hc hp
    have hcontact := (div_eq_iff hdn).mp (hj k z hc hp)
    rw [hreal k z hc] at hcontact
    have hB : B = G + d * J k z := by
      change physicalMark P.C P.G P.n (P.α t) z = _
      dsimp [G, d]
      linear_combination hcontact
    have hBg : B + G =
        (z - D.pole k) * (2 * g₁ k z + (z - D.pole k) * U k z * J k z) := by
      rw [hB]
      change 2 * P.mark k z + phaseDeriv P.n (P.α t) z * J k z + 2 * P.mark k z = _
      rw [hd k z hz, hg k z hz]
      ring
    have hcorr := SameDiskCubicAlgebra.cubic_correction (a := a z)
      (bt := K z) (r := D.R k z) hdn hB (hg k z hz) hBg (hR k z hz)
    rw [hGR k z hz] at hcorr
    have hmain : ((-I / z) / 2) * (G ^ 3 * a z * deriv (D.R k) z / d) =
        (z - D.pole k)⁻¹ * F k z := by
      change _ * ((2 * P.mark k z)^3 * _ * _ / phaseDeriv P.n (P.α t) z) = _
      rw [hd k z hz, hg k z hz]
      dsimp [F, a]
      field_simp [hn, hz0, hzP, hUn k z hc]
      rw [← hR k z hz]
      ring_nf
      simp [Complex.I_sq]
    rw [PhysicalCubicResidue.timeJet_paired_eq_spatial]
    change (P.mark k z * (-I / z)) *
      timeDeriv (PhysicalCubicTransport.quotient P) t 2 z = _
    rw [second_quotient_on_closedDisk P ht D Q₁ k hc hp]
    change (P.mark k z * (-I / z)) *
      (B^2 * (a z * deriv (D.R k) z) / d - K z * D.R k z) = _
    rw [← hmain]
    dsimp only [E]
    calc
      _ = ((-I / z) / 2) *
          (G * (-K z * D.R k z + B^2 * a z * deriv (D.R k) z / d)) := by
        dsimp [G]
        ring
      _ = _ := by linear_combination ((-I / z) / 2) * hcorr
end Krzyz.Proofs.SameDiskResidue
end Replay_SameDiskResidue
noncomputable section Replay_Existence
open Filter Function Metric Set
open scoped ENNReal NNReal Topology
namespace Krzyz
def GlobalMaximizer (n : ℕ) (f : ℂ → ℂ) : Prop :=
  Admissible f ∧ ∀ g : ℂ → ℂ, Admissible g → ‖coeff n g‖ ≤ ‖coeff n f‖
theorem norm_coeff_le_one_of_admissible {f : ℂ → ℂ} (hf : Admissible f) (n : ℕ) :
    ‖coeff n f‖ ≤ 1 := by
  let E : Set ℝ := {r | ‖coeff n f‖ * r ^ n ≤ 1}
  have hclosed : IsClosed E :=
    isClosed_le (continuous_const.mul (continuous_id.pow n)) continuous_const
  have hcontain : Ioo (0 : ℝ) 1 ⊆ E := by
    intro r hr
    have hd := hf.1.diffContOnCl_ball
      (closedBall_subset_ball (show r < 1 from hr.2) : closedBall (0 : ℂ) r ⊆ disk)
    have hsphere (z : ℂ) (hz : z ∈ sphere 0 r) : ‖f z‖ ≤ 1 :=
      (hf.2 z ((sphere_subset_closedBall.trans (closedBall_subset_ball hr.2)) hz)).2.le
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr.1 hd hsphere
    have hnc := (le_div_iff₀ (pow_pos hr.1 n)).mp hc
    change ‖coeff n f‖ * r ^ n ≤ 1
    rw [coeff, norm_div, Complex.norm_natCast]
    calc
      ‖iteratedDeriv n f 0‖ / (n.factorial : ℝ) * r ^ n =
          (‖iteratedDeriv n f 0‖ * r ^ n) / (n.factorial : ℝ) := by ring
      _ ≤ 1 := (div_le_one₀ (by positivity : 0 < (n.factorial : ℝ))).mpr
        (by simpa only [mul_one] using hnc)
  have hone : (1 : ℝ) ∈ E := hclosed.closure_subset_iff.mpr hcontain (by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact right_mem_Icc.mpr zero_le_one)
  simpa [E] using hone
theorem exists_norm_pow_comparison {z : ℂ} (hz : z ∈ disk) :
    ∃ m : ℕ, ∀ f : ℂ → ℂ, Admissible f →
      ‖f 0‖ ^ m ≤ ‖f z‖ ∧ ‖f z‖ ^ m ≤ ‖f 0‖ := by
  let r := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_disk.mp hz
  have hr : 0 < 1 - r := sub_pos.mpr hr1
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 + r) / (1 - r))
  refine ⟨m, ?_⟩
  intro f hf
  obtain ⟨g, hg, hexp⟩ := hf.exists_holomorphic_log
  have hgneg (w : ℂ) (hw : w ∈ disk) : (g w).re < 0 := by
    have hw' := (hf.2 w hw).2
    rwa [← hexp hw, Function.comp_apply, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp] at hw'
  let t := -(g 0).re
  let H : ℂ → ℂ := fun w => (t : ℂ) + g 0 - g w
  have ht : 0 < t := neg_pos.mpr (hgneg 0 zero_mem_disk)
  have hHre (w : ℂ) : (H w).re = -(g w).re := by
    simp only [H, t, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    ring
  have hHpos (w : ℂ) (hw : w ∈ disk) : 0 < (H w).re := by
    rw [hHre]
    exact neg_pos.mpr (hgneg w hw)
  have hH0 : H 0 = (t : ℂ) := by simp [H]
  have hHd : DifferentiableOn ℂ H disk :=
    (differentiableOn_const ((t : ℂ) + g 0)).sub hg
  have hden (w : ℂ) (hw : w ∈ disk) : H w + (t : ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at he
    linarith only [he, hHpos w hw, ht]
  let b : ℂ → ℂ := fun w => (H w - (t : ℂ)) / (H w + (t : ℂ))
  have hbd : DifferentiableOn ℂ b disk :=
    (hHd.sub (differentiableOn_const (t : ℂ))).div
      (hHd.add (differentiableOn_const (t : ℂ))) hden
  have hb0 : b 0 = 0 := by simp [b, hH0]
  have hbmap : MapsTo b disk (closedBall 0 1) := by
    intro w hw
    rw [mem_closedBall, dist_zero_right]
    change ‖(H w - (t : ℂ)) / (H w + (t : ℂ))‖ ≤ 1
    rw [norm_div, div_le_one₀ (norm_pos_iff.mpr (hden w hw))]
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
      Complex.ofReal_re, Complex.sub_im, Complex.add_im, Complex.ofReal_im, sub_zero, add_zero]
    nlinarith only [mul_nonneg (hHpos w hw).le ht.le]
  have hbz := Complex.norm_le_norm_of_mapsTo_ball hbd hbmap hb0 hr1
  have hzratio : ‖H z - (t : ℂ)‖ ≤ r * ‖H z + (t : ℂ)‖ := by
    change ‖(H z - (t : ℂ)) / (H z + (t : ℂ))‖ ≤ r at hbz
    exact (div_le_iff₀ (norm_pos_iff.mpr (hden z hz))).mp (by simpa only [norm_div] using hbz)
  have hzsq := pow_le_pow_left₀ (norm_nonneg _) hzratio 2
  simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, Complex.sub_im, Complex.add_im, Complex.ofReal_im, sub_zero, add_zero] at hzsq
  have hrsq : 0 ≤ 1 - r ^ 2 := by
    nlinarith only [mul_nonneg hr.le (show 0 ≤ 1 + r from by positivity)]
  have hre_sq : ((H z).re - t) ^ 2 ≤ (r * ((H z).re + t)) ^ 2 := by
    nlinarith only [hzsq, mul_nonneg hrsq (sq_nonneg (H z).im)]
  obtain ⟨hzlo, hzhi⟩ :=
    abs_le_of_sq_le_sq' hre_sq (mul_nonneg hr0 (add_pos (hHpos z hz) ht).le)
  have hm_sr : 1 + r ≤ (m : ℝ) * (1 - r) := ((div_lt_iff₀ hr).mp hm).le
  have hupper : (H z).re ≤ (m : ℝ) * t := by
    apply (mul_le_mul_iff_left₀ hr).mp
    calc
      (H z).re * (1 - r) ≤ t * (1 + r) := by nlinarith only [hzhi]
      _ ≤ t * ((m : ℝ) * (1 - r)) := mul_le_mul_of_nonneg_left hm_sr ht.le
      _ = ((m : ℝ) * t) * (1 - r) := by ring
  have hlower : t ≤ (m : ℝ) * (H z).re := by
    apply (mul_le_mul_iff_left₀ hr).mp
    calc
      t * (1 - r) ≤ (H z).re * (1 + r) := by nlinarith only [hzlo]
      _ ≤ (H z).re * ((m : ℝ) * (1 - r)) := mul_le_mul_of_nonneg_left hm_sr (hHpos z hz).le
      _ = ((m : ℝ) * (H z).re) * (1 - r) := by ring
  have hfnorm (w : ℂ) (hw : w ∈ disk) : ‖f w‖ = Real.exp (-(H w).re) := by
    rw [← hexp hw, Function.comp_apply, Complex.norm_exp, hHre, neg_neg]
  constructor
  · rw [hfnorm 0 zero_mem_disk, hfnorm z hz, ← Real.exp_nat_mul, hH0, Complex.ofReal_re]
    exact Real.exp_le_exp.mpr (by simpa only [mul_neg] using neg_le_neg hupper)
  · rw [hfnorm z hz, hfnorm 0 zero_mem_disk, ← Real.exp_nat_mul, hH0, Complex.ofReal_re]
    exact Real.exp_le_exp.mpr (by simpa only [mul_neg] using neg_le_neg hlower)
def taylorData : Set (ℕ → ℂ) :=
  Set.range fun f : {f : ℂ → ℂ // Admissible f} => fun k => coeff k f.val
def coefficientBox : Set (ℕ → ℂ) :=
  Set.pi Set.univ fun _ => closedBall (0 : ℂ) 1
theorem taylorData_subset_box : taylorData ⊆ coefficientBox := by
  rintro a ⟨f, rfl⟩ k _
  simpa only [mem_closedBall, dist_zero_right] using norm_coeff_le_one_of_admissible f.property k
theorem isCompact_closure_taylorData : IsCompact (closure taylorData) := by
  have hbox : IsCompact coefficientBox := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  exact hbox.of_isClosed_subset isClosed_closure (hbox.isClosed.closure_subset_iff.mpr taylorData_subset_box)
theorem realizes_taylorData_of_nonzero {n : ℕ} (hn : 0 < n) {a : ℕ → ℂ}
    (ha : a ∈ closure taylorData) (haₙ : 0 < ‖a n‖) :
    ∃ f : ℂ → ℂ, Admissible f ∧ ∀ k : ℕ, coeff k f = a k := by
  have hbox : IsClosed coefficientBox :=
    (isCompact_univ_pi (fun _ => isCompact_closedBall _ _) : IsCompact coefficientBox).isClosed
  have hac : ∀ k : ℕ, ‖a k‖ ≤ 1 := fun k => by
    have h := (hbox.closure_subset_iff.mpr taylorData_subset_box ha) k (mem_univ k)
    simpa only [mem_closedBall, dist_zero_right] using h
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    have hp := p.le_radius_of_bound 1 (r := (1 : ℝ≥0)) fun k => by
      simpa only [p, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
        using hac k
    simpa only [ENNReal.coe_one] using hp
  let F : ℂ → ℂ := p.sum
  have hF : HasFPowerSeriesOnBall F p 0 p.radius :=
    p.hasFPowerSeriesOnBall ((show (0 : ℝ≥0∞) < 1 by simp).trans_le hrad)
  have hFdiff : DifferentiableOn ℂ F disk := by
    refine hF.differentiableOn.mono ?_
    have hs : eball (0 : ℂ) 1 ⊆ eball 0 p.radius := eball_subset_eball hrad
    rwa [← ENNReal.coe_one, eball_coe, NNReal.coe_one] at hs
  have hFcoeff (k : ℕ) : coeff k F = a k := by
    have he : (k.factorial : ℂ) * a k = iteratedDeriv k F 0 := by
      simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
        nsmul_eq_mul, iteratedDeriv_eq_iteratedFDeriv] using hF.factorial_smul (1 : ℂ) k
    unfold coeff
    exact (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))).mpr
      (by simpa only [mul_comm] using he.symm)
  have hFsum (z : ℂ) : F z = ∑' k : ℕ, a k * z ^ k := by
    simpa only [F, p, FormalMultilinearSeries.ofScalarsSum, smul_eq_mul]
      using FormalMultilinearSeries.ofScalars_sum_eq a z
  obtain ⟨q, hq, hqlim⟩ := mem_closure_iff_seq_limit.mp ha
  have hfexists (j : ℕ) : ∃ f : {f : ℂ → ℂ // Admissible f}, (fun k => coeff k f.val) = q j :=
    hq j
  let f (j : ℕ) := Classical.choose (hfexists j)
  have hfj (j : ℕ) : (fun k => coeff k (f j).val) = q j := Classical.choose_spec (hfexists j)
  have hcoefflim (k : ℕ) : Tendsto (fun j => coeff k (f j).val) atTop (𝓝 (a k)) :=
    ((tendsto_pi_nhds.mp hqlim) k).congr fun j => (congrFun (hfj j) k).symm
  have hvals (z : ℂ) (hz : z ∈ disk) : Tendsto (fun j => (f j).val z) atTop (𝓝 (F z)) := by
    rw [hFsum]
    have hlim := tendsto_tsum_of_dominated_convergence
      (f := fun j k => coeff k (f j).val * z ^ k) (g := fun k => a k * z ^ k)
      (summable_geometric_of_lt_one (norm_nonneg z) (mem_disk.mp hz))
      (fun k => (hcoefflim k).mul_const (z ^ k))
      (Eventually.of_forall fun j k => by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) k)
          (norm_coeff_le_one_of_admissible (f j).property k))
    exact hlim.congr fun j => taylor_eq (f j).property hz
  have hFle (z : ℂ) (hz : z ∈ disk) : ‖F z‖ ≤ 1 :=
    le_of_tendsto' ((hvals z hz).norm) fun j => ((f j).property.2 z hz).2.le
  have hFnotconst (c : ℂ) : ¬ EqOn F (fun _ => c) disk := by
    intro he
    have hncoeff : a n = 0 := by
      rw [← hFcoeff n, coeff_eq_of_eqOn he n, coeff, iteratedDeriv_const, if_neg hn.ne', zero_div]
    exact haₙ.ne' (by simp only [hncoeff, norm_zero])
  have hFpow (z : ℂ) (hz : z ∈ disk) :
      ∃ m : ℕ, ‖F 0‖ ^ m ≤ ‖F z‖ ∧ ‖F z‖ ^ m ≤ ‖F 0‖ := by
    obtain ⟨m, hcmp⟩ := exists_norm_pow_comparison hz
    refine ⟨m, ?_, ?_⟩
    · exact le_of_tendsto_of_tendsto ((hvals 0 zero_mem_disk).norm.pow m) (hvals z hz).norm
        (Eventually.of_forall fun j => (hcmp (f j).val (f j).property).1)
    · exact le_of_tendsto_of_tendsto ((hvals z hz).norm.pow m) (hvals 0 zero_mem_disk).norm
        (Eventually.of_forall fun j => (hcmp (f j).val (f j).property).2)
  have hF0 : F 0 ≠ 0 := by
    intro hzero
    apply hFnotconst 0
    intro z hz
    obtain ⟨m, _, hcmp⟩ := hFpow z hz
    by_contra hne
    have hpos := pow_pos (norm_pos_iff.mpr hne) m
    rw [hzero, norm_zero] at hcmp
    exact (not_le_of_gt hpos) hcmp
  refine ⟨F, ⟨hFdiff, ?_⟩, hFcoeff⟩
  intro z hz
  constructor
  · obtain ⟨m, hcmp, _⟩ := hFpow z hz
    exact norm_pos_iff.mp ((pow_pos (norm_pos_iff.mpr hF0) m).trans_le hcmp)
  · refine lt_of_le_of_ne (hFle z hz) ?_
    intro he
    have hmax : IsMaxOn (norm ∘ F) disk z := isMaxOn_iff.mpr fun w hw => by
      simpa only [Function.comp_def, he] using hFle w hw
    exact hFnotconst (F z) (Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      Metric.isPreconnected_ball Metric.isOpen_ball hFdiff hz hmax)
theorem exists_globalMaximizer (n : ℕ) (hn : 0 < n) : ∃ f : ℂ → ℂ, GlobalMaximizer n f := by
  let g := model n 1 1
  have hg : Admissible g := model_admissible hn (by simp) (by simp)
  have hgc : ‖coeff n g‖ = bound := norm_coeff_model hn (by simp) (by simp)
  have hb : 0 < bound := div_pos (by norm_num) (Real.exp_pos _)
  have hgdata : (fun k => coeff k g) ∈ closure taylorData :=
    subset_closure (show (fun k => coeff k g) ∈ taylorData from ⟨⟨g, hg⟩, rfl⟩)
  obtain ⟨a, ha, hmax⟩ := isCompact_closure_taylorData.exists_isMaxOn ⟨_, hgdata⟩
    ((continuous_apply n).norm.continuousOn : ContinuousOn (fun b : ℕ → ℂ => ‖b n‖) _)
  have hpos : 0 < ‖a n‖ := hb.trans_le (hgc ▸ (isMaxOn_iff.mp hmax _ hgdata))
  obtain ⟨f, hf, hcoeff⟩ := realizes_taylorData_of_nonzero hn ha hpos
  refine ⟨f, hf, ?_⟩
  intro F hF
  rw [hcoeff n]
  exact isMaxOn_iff.mp hmax _ (subset_closure
    (show (fun k => coeff k F) ∈ taylorData from ⟨⟨F, hF⟩, rfl⟩))
end Krzyz
end Replay_Existence
noncomputable section Replay_Normalization
namespace Krzyz
def rotate (η ξ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  η * f (ξ * z)
theorem mul_mapsTo_disk {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    Set.MapsTo (ξ * ·) disk disk := by
  intro z hz
  rw [mem_disk, norm_mul, hξ, one_mul]
  exact mem_disk.mp hz
theorem admissible_rotate {f : ℂ → ℂ} (hf : Admissible f) {η ξ : ℂ}
    (hη : ‖η‖ = 1) (hξ : ‖ξ‖ = 1) :
    Admissible (rotate η ξ f) := by
  have hmaps := mul_mapsTo_disk hξ
  have hconst (a : ℂ) : DifferentiableOn ℂ (fun _ : ℂ => a) disk := differentiableOn_const a
  have hid : DifferentiableOn ℂ (fun z : ℂ => z) disk := differentiableOn_id
  have hd : DifferentiableOn ℂ (ξ * ·) disk := (hconst ξ).mul hid
  refine ⟨(hconst η).mul (hf.1.comp hd hmaps), ?_⟩
  intro z hz
  have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη]; exact one_ne_zero)
  have hval := hf.2 (ξ * z) (hmaps hz)
  exact ⟨mul_ne_zero hη0 hval.1, by simpa only [rotate, norm_mul, hη, one_mul] using hval.2⟩
theorem coeff_rotate {f : ℂ → ℂ} (hf : Admissible f) (n : ℕ) (η : ℂ)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    coeff n (rotate η ξ f) = ξ ^ n * (η * coeff n f) := by
  have ho : IsOpen disk := Metric.isOpen_ball
  have hc : ContDiffOn ℂ n f disk :=
    (hf.1.analyticOnNhd ho).contDiffOn_of_completeSpace
  have hscale := iteratedDerivWithin_comp_const_smul zero_mem_disk ho.uniqueDiffOn hc ξ
    (mul_mapsTo_disk hξ)
  rw [mul_zero, iteratedDerivWithin_of_isOpen ho zero_mem_disk,
    iteratedDerivWithin_of_isOpen ho zero_mem_disk, smul_eq_mul] at hscale
  unfold coeff rotate
  rw [iteratedDeriv_const_mul_field, hscale]
  simp [div_eq_mul_inv, mul_left_comm, mul_comm]
theorem norm_coeff_rotate {f : ℂ → ℂ} (hf : Admissible f) (n : ℕ) {η ξ : ℂ}
    (hη : ‖η‖ = 1) (hξ : ‖ξ‖ = 1) :
    ‖coeff n (rotate η ξ f)‖ = ‖coeff n f‖ := by
  rw [coeff_rotate hf n η hξ]
  simp only [norm_mul, norm_pow, hη, hξ, one_pow, one_mul]
theorem norm_phase {a : ℂ} (ha : a ≠ 0) : ‖(‖a‖ : ℂ) / a‖ = 1 := by
  rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr ha)]
theorem exists_rotation_normalized {f : ℂ → ℂ} (hf : Admissible f) {n : ℕ}
    (hn : 0 < n) (ha : coeff n f ≠ 0) :
    ∃ η ξ : ℂ, ‖η‖ = 1 ∧ ‖ξ‖ = 1 ∧
      rotate η ξ f 0 = (‖f 0‖ : ℂ) ∧
      coeff n (rotate η ξ f) = (‖coeff n f‖ : ℂ) := by
  have h0 := (hf.2 0 zero_mem_disk).1
  let η : ℂ := (‖f 0‖ : ℂ) / f 0
  have hη : ‖η‖ = 1 := norm_phase h0
  have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη]; exact one_ne_zero)
  let b := η * coeff n f
  have hb : b ≠ 0 := mul_ne_zero hη0 ha
  obtain ⟨ξ, hpow⟩ := IsAlgClosed.exists_pow_nat_eq ((‖b‖ : ℂ) / b) hn
  have hξ : ‖ξ‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
    rw [← norm_pow, hpow, norm_phase hb]
  refine ⟨η, ξ, hη, hξ, ?_, ?_⟩
  · simpa only [rotate, mul_zero, η] using div_mul_cancel₀ (‖f 0‖ : ℂ) h0
  · rw [coeff_rotate hf n η hξ]
    change ξ ^ n * b = _
    rw [hpow, div_mul_cancel₀ _ hb]
    simp [b, hη]
theorem isCanonical_of_rotate {n : ℕ} {f : ℂ → ℂ} {η ξ : ℂ}
    (hη : ‖η‖ = 1) (hξ : ‖ξ‖ = 1) (h : IsCanonical n (rotate η ξ f)) :
    IsCanonical n f := by
  obtain ⟨a, b, ha, hb, heq⟩ := h
  have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη]; exact one_ne_zero)
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  have hξinv : ‖ξ⁻¹‖ = 1 := by simp [norm_inv, hξ]
  refine ⟨η⁻¹ * a, b * ξ⁻¹ ^ n, ?_, ?_, ?_⟩
  · simp only [norm_mul, norm_inv, hη, inv_one, ha, one_mul]
  · simp only [norm_mul, norm_pow, hb, hξinv, one_pow, one_mul]
  intro z hz
  have hcomp := heq (mul_mapsTo_disk hξinv hz)
  change η * f (ξ * (ξ⁻¹ * z)) = model n a b (ξ⁻¹ * z) at hcomp
  rw [← mul_assoc, mul_inv_cancel₀ hξ0, one_mul] at hcomp
  calc
    f z = η⁻¹ * (η * f z) := by rw [← mul_assoc, inv_mul_cancel₀ hη0, one_mul]
    _ = model n (η⁻¹ * a) (b * ξ⁻¹ ^ n) z := by
      rw [hcomp]
      simp [model, mul_pow, mul_assoc]
end Krzyz
end Replay_Normalization
section Replay_Reduction
namespace Krzyz
def NormalizedGlobalMaximizer (n : ℕ) (f : ℂ → ℂ) : Prop :=
  GlobalMaximizer n f ∧ f 0 = (‖f 0‖ : ℂ) ∧ coeff n f = (‖coeff n f‖ : ℂ)
theorem globalMaximizer_coeff_pos {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (hf : GlobalMaximizer n f) : 0 < ‖coeff n f‖ := by
  have hmodel : Admissible (model n 1 1) := model_admissible hn (by simp) (by simp)
  have hsharp : ‖coeff n (model n 1 1)‖ = bound := norm_coeff_model hn (by simp) (by simp)
  have hpos : 0 < bound := div_pos (by norm_num) (Real.exp_pos _)
  rw [← hsharp] at hpos
  exact hpos.trans_le (hf.2 _ hmodel)
theorem normalize_globalMaximizer {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (hf : GlobalMaximizer n f) :
    ∃ η ξ : ℂ, ‖η‖ = 1 ∧ ‖ξ‖ = 1 ∧ NormalizedGlobalMaximizer n (rotate η ξ f) := by
  obtain ⟨η, ξ, hη, hξ, hzero, hcoeff⟩ := exists_rotation_normalized hf.1 hn
    (norm_pos_iff.mp (globalMaximizer_coeff_pos hn hf))
  refine ⟨η, ξ, hη, hξ, ⟨admissible_rotate hf.1 hη hξ, ?_⟩, ?_, ?_⟩
  · intro g hg
    rw [norm_coeff_rotate hf.1 n hη hξ]
    exact hf.2 g hg
  · rw [hzero, Complex.norm_of_nonneg (norm_nonneg _)]
  · rw [norm_coeff_rotate hf.1 n hη hξ, hcoeff]
theorem NormalizedGlobalMaximizer.realPartMax {n : ℕ} {f : ℂ → ℂ}
    (hf : NormalizedGlobalMaximizer n f) ⦃g : ℂ → ℂ⦄ (hg : Admissible g) :
    (coeff n g).re ≤ (coeff n f).re := by
  rw [hf.2.2, Complex.ofReal_re]
  exact (Complex.re_le_norm _).trans (hf.1.2 g hg)
theorem conjecture_of_normalized_maximizers
    (rigidity : ∀ (n : ℕ), 0 < n → ∀ f : ℂ → ℂ,
      NormalizedGlobalMaximizer n f → IsCanonical n f) : Conjecture := by
  intro n hn f hf
  obtain ⟨g, hg⟩ := exists_globalMaximizer n hn
  obtain ⟨η, ξ, hη, hξ, hnormalized⟩ := normalize_globalMaximizer hn hg
  have hsharp : ‖coeff n g‖ = bound := by
    rw [← norm_coeff_rotate hg.1 n hη hξ]
    exact norm_coeff_eq_bound_of_isCanonical hn (rigidity n hn _ hnormalized)
  have hupper : ∀ g' : ℂ → ℂ, Admissible g' → ‖coeff n g'‖ ≤ bound := by
    intro g' hg'
    rw [← hsharp]
    exact hg.2 g' hg'
  refine ⟨hupper f hf, ⟨?_, norm_coeff_eq_bound_of_isCanonical hn⟩⟩
  intro heq
  have hmax : GlobalMaximizer n f := by
    refine ⟨hf, ?_⟩
    intro g' hg'
    rw [heq]
    exact hupper g' hg'
  obtain ⟨a, b, ha, hb, hnorm⟩ := normalize_globalMaximizer hn hmax
  exact isCanonical_of_rotate ha hb (rigidity n hn _ hnorm)
end Krzyz
end Replay_Reduction
section Replay_DoubleRoots
namespace Krzyz
open Polynomial
open scoped BigOperators Polynomial Topology
theorem isRoot_and_isRoot_derivative_of_trace {P : ℂ[X]} {u : ℝ → ℂ} {V : ℝ → ℝ}
    {t : ℝ} {u' : ℂ} (n : ℕ) (hu : HasDerivAt u u' t) (hu' : u' ≠ 0)
    (hV : DifferentiableAt ℝ V t) (hVpos : ∀ s, 0 ≤ V s) (hzero : V t = 0)
    (hpolynomial : ∀ s, P.eval (u s) = u s ^ n * (V s : ℂ)) :
    P.IsRoot (u t) ∧ P.derivative.IsRoot (u t) := by
  have hmin : IsLocalMin V t := by
    apply Filter.Eventually.of_forall
    intro s
    calc
      V t = 0 := hzero
      _ ≤ V s := hVpos s
  have hV' : HasDerivAt V 0 t := hmin.deriv_eq_zero ▸ hV.hasDerivAt
  have hVC : HasDerivAt (fun s => (V s : ℂ)) 0 t := by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hV'
  have hprod : HasDerivAt (fun s => u s ^ n * (V s : ℂ)) 0 t := by
    simpa only [hzero, Complex.ofReal_zero, mul_zero, zero_mul, add_zero] using!
      (hu.fun_pow n).fun_mul hVC
  have hleft : HasDerivAt (fun s => P.eval (u s)) 0 t :=
    hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall hpolynomial)
  have hright : HasDerivAt (fun s => P.eval (u s)) (P.derivative.eval (u t) * u') t := by
    simpa [Function.comp_def, smul_eq_mul] using
      (P.hasDerivAt (u t)).complexToReal_fderiv.comp_hasDerivAt t hu
  have hmul := hright.unique hleft
  exact ⟨by simp [IsRoot, hpolynomial t, hzero], (mul_eq_zero.mp hmul).resolve_right hu'⟩
theorem two_le_rootMultiplicity_of_isRoot_derivative {R : Type*} [CommRing R]
    {P : R[X]} (hP : P ≠ 0) {z : R} (hz : P.IsRoot z)
    (hd : P.derivative.IsRoot z) : 2 ≤ P.rootMultiplicity z := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hz
  have hQroot : Q.IsRoot z := by
    rw [hQ, derivative_mul] at hd
    simpa [IsRoot] using hd
  obtain ⟨T, hT⟩ := dvd_iff_isRoot.mpr hQroot
  apply (le_rootMultiplicity_iff hP).mpr
  refine ⟨T, ?_⟩
  rw [hQ, hT, pow_two, mul_assoc]
theorem card_le_of_double_roots {R : Type*} [CommRing R] [IsDomain R]
    {P : R[X]} (hP : P ≠ 0) {n : ℕ} (hdeg : P.natDegree ≤ 2 * n)
    {sites : Finset R} (hsite : ∀ z ∈ sites, P.IsRoot z ∧ P.derivative.IsRoot z) :
    sites.card ≤ n := by
  classical
  have hsubset : sites ⊆ P.roots.toFinset := by
    intro z hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (hsite z hz).1)
  have hbound : 2 * sites.card ≤ 2 * n := calc
    2 * sites.card = ∑ z ∈ sites, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ z ∈ sites, P.roots.count z := Finset.sum_le_sum fun z hz => by
      rw [count_roots]
      exact two_le_rootMultiplicity_of_isRoot_derivative hP (hsite z hz).1 (hsite z hz).2
    _ ≤ ∑ z ∈ P.roots.toFinset, P.roots.count z :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset fun z _ _ => Nat.zero_le _
    _ = P.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ 2 * n := (card_roots' P).trans hdeg
  omega
end Krzyz
end Replay_DoubleRoots
noncomputable section Replay_FirstVariation
namespace Krzyz.FirstVariation
open Complex Filter Metric Set
open scoped Topology
def pointKernel (ξ z : ℂ) : ℂ := (ξ + z) / (ξ - z)
def addPointMass (f : ℂ → ℂ) (ξ : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  f z * Complex.exp (-(t : ℂ) * pointKernel ξ z)
@[simp] theorem addPointMass_zero (f : ℂ → ℂ) (ξ : ℂ) : addPointMass f ξ 0 = f := by
  funext z
  simp [addPointMass]
def V (n : ℕ) (f : ℂ → ℂ) (ξ : ℂ) : ℝ :=
  (coeff n f + 2 * ∑ j ∈ Finset.range n, coeff j f * ξ⁻¹ ^ (n - j)).re
theorem pointKernel_denom_ne {ξ z : ℂ} (hξ : ‖ξ‖ = 1) (hz : z ∈ disk) :
    ξ - z ≠ 0 := by
  intro he
  have hzlt := mem_disk.mp hz
  rw [← sub_eq_zero.mp he, hξ] at hzlt
  exact (lt_irrefl _) hzlt
theorem differentiableOn_pointKernel {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    DifferentiableOn ℂ (pointKernel ξ) disk := by
  intro z hz
  exact (((differentiableAt_const ξ).add differentiableAt_id).div
    ((differentiableAt_const ξ).sub differentiableAt_id)
    (pointKernel_denom_ne hξ hz)).differentiableWithinAt
theorem pointKernel_re_pos {ξ z : ℂ} (hξ : ‖ξ‖ = 1) (hz : z ∈ disk) :
    0 < (pointKernel ξ z).re := by
  have hden : 0 < Complex.normSq (ξ - z) := Complex.normSq_pos.mpr (pointKernel_denom_ne hξ hz)
  have hunit : Complex.normSq ξ = 1 := by rw [Complex.normSq_eq_norm_sq, hξ, one_pow]
  have hsq : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [mem_disk.mp hz, norm_nonneg z]
  have hformula : (pointKernel ξ z).re =
      (Complex.normSq ξ - Complex.normSq z) / Complex.normSq (ξ - z) := by
    rw [pointKernel, Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.normSq_apply]
    ring
  rw [hformula, hunit]
  exact div_pos (sub_pos.mpr hsq) hden
theorem differentiableOn_addPointMass {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) (t : ℝ) : DifferentiableOn ℂ (addPointMass f ξ t) disk :=
  hf.mul (((differentiableOn_const (-(t : ℂ))).mul (differentiableOn_pointKernel hξ)).cexp)
theorem admissible_addPointMass {f : ℂ → ℂ} (hf : Admissible f)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {t : ℝ} (ht : 0 ≤ t) : Admissible (addPointMass f ξ t) := by
  refine ⟨differentiableOn_addPointMass hf.1 hξ t, fun z hz => ⟨?_, ?_⟩⟩
  · exact mul_ne_zero (hf.2 z hz).1 (Complex.exp_ne_zero _)
  · have hexp : ‖Complex.exp (-(t : ℂ) * pointKernel ξ z)‖ ≤ 1 := by
      rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp]
      simpa only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, neg_zero, zero_mul, sub_zero] using
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (pointKernel_re_pos hξ hz).le
    rw [addPointMass, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hexp).trans_lt (hf.2 z hz).2
theorem iteratedDeriv_pointReciprocal (ξ : ℂ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => (ξ - z)⁻¹) 0 = (k.factorial : ℂ) * ξ⁻¹ ^ (k + 1) := by
  rw [iteratedDeriv_comp_const_sub k (fun z : ℂ => z⁻¹) ξ]
  simp only [sub_zero, smul_eq_mul]
  have h := iteratedDerivWithin_one_div (𝕜 := ℂ) (s := Set.univ) k isOpen_univ
    (Set.mem_univ ξ)
  simp only [iteratedDerivWithin_univ, one_div] at h
  rw [h, show (-1 - (k : ℤ)) = -((k + 1 : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, ← inv_pow]
  calc
    _ = ((-1 : ℂ) * -1) ^ k * (k.factorial : ℂ) * ξ⁻¹ ^ (k + 1) := by
      rw [mul_pow]
      ring
    _ = _ := by simp
theorem coeff_pointKernel {ξ : ℂ} (hξ : ‖ξ‖ = 1) (k : ℕ) :
    coeff k (pointKernel ξ) = if k = 0 then 1 else 2 * ξ⁻¹ ^ k := by
  have hξ0 : ξ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hξ
    exact zero_ne_one hξ
  by_cases hk : k = 0
  · subst k
    simp [coeff, pointKernel, hξ0]
  · have he : Set.EqOn (pointKernel ξ) (fun z : ℂ => (2 * ξ) * (ξ - z)⁻¹ - 1) disk := by
      intro z hz
      change (ξ + z) / (ξ - z) = (2 * ξ) * (ξ - z)⁻¹ - 1
      field_simp [pointKernel_denom_ne hξ hz]
      ring
    have hlin : AnalyticAt ℂ (fun z : ℂ => ξ - z) 0 := analyticAt_const.sub analyticAt_id
    have hrec : AnalyticAt ℂ (fun z : ℂ => (ξ - z)⁻¹) 0 := hlin.inv (by simpa using hξ0)
    have hleft : ContDiffAt ℂ k (fun z : ℂ => (2 * ξ) * (ξ - z)⁻¹) 0 :=
      (analyticAt_const.mul hrec).contDiffAt
    have hfact : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [coeff_eq_of_eqOn he, coeff, iteratedDeriv_fun_sub hleft contDiffAt_const,
      iteratedDeriv_const, if_neg hk, sub_zero, iteratedDeriv_const_mul_field,
      iteratedDeriv_pointReciprocal, if_neg hk, pow_succ]
    calc
      _ = (ξ * ξ⁻¹) * (2 * (ξ⁻¹ ^ k)) := by field_simp [hfact]
      _ = _ := by rw [mul_inv_cancel₀ hξ0, one_mul]
theorem coeff_mul_at_zero {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff n (fun z => f z * g z) =
      ∑ j ∈ Finset.range (n + 1), coeff j f * coeff (n - j) g := by
  simp only [coeff]
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.cast_choose ℂ (by simpa using Finset.mem_range.mp hj)]
  have hk (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk]
theorem coeff_mul_pointKernel (n : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    coeff n (fun z => f z * pointKernel ξ z) =
      coeff n f + 2 * ∑ j ∈ Finset.range n, coeff j f * ξ⁻¹ ^ (n - j) := by
  have hfA : AnalyticAt ℂ f 0 := hf.analyticOnNhd isOpen_ball 0 zero_mem_disk
  have hξA : AnalyticAt ℂ (pointKernel ξ) 0 :=
    (differentiableOn_pointKernel hξ).analyticOnNhd isOpen_ball 0 zero_mem_disk
  rw [coeff_mul_at_zero hfA hξA, Finset.sum_range_succ, Nat.sub_self, coeff_pointKernel hξ 0,
    if_pos rfl, mul_one]
  calc
    _ = (∑ j ∈ Finset.range n, (2 : ℂ) * (coeff j f * ξ⁻¹ ^ (n - j))) + coeff n f := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt := Finset.mem_range.mp hj
      rw [coeff_pointKernel hξ, if_neg (by omega : n - j ≠ 0)]
      ring
    _ = _ := by rw [← Finset.mul_sum, add_comm]
theorem hasDerivAt_coeff_addPointMass (n : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    HasDerivAt (fun t => coeff n (addPointMass f ξ t))
      (-coeff n (fun z => f z * pointKernel ξ z)) 0 := by
  let r : ℝ := 1 / 2
  let F := addPointMass f ξ
  let D (t : ℝ) (z : ℂ) := -(F t z * pointKernel ξ z)
  let E := closedBall (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) r
  have hr : 0 < r := by norm_num [r]
  have hc : closedBall (0 : ℂ) r ⊆ disk := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact mem_disk.mpr (hz.trans_lt (by norm_num [r]))
  have hclosure : closure (ball (0 : ℂ) r) ⊆ disk := closure_ball_subset_closedBall.trans hc
  have hzE : MapsTo Prod.snd E disk := fun _ hp => hc (sphere_subset_closedBall hp.2)
  have hkc : ContinuousOn (fun p : ℝ × ℂ => pointKernel ξ p.2) E :=
    (differentiableOn_pointKernel hξ).continuousOn.comp continuous_snd.continuousOn hzE
  have hfc : ContinuousOn (fun p : ℝ × ℂ => f p.2) E :=
    hf.continuousOn.comp continuous_snd.continuousOn hzE
  have htc : Continuous (fun p : ℝ × ℂ => (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hFc : ContinuousOn (Function.uncurry F) E :=
    hfc.mul ((htc.neg.continuousOn.mul hkc).cexp)
  have hDc : ContinuousOn (Function.uncurry D) E := (hFc.mul hkc).neg
  have hdiff : ∀ t ∈ closedBall (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) r,
      HasDerivAt (fun s => F s z) (D t z) t := by
    intro t _ z _
    have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
    have hd := (ht.neg.mul_const (pointKernel ξ z)).cexp.const_mul (f z)
    refine hd.congr_deriv ?_
    change f z * (Complex.exp (-(t : ℂ) * pointKernel ξ z) * (-(1 : ℂ) * pointKernel ξ z)) =
      -(f z * Complex.exp (-(t : ℂ) * pointKernel ξ z) * pointKernel ξ z)
    ring
  have hhol : ∀ᶠ t in 𝓝 (0 : ℝ), DiffContOnCl ℂ (F t) (ball 0 r) :=
    Eventually.of_forall fun t => ((differentiableOn_addPointMass hf hξ t).mono hclosure).diffContOnCl
  have hd := CoefficientProjectionFlow.hasDerivAt_coeff_from_circle hr zero_lt_one n hFc hDc hdiff hhol
  have hDzero : D 0 = (fun z : ℂ => -(f z * pointKernel ξ z)) := by
    funext z
    simp [D, F]
  have hDhol : DiffContOnCl ℂ (fun z : ℂ => -(f z * pointKernel ξ z)) (ball 0 r) :=
    ((hf.mul (differentiableOn_pointKernel hξ)).neg.mono hclosure).diffContOnCl
  rw [hDzero, CoefficientProjectionFlow.extract_eq_coeff hr n hDhol] at hd
  simpa only [F, coeff, iteratedDeriv_fun_neg, neg_div] using hd
theorem hasDerivAt_real_coeff_addPointMass (n : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    HasDerivAt (fun t => (coeff n (addPointMass f ξ t)).re) (-V n f ξ) 0 := by
  simpa only [V, Complex.neg_re, coeff_mul_pointKernel n hf hξ] using
    CoefficientProjectionFlow.hasDerivAt_realPart (hasDerivAt_coeff_addPointMass n hf hξ)
theorem V_nonneg_of_max (n : ℕ) {f : ℂ → ℂ} (hf : Admissible f)
    (hmax : ∀ g, Admissible g → (coeff n g).re ≤ (coeff n f).re)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) : 0 ≤ V n f ξ := by
  have hder := hasDerivAt_real_coeff_addPointMass n hf.1 hξ
  have hlocal : IsMaxOn (fun t => (coeff n (addPointMass f ξ t)).re) (Ici 0) 0 := by
    apply isMaxOn_iff.mpr
    intro t ht
    simpa only [addPointMass_zero] using hmax _ (admissible_addPointMass hf hξ ht)
  have hcone : (1 : ℝ) ∈ posTangentConeAt (Ici 0) (0 : ℝ) := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add, segment_eq_Icc zero_le_one]
    exact fun _ h => h.1
  have hle := hlocal.localize.hasFDerivWithinAt_nonpos hder.hasFDerivAt.hasFDerivWithinAt hcone
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, neg_nonpos] using hle
theorem V_eq_zero_of_admissible_near (n : ℕ) {f : ℂ → ℂ} (hf : Admissible f)
    (hmax : ∀ g, Admissible g → (coeff n g).re ≤ (coeff n f).re)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) (hnear : ∀ᶠ t in 𝓝 (0 : ℝ), Admissible (addPointMass f ξ t)) :
    V n f ξ = 0 := by
  have hlocal : IsLocalMax (fun t => (coeff n (addPointMass f ξ t)).re) 0 := by
    filter_upwards [hnear] with t ht
    simpa only [addPointMass_zero] using hmax _ ht
  have hder := hasDerivAt_real_coeff_addPointMass n hf.1 hξ
  exact neg_eq_zero.mp (hder.deriv.symm.trans hlocal.deriv_eq_zero)
theorem V_eq_zero_at_occupied_site (n : ℕ) {ι : Type*} [Fintype ι] (p : AtomMotion.Shape ι)
    (hp : ∀ j, 0 < p.2 j)
    (hmax : ∀ g, Admissible g → (coeff n g).re ≤ (coeff n (AtomMotion.diskFunction p)).re)
    (i : ι) : V n (AtomMotion.diskFunction p) (AtomMotion.site (p.1 i)) = 0 := by
  classical
  letI : Nonempty ι := ⟨i⟩
  let ξ := AtomMotion.site (p.1 i)
  let q (t : ℝ) : AtomMotion.Shape ι :=
    (p.1, fun j => p.2 j + if j = i then t else 0)
  have hexp (t : ℝ) (z : ℂ) :
      AtomMotion.exponent (q t) z = AtomMotion.exponent p z + (t : ℂ) * pointKernel ξ z := by
    have hi : ∑ j, ((if j = i then t else 0 : ℝ) : ℂ) * AtomMotion.kernel (p.1 j) z =
        (t : ℂ) * pointKernel ξ z := by
      rw [Finset.sum_eq_single i]
      · simp [ξ, pointKernel, AtomMotion.kernel]
      · intro j _ hj
        simp [hj]
      · simp
    simp only [AtomMotion.exponent, q, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, hi]
  have hshift (t : ℝ) : addPointMass (AtomMotion.diskFunction p) ξ t = AtomMotion.diskFunction (q t) := by
    funext z
    simp only [addPointMass, AtomMotion.diskFunction, hexp, neg_add, Complex.exp_add, neg_mul]
  apply V_eq_zero_of_admissible_near n (AtomMotion.admissible_diskFunction hp) hmax
    (AtomMotion.norm_site _)
  filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr (hp i))] with t ht
  rw [hshift t]
  apply AtomMotion.admissible_diskFunction
  intro j
  by_cases hj : j = i
  · subst j
    have ht' : -(p.2 i) < t := ht
    have hpos : 0 < p.2 i + t := by linarith
    simpa [q] using hpos
  · simpa [q, hj] using hp j
end Krzyz.FirstVariation
end Replay_FirstVariation
noncomputable section Replay_CirclePolynomial
namespace Krzyz
open scoped BigOperators ComplexConjugate Polynomial
open Polynomial
def circlePolynomial (n : ℕ) (f : ℂ → ℂ) : ℂ[X] :=
  monomial n ((coeff n f).re : ℂ) +
    ∑ j ∈ Finset.range n,
      (monomial j (coeff j f) + monomial (2 * n - j) (conj (coeff j f)))
theorem natDegree_circlePolynomial_le (n : ℕ) (f : ℂ → ℂ) :
    (circlePolynomial n f).natDegree ≤ 2 * n := by
  unfold circlePolynomial
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_monomial_le _).trans (by omega)
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    have hj' := Finset.mem_range.mp hj
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_monomial_le _).trans (by omega)
    · exact (natDegree_monomial_le _).trans (Nat.sub_le _ _)
theorem coeff_zero_circlePolynomial {n : ℕ} (hn : 0 < n) (f : ℂ → ℂ) :
    (circlePolynomial n f).coeff 0 = coeff 0 f := by
  unfold circlePolynomial
  rw [coeff_add, coeff_monomial_of_ne _ hn.ne, zero_add, finsetSum_coeff]
  rw [Finset.sum_eq_single 0]
  · rw [coeff_add, coeff_monomial_same, coeff_monomial_of_ne _ (by omega), add_zero]
  · intro j hj hj0
    have hj' := Finset.mem_range.mp hj
    rw [coeff_add, coeff_monomial_of_ne _ hj0.symm, coeff_monomial_of_ne _ (by omega), add_zero]
  · exact fun h0 => (h0 (Finset.mem_range.mpr hn)).elim
theorem circlePolynomial_ne_zero {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (hf : Admissible f) : circlePolynomial n f ≠ 0 := by
  intro h
  have heq := coeff_zero_circlePolynomial hn f
  rw [h, coeff_zero] at heq
  have hzero : f 0 = 0 := by simpa [Krzyz.coeff] using heq.symm
  exact (hf.2 0 zero_mem_disk).1 hzero
theorem clear_inverse_power {z : ℂ} (hz : z ≠ 0) {j n : ℕ} (hj : j ≤ n) :
    z ^ n * z⁻¹ ^ (n - j) = z ^ j := by
  calc
    z ^ n * z⁻¹ ^ (n - j) = (z ^ j * z ^ (n - j)) * z⁻¹ ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    _ = z ^ j := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
theorem eval_circlePolynomial (n : ℕ) (f : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    (circlePolynomial n f).eval z = z ^ n * (FirstVariation.V n f z : ℂ) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  let L := ∑ j ∈ Finset.range n, coeff j f * z⁻¹ ^ (n - j)
  have hconj : conj z⁻¹ = z := by rw [map_inv₀, ← Complex.inv_eq_conj hz, inv_inv]
  have hreal : (((2 : ℂ) * L).re : ℂ) = L + conj L := by
    rw [Complex.re_eq_add_conj, map_mul, map_ofNat]
    ring
  have hV : (FirstVariation.V n f z : ℂ) = ((coeff n f).re : ℂ) + L + conj L := by
    change ((coeff n f + 2 * L).re : ℂ) = _
    rw [Complex.add_re, Complex.ofReal_add, hreal]
    ring
  have hleft : z ^ n * L = ∑ j ∈ Finset.range n, coeff j f * z ^ j := by
    simp only [L, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_left_comm, clear_inverse_power hz0 (Finset.mem_range.mp hj).le]
  have hright : z ^ n * conj L =
      ∑ j ∈ Finset.range n, conj (coeff j f) * z ^ (2 * n - j) := by
    simp only [L, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [map_mul, map_pow, hconj, mul_left_comm, ← pow_add,
      show n + (n - j) = 2 * n - j by omega]
  rw [hV, mul_add, mul_add, hleft, hright]
  simp only [circlePolynomial, eval_add, eval_finsetSum, eval_monomial, Finset.sum_add_distrib]
  ring
theorem circlePolynomial_double_root_of_variation_zero (n : ℕ) {f : ℂ → ℂ}
    (hf : Admissible f) (hmax : ∀ g, Admissible g → (coeff n g).re ≤ (coeff n f).re)
    {z : ℂ} (hz : ‖z‖ = 1) (hV : FirstVariation.V n f z = 0) :
    (circlePolynomial n f).IsRoot z ∧ (circlePolynomial n f).derivative.IsRoot z := by
  let t := z.arg
  have hzparam : AtomMotion.site t = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h
    exact h
  have hsite : HasDerivAt AtomMotion.site (AtomMotion.site t * Complex.I) t := by
    have h : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
        (Complex.ofRealCLM.hasDerivAt (x := t))
    simpa only [AtomMotion.site, one_mul] using! (h.mul_const Complex.I).cexp
  have hne : AtomMotion.site t ≠ 0 := Complex.exp_ne_zero _
  have hsum : DifferentiableAt ℝ
      (fun s => ∑ j ∈ Finset.range n, coeff j f * (AtomMotion.site s)⁻¹ ^ (n - j)) t :=
    DifferentiableAt.fun_sum fun j _ =>
      (differentiableAt_const _).mul ((hsite.differentiableAt.inv hne).pow _)
  have hd : DifferentiableAt ℝ (fun s => FirstVariation.V n f (AtomMotion.site s)) t :=
    Complex.reCLM.differentiableAt.comp t
      ((differentiableAt_const _).add ((differentiableAt_const _).mul hsum))
  have hnonneg (s : ℝ) : 0 ≤ FirstVariation.V n f (AtomMotion.site s) :=
    FirstVariation.V_nonneg_of_max n hf hmax (AtomMotion.norm_site s)
  have hzero : FirstVariation.V n f (AtomMotion.site t) = 0 := by
    rw [hzparam]
    exact hV
  have hroot := isRoot_and_isRoot_derivative_of_trace n hsite
    (mul_ne_zero hne Complex.I_ne_zero) hd hnonneg hzero
    (fun s => eval_circlePolynomial n f (AtomMotion.norm_site s))
  simpa only [hzparam] using hroot
theorem exists_finite_variation_zeros {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ}
    (hf : Admissible f) (hmax : ∀ g, Admissible g → (coeff n g).re ≤ (coeff n f).re) :
    ∃ sites : Finset ℂ, sites.card ≤ n ∧
      ∀ z : ℂ, z ∈ sites ↔ ‖z‖ = 1 ∧ FirstVariation.V n f z = 0 := by
  classical
  let sites := (circlePolynomial n f).roots.toFinset.filter
    (fun z => ‖z‖ = 1 ∧ FirstVariation.V n f z = 0)
  have hP := circlePolynomial_ne_zero hn hf
  have hs (z : ℂ) : z ∈ sites ↔ ‖z‖ = 1 ∧ FirstVariation.V n f z = 0 := by
    simp only [sites, Finset.mem_filter]
    constructor
    · exact And.right
    · rintro ⟨hz, hzero⟩
      have hroot := (circlePolynomial_double_root_of_variation_zero n hf hmax hz hzero).1
      exact ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hroot), hz, hzero⟩
  refine ⟨sites, card_le_of_double_roots hP (natDegree_circlePolynomial_le n f) ?_, hs⟩
  intro z hz
  obtain ⟨hunit, hzero⟩ := (hs z).mp hz
  exact circlePolynomial_double_root_of_variation_zero n hf hmax hunit hzero
end Krzyz
end Replay_CirclePolynomial
noncomputable section Replay_StationaryPhasePolynomial
namespace Krzyz.StationaryPhasePolynomial
open Complex Polynomial AtomMotion ContourAtomMotion ContourReflection
open AtomicReflectedEvolution FourierDefectMotion SpatialCoefficientSplit
open scoped Polynomial ComplexConjugate BigOperators
variable {ι : Type*} [Fintype ι]
def variation (n : ℕ) (p : Shape ι) (w : ℂ) : ℂ :=
  ((coeff n (diskFunction p)).re : ℂ) + lowerPart n (diskFunction p) w +
    sharp (lowerPart n (diskFunction p)) w
theorem clear_power (n j : ℕ) (hj : j ≤ n) {w : ℂ} (hw : w ≠ 0) :
    w ^ n * w⁻¹ ^ (n - j) = w ^ j := by
  calc
    w ^ n * w⁻¹ ^ (n - j) = (w ^ j * w ^ (n - j)) * w⁻¹ ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    _ = w ^ j := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hw, one_pow, mul_one]
theorem sharp_lowerPart_eq_sum (n : ℕ) (f : ℂ → ℂ) (w : ℂ) :
    sharp (lowerPart n f) w = ∑ j ∈ Finset.range n, conj (coeff j f) * w ^ (n - j) := by
  simp only [sharp, lowerPart, ContourReflection.reflect, inv_inv, map_sum,
    map_mul, map_pow, Complex.conj_conj]
theorem analyticAt_variation (n : ℕ) (p : Shape ι) {w : ℂ} (hw : w ≠ 0) :
    AnalyticAt ℂ (variation n p) w := by
  let f := diskFunction p
  have hL : AnalyticAt ℂ (lowerPart n f) w := by
    unfold lowerPart
    apply Finset.analyticAt_fun_sum
    intro j _
    exact analyticAt_const.mul ((analyticAt_id.inv hw).pow _)
  have hs : sharp (lowerPart n f) =
      fun z => ∑ j ∈ Finset.range n, conj (coeff j f) * z ^ (n - j) :=
    funext (sharp_lowerPart_eq_sum n f)
  have hS : AnalyticAt ℂ (sharp (lowerPart n f)) w := by
    rw [hs]
    apply Finset.analyticAt_fun_sum
    intro j _
    exact analyticAt_const.mul (analyticAt_id.pow _)
  exact (analyticAt_const.add hL).add hS
theorem reflected_variation (n : ℕ) (p : Shape ι) (w : ℂ) :
    conj (variation n p (reflect w)) = variation n p w := by
  unfold variation
  simp only [map_add, Complex.conj_ofReal, sharp, reflect_reflect, Complex.conj_conj]
  ring
theorem scaled_variation_eq_polynomial (n : ℕ) (p : Shape ι) {w : ℂ} (hw : w ≠ 0) :
    w ^ n * variation n p w = (circlePolynomial n (diskFunction p)).eval w := by
  let f := diskFunction p
  have hl : w ^ n * lowerPart n f w = ∑ j ∈ Finset.range n, coeff j f * w ^ j := by
    rw [lowerPart, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_left_comm, clear_power n j (Finset.mem_range.mp hj).le hw]
  have hr : w ^ n * sharp (lowerPart n f) w =
      ∑ j ∈ Finset.range n, conj (coeff j f) * w ^ (2 * n - j) := by
    rw [sharp_lowerPart_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hlt := Finset.mem_range.mp hj
    rw [mul_left_comm, ← pow_add, show n + (n - j) = 2 * n - j by omega]
  change w ^ n * (((coeff n f).re : ℂ) + lowerPart n f w + sharp (lowerPart n f) w) = _
  rw [mul_add, mul_add, hl, hr]
  simp only [circlePolynomial, eval_add, eval_finsetSum, eval_monomial, Finset.sum_add_distrib]
  ring
omit [Fintype ι] in
theorem square_dvd_of_double_root {P : ℂ[X]} {a : ℂ}
    (hP : P.IsRoot a) (hP' : P.derivative.IsRoot a) :
    (X - C a) ^ 2 ∣ P := by
  obtain ⟨B, hB⟩ := dvd_iff_isRoot.mpr hP
  have hD : B.IsRoot a := by
    rw [hB, derivative_mul] at hP'
    simpa [IsRoot] using hP'
  obtain ⟨D, hD⟩ := dvd_iff_isRoot.mpr hD
  refine ⟨D, ?_⟩
  rw [hB, hD, pow_two, mul_assoc]
theorem variation_polynomial_square_dvd (n : ℕ) (p : Shape ι)
    (hMass : ∀ i, 0 < p.2 i)
    (hMax : ∀ g : ℂ → ℂ, Admissible g → (coeff n g).re ≤ (coeff n (diskFunction p)).re)
    (i : ι) :
    (X - C (site (p.1 i))) ^ 2 ∣ circlePolynomial n (diskFunction p) := by
  letI : Nonempty ι := ⟨i⟩
  have hroot := circlePolynomial_double_root_of_variation_zero n
    (admissible_diskFunction hMass) hMax (norm_site (p.1 i))
    (FirstVariation.V_eq_zero_at_occupied_site n p hMass hMax i)
  exact square_dvd_of_double_root hroot.1 hroot.2
theorem exists_polynomial_scaled_stationary_product (n : ℕ) (p : Shape ι)
    (hMass : ∀ i, 0 < p.2 i)
    (hMax : ∀ g : ℂ → ℂ, Admissible g → (coeff n g).re ≤ (coeff n (diskFunction p)).re) :
    ∃ Q : ℂ[X], ∀ w : ℂ, w ≠ 0 → (∀ i, site (p.1 i) ≠ w) →
      Q.eval w = w ^ n * (phaseDeriv n p w * variation n p w) := by
  classical
  let a (i : ι) := site (p.1 i)
  let P := circlePolynomial n (diskFunction p)
  have hdiv (i : ι) : (X - C (a i)) ^ 2 ∣ P := variation_polynomial_square_dvd n p hMass hMax i
  choose B hB using hdiv
  let massFactor (i : ι) : ℂ := 2 * (p.2 i : ℂ) * a i
  let Q := P + (X * C ((n : ℂ)⁻¹)) * ∑ i, C (massFactor i) * B i
  refine ⟨Q, ?_⟩
  intro w hw ha
  have hquot (i : ι) : (B i).eval w = P.eval w / (a i - w) ^ 2 := by
    apply (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr (ha i)))).2
    have hev := congrArg (Polynomial.eval w) (hB i)
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hev
    rw [hev]
    ring
  have hterm (i : ι) : massFactor i * (B i).eval w =
      massFactor i / (a i - w) ^ 2 * P.eval w := by
    rw [hquot]
    ring
  have hsum : (∑ i, massFactor i * (B i).eval w) =
      (∑ i, massFactor i / (a i - w) ^ 2) * P.eval w := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  unfold Q
  simp only [eval_add, eval_mul, eval_X, eval_C, eval_finsetSum]
  rw [hsum]
  change _ = w ^ n * ((1 + (w / (n : ℂ)) * (∑ i, massFactor i / (a i - w) ^ 2)) * variation n p w)
  rw [← scaled_variation_eq_polynomial n p hw]
  simp only [div_eq_mul_inv]
  ring
theorem exists_polynomial_scaled_lowerSpatial (n : ℕ) (p : Shape ι) :
    ∃ R : ℂ[X], ∀ w : ℂ, w ≠ 0 →
      R.eval w = w ^ n * PhysicalYForcing.lowerSpatial n p w := by
  let c := PhysicalObjectiveJets.mode n p
  let R : ℂ[X] := C I⁻¹ * ∑ j ∈ Finset.range n,
    (monomial (2 * n - j) (conj (c j)) - monomial j (c j))
  refine ⟨R, ?_⟩
  intro w hw
  have hl : w ^ n * PhysicalObjectiveJets.lowerMultiplier n p w =
      ∑ j ∈ Finset.range n, c j * w ^ j := by
    rw [PhysicalObjectiveJets.lower_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_left_comm, clear_power n j (Finset.mem_range.mp hj).le hw]
  have hr : w ^ n * conj (PhysicalObjectiveJets.lowerMultiplier n p (reflect w)) =
      ∑ j ∈ Finset.range n, conj (c j) * w ^ (2 * n - j) := by
    rw [PhysicalObjectiveJets.reflected_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hlt := Finset.mem_range.mp hj
    rw [mul_left_comm, ← pow_add, show n + (n - j) = 2 * n - j by omega]
  unfold R PhysicalYForcing.lowerSpatial Yspatial sharp
  simp only [eval_mul, eval_C, eval_finsetSum, eval_sub, eval_monomial, Finset.sum_sub_distrib]
  rw [← hl, ← hr]
  ring
end Krzyz.StationaryPhasePolynomial
end Replay_StationaryPhasePolynomial
noncomputable section Replay_StationaryPhase
namespace Krzyz.StationaryPhase
open Complex Metric Set Filter Polynomial
open AtomMotion ContourAtomMotion ContourReflection AtomicReflectedEvolution
open SpatialCoefficientSplit FourierDefectMotion PhysicalObjectiveJets PhysicalYForcing
open StationaryPhasePolynomial
open scoped Topology Polynomial ComplexConjugate BigOperators
variable {ι : Type*} [Fintype ι]
omit [Fintype ι] in
theorem mul_inv_power {w : ℂ} (hw : w ≠ 0) {j n : ℕ} (hj : j ≤ n) :
    w ^ n * w⁻¹ ^ (n - j) = w ^ j := by
  calc
    w ^ n * w⁻¹ ^ (n - j) = (w ^ j * w ^ (n - j)) * w⁻¹ ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    _ = w ^ j := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hw, one_pow, mul_one]
theorem actual_phase_mul_state
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι) {w : ℂ} (hw : w ∈ disk) (hw0 : w ≠ 0) :
    phaseDeriv n p w * state n (diskFunction p) w =
      I * spatialDeriv (I / (2 * (n : ℂ))) n (diskFunction p) w := by
  let S := spatialDeriv (I / (2 * (n : ℂ))) n (diskFunction p) w
  let d := phaseDeriv n p w
  let f := diskFunction p w
  have h : I * d * f = -(w ^ n) * S :=
    ActualCoefficientVariation.phase_response_eq_angular p hn hw hw0
  have hi : (-I) * I = 1 := by
    rw [neg_mul, ← pow_two, Complex.I_sq, neg_neg]
  have he : d * f = (I * S) * w ^ n := calc
    _ = ((-I) * I) * (d * f) := by rw [hi, one_mul]
    _ = (-I) * (I * d * f) := by ring
    _ = _ := by rw [h]; ring
  change d * (f / w ^ n) = I * S
  rw [← mul_div_assoc, he, mul_div_cancel_right₀ _ (pow_ne_zero _ hw0)]
theorem state_taylor_at_origin (n : ℕ) (p : Shape ι)
    (hf : Admissible (diskFunction p)) :
    ∃ T : ℂ → ℂ, AnalyticAt ℂ T 0 ∧
      ∀ w : ℂ, w ≠ 0 →
        state n (diskFunction p) w =
          lowerPart n (diskFunction p) w + coeff n (diskFunction p) + w * T w := by
  let f := diskFunction p
  have ha : AnalyticAt ℂ f 0 := (hf.1.analyticOnNhd isOpen_ball) 0 zero_mem_disk
  obtain ⟨T, hT, hTaylor⟩ := ha.exists_eq_sum_add_pow_mul (n + 1)
  have he (w : ℂ) :
      f w = (∑ j ∈ Finset.range (n + 1), coeff j f * w ^ j) + w ^ (n + 1) * T w := by
    simpa only [coeff, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hTaylor w
  refine ⟨T, hT, fun w hw => ?_⟩
  have hl : w ^ n * lowerPart n f w = ∑ j ∈ Finset.range n, coeff j f * w ^ j := by
    rw [lowerPart, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_left_comm, mul_inv_power hw (Finset.mem_range.mp hj).le]
  change f w / w ^ n = lowerPart n f w + coeff n f + w * T w
  apply (div_eq_iff (pow_ne_zero _ hw)).2
  rw [he, Finset.sum_range_succ, ← hl, pow_succ]
  ring
omit [Fintype ι] in
theorem analyticAt_sharp_lowerPart (n : ℕ) (f : ℂ → ℂ) :
    AnalyticAt ℂ (sharp (lowerPart n f)) 0 ∧ sharp (lowerPart n f) 0 = 0 := by
  have he : sharp (lowerPart n f) = fun w => ∑ j ∈ Finset.range n, conj (coeff j f) * w ^ (n - j) :=
    funext (sharp_lowerPart_eq_sum n f)
  rw [he]
  refine ⟨?_, ?_⟩
  · apply Finset.analyticAt_fun_sum
    intro j _
    exact analyticAt_const.mul (analyticAt_id.pow _)
  · apply Finset.sum_eq_zero
    intro j hj
    exact mul_eq_zero_of_right _ (zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hj)).ne')
theorem analyticAt_sharp_multiplier (n : ℕ) (p : Shape ι) :
    AnalyticAt ℂ (sharp (lowerMultiplier n p)) 0 ∧ sharp (lowerMultiplier n p) 0 = 0 := by
  have he : sharp (lowerMultiplier n p) = fun w => ∑ j ∈ Finset.range n, conj (mode n p j) * w ^ (n - j) :=
    funext (reflected_eq_sum n p)
  rw [he]
  refine ⟨?_, ?_⟩
  · apply Finset.analyticAt_fun_sum
    intro j _
    exact analyticAt_const.mul (analyticAt_id.pow _)
  · apply Finset.sum_eq_zero
    intro j hj
    exact mul_eq_zero_of_right _ (zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hj)).ne')
theorem exists_origin_tail (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hf : Admissible (diskFunction p))
    (hreal : ((coeff n (diskFunction p)).re : ℂ) = coeff n (diskFunction p)) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = 0 ∧
      ∀ w ∈ disk, w ≠ 0 →
        phaseDeriv n p w * variation n p w - lowerSpatial n p w = H w := by
  let f := diskFunction p
  let L := lowerPart n f
  let M := lowerMultiplier n p
  let d := phaseDeriv n p
  obtain ⟨T, hT, hState⟩ := state_taylor_at_origin n p hf
  obtain ⟨g, hg, hg0, hSplit⟩ :=
    spatial_split (κ := I / (2 * (n : ℂ))) (n := n) hf.1
  obtain ⟨hL, hL0⟩ := analyticAt_sharp_lowerPart n f
  obtain ⟨hM, hM0⟩ := analyticAt_sharp_multiplier n p
  have hd : AnalyticAt ℂ d 0 :=
    MixedContourPhaseZeros.analyticAt_phaseDeriv_off_atoms n p (fun _ => Complex.exp_ne_zero _)
  let H : ℂ → ℂ := fun w => d w * (sharp L w - w * T w) + I * (g w + sharp M w)
  refine ⟨H, ?_, ?_, ?_⟩
  · exact (hd.mul (hL.sub (analyticAt_id.mul hT))).add (analyticAt_const.mul ((hg 0 zero_mem_disk).add hM))
  · change d 0 * (sharp (lowerPart n f) 0 - 0 * T 0) + I * (g 0 + sharp (lowerMultiplier n p) 0) = 0
    simp only [hL0, hM0, hg0, zero_mul, sub_zero, mul_zero, add_zero]
  · intro w hw hw0
    have hD := actual_phase_mul_state n hn p hw hw0
    have hS : spatialDeriv (I / (2 * (n : ℂ))) n f w = M w + g w :=
      hSplit w hw hw0
    change d w * state n f w = _ at hD
    rw [hS, hState w hw0] at hD
    change d w * (((coeff n f).re : ℂ) + L w + sharp L w) -
      (sharp M w - M w) / I = H w
    rw [hreal]
    have hJ : (sharp M w - M w) / I = I * (M w - sharp M w) := by
      apply (div_eq_iff Complex.I_ne_zero).2
      rw [mul_comm (I : ℂ), mul_assoc, ← pow_two, Complex.I_sq]
      ring
    rw [hJ]
    unfold H
    linear_combination hD
omit [Fintype ι] in
theorem off_atoms_of_norm_ne_one (p : Shape ι) {w : ℂ}
    (hw : ‖w‖ ≠ 1) : ∀ i, site (p.1 i) ≠ w := by
  intro i he
  exact hw (by rw [← he, norm_site])
theorem reflected_defect (n : ℕ) (p : Shape ι) {w : ℂ}
    (hw : w ≠ 0) (ha : ∀ i, site (p.1 i) ≠ w) :
    conj (phaseDeriv n p (reflect w) * variation n p (reflect w) -
      lowerSpatial n p (reflect w)) =
      phaseDeriv n p w * variation n p w - lowerSpatial n p w := by
  have hJ : conj (lowerSpatial n p (reflect w)) = lowerSpatial n p w :=
    congrFun (sharp_lowerSpatial n p) w
  rw [map_sub, map_mul, phaseDeriv_reflect n p hw ha, Complex.conj_conj,
    reflected_variation, hJ]
theorem phase_mul_variation_eq_lowerSpatial (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hf : Admissible (diskFunction p)) (hMass : ∀ i, 0 < p.2 i)
    (hMax : ∀ g, Admissible g → (coeff n g).re ≤ (coeff n (diskFunction p)).re)
    (hReal : ((coeff n (diskFunction p)).re : ℂ) = coeff n (diskFunction p))
    {w : ℂ} (hw : w ≠ 0) (ha : ∀ i, site (p.1 i) ≠ w) :
    phaseDeriv n p w * variation n p w = lowerSpatial n p w := by
  obtain ⟨Q, hQ⟩ := exists_polynomial_scaled_stationary_product n p hMass hMax
  obtain ⟨J, hJ⟩ := exists_polynomial_scaled_lowerSpatial n p
  obtain ⟨H, hH, hH0, hNear⟩ := exists_origin_tail n hn p hf hReal
  let F (z : ℂ) : ℂ := if z = 0 then 0 else (Q - J).eval z / z ^ n
  have hF0 : F 0 = 0 := by simp [F]
  have hF (z : ℂ) (hz : z ≠ 0) (hza : ∀ i, site (p.1 i) ≠ z) :
      F z = phaseDeriv n p z * variation n p z - lowerSpatial n p z := by
    unfold F
    rw [if_neg hz, eval_sub, hQ z hz hza, hJ z hz, ← mul_sub, mul_comm (z ^ n),
      mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]
  have hdisk : disk ∈ 𝓝 (0 : ℂ) := Metric.isOpen_ball.mem_nhds zero_mem_disk
  have hFH : F =ᶠ[𝓝 (0 : ℂ)] H := by
    filter_upwards [hdisk] with z hz
    by_cases h0 : z = 0
    · rw [h0, hF0, hH0]
    · have hzn : ‖z‖ ≠ 1 := (mem_disk.mp hz).ne
      exact (hF z h0 (off_atoms_of_norm_ne_one p hzn)).trans (hNear z hz h0)
  have hDiff : Differentiable ℂ F := by
    intro z
    by_cases h0 : z = 0
    · rw [h0]
      exact hH.differentiableAt.congr_of_eventuallyEq hFH
    · have hlocal : F =ᶠ[𝓝 z] (fun y => (Q - J).eval y / y ^ n) := by
        filter_upwards [eventually_ne_nhds h0] with y hy
        simp only [F, if_neg hy]
      exact (((Q - J).hasDerivAt z).differentiableAt.div (differentiableAt_id.pow n)
        (pow_ne_zero _ h0)).congr_of_eventuallyEq hlocal
  have hCompact := (isCompact_closedBall (0 : ℂ) (1 : ℝ)).image hDiff.continuous
  obtain ⟨M, hM⟩ := hCompact.isBounded.exists_norm_le
  have hb : Bornology.IsBounded (Set.range F) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨M, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases h : z ∈ closedBall (0 : ℂ) 1
    · exact hM _ ⟨z, h, rfl⟩
    · have hz : 1 < ‖z‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using h
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hz).ne'
      have hr0 : reflect z ≠ 0 := by simp [ContourReflection.reflect, hz0]
      have hr : ‖reflect z‖ < 1 := by
        rwa [show ‖reflect z‖ = ‖z‖⁻¹ by simp [ContourReflection.reflect], inv_lt_one₀ (zero_lt_one.trans hz)]
      have hrc : reflect z ∈ closedBall (0 : ℂ) 1 := mem_closedBall.mpr (by rw [dist_zero_right]; exact hr.le)
      have he : conj (F (reflect z)) = F z := by
        rw [hF (reflect z) hr0 (off_atoms_of_norm_ne_one p hr.ne),
          hF z hz0 (off_atoms_of_norm_ne_one p hz.ne')]
        exact reflected_defect n p hz0 (off_atoms_of_norm_ne_one p hz.ne')
      rw [← he, norm_conj]
      exact hM _ ⟨reflect z, hrc, rfl⟩
  have hz : F w = 0 := (hDiff.apply_eq_apply_of_bounded hb w 0).trans hF0
  exact sub_eq_zero.mp ((hF w hw ha).symm.trans hz)
end Krzyz.StationaryPhase
end Replay_StationaryPhase
noncomputable section Replay_StationaryPhaseFlow
namespace Krzyz.StationaryPhaseFlow
open Complex Filter Metric Set
open AtomMotion ContourAtomMotion ContourReflection FourierDefectMotion
open MovingQuotientJets PhysicalCubic PhysicalYForcing PhysicalYFourier
open PhysicalFourierMixed PhysicalInteriorPhase PhysicalStationaryY PhysicalPhaseComparator
open SpatialCoefficientSplit AtomicQuotientJets StationaryPhasePolynomial
open scoped ComplexConjugate ContDiff Topology BigOperators
variable {ι : Type*} [Fintype ι]
theorem analyticAt_variation (n : ℕ) (p : Shape ι) {w : ℂ} (hw : w ≠ 0) :
    AnalyticAt ℂ (variation n p) w := StationaryPhasePolynomial.analyticAt_variation n p hw
theorem differentiableAt_variation_time (P : PairedPath ι Unit) {t : ℝ}
    (ht : t ∈ P.T) (w : ℂ) :
    DifferentiableAt ℝ (fun s => variation P.n (P.α s) w) t := by
  have hα := P.smooth.contDiffAt (P.timeOpen.mem_nhds ht)
  have hc (j : ℕ) : DifferentiableAt ℝ (fun s => coeff j (diskFunction (P.α s))) t :=
    ((AtomicCoefficientSmooth.contDiff_coeff_diskFunction j).contDiffAt.comp t hα).differentiableAt (by simp)
  have hL (z : ℂ) : DifferentiableAt ℝ (fun s => lowerPart P.n (diskFunction (P.α s)) z) t := by
    unfold lowerPart
    exact DifferentiableAt.fun_sum fun j _ => (hc j).mul_const _
  have hS : DifferentiableAt ℝ
      (fun s => conj (lowerPart P.n (diskFunction (P.α s)) (reflect w))) t :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp t (hL _)
  have hA : DifferentiableAt ℝ (fun s => ((coeff P.n (diskFunction (P.α s))).re : ℂ)) t :=
    Complex.ofRealCLM.differentiableAt.comp t (Complex.reCLM.differentiableAt.comp t (hc P.n))
  exact (hA.add (hL w)).add hS
theorem hasDerivAt_Y_of_stationary_slice (P : PairedPath ι Unit)
    {t : ℝ} (ht : t ∈ P.T)
    (hRef : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      reflect z ∉ closedBall (P.C ()).center (P.C ()).radius)
    (hAtom : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      ∀ i, site ((P.α t).1 i) ≠ z)
    (hSt : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      phaseDeriv P.n (P.α t) z * variation P.n (P.α t) z = lowerSpatial P.n (P.α t) z)
    {w : ℂ} (hin : w ∈ ball (P.C ()).center (P.C ()).radius) :
    HasDerivAt (fun s => Y (fun x => lowerPart P.n (diskFunction (P.α x))) s w)
      (-physicalMark P.C P.G P.n (P.α t) w * variation P.n (P.α t) w + scalarCorrection P t) t := by
  let V := variation P.n (P.α t)
  have hcl := ball_subset_closedBall hin
  have hzero : w ≠ 0 := fun h => P.omitZero () (h ▸ hcl)
  have hwa (k : Unit) (z : sphere (P.C k).center (P.C k).radius) : w ≠ (z : ℂ) := by
    cases k
    exact fun he => (ne_of_lt hin) (he ▸ z.property)
  have hwr (k : Unit) : reflect w ∉ closedBall (P.C k).center (P.C k).radius := by
    cases k
    exact hRef w hcl
  have hwra (k : Unit) (z : sphere (P.C k).center (P.C k).radius) : reflect w ≠ (z : ℂ) :=
    fun he => hwr k (he ▸ sphere_subset_closedBall z.property)
  have hother (k : Unit) (hk : k ≠ ()) : w ∉ closedBall (P.C k).center (P.C k).radius := by
    cases k
    exact (hk rfl).elim
  have hα := P.smooth.contDiffAt (P.timeOpen.mem_nhds ht)
  have hs : ∀ᶠ x in 𝓝 t, Safe P.C P.n (P.α x) :=
    Filter.mem_of_superset (P.timeOpen.mem_nhds ht) (fun x hx => P.safe x hx)
  have hV (k : Unit) (z : sphere (P.C k).center (P.C k).radius) :
      V z = iteratedDeriv 0 (fun x => lowerSpatial P.n (P.α x) z /
        phaseDeriv P.n (P.α x) z) t := by
    cases k
    rw [iteratedDeriv_zero, ← hSt z (sphere_subset_closedBall z.property)]
    exact (mul_div_cancel_left₀ _ ((P.safe t ht) () z).2.2).symm
  have hHol (k : Unit) : DifferentiableOn ℂ V (closedBall (P.C k).center (P.C k).radius) :=
    fun z hz => (analyticAt_variation P.n (P.α t) (fun e => P.omitZero k (e ▸ hz))).differentiableAt
      |>.differentiableWithinAt
  have hProj := iteratedDeriv_jointProject_eq_neg_local (P.safe t ht) hs hα P.G P.mark
    (fun _ => V) 0 P.trace hV P.hol hHol P.pos P.omitZero () hin hother hwr
  rw [iteratedDeriv_zero] at hProj
  have hY := hasDerivAt_Y_paired_motion P.G P.hn P.timeOpen ht (contDiffOn_infty.mp P.smooth 1)
    P.ode (P.safe t ht) P.rpos P.rlt P.mark P.trace P.hol P.pos P.omitZero P.exterior
    P.reflectedExterior P.insideSources hzero hwa hwra
  change HasDerivAt _ (-pairedVelocity P.C P.G P.n (P.α t) w * lowerSpatial P.n (P.α t) w +
    jointProject P.C P.mark (phaseDeriv P.n (P.α t)) (lowerSpatial P.n (P.α t)) w +
    scalarCorrection P t) t at hY
  rw [hProj, ← hSt w hcl] at hY
  rw [mark_eq_mark_add_slope_raw_inside P.G (P.safe t ht) P.mark P.trace P.hol P.pos
    P.omitZero () hin hother hwr (hAtom w hcl)]
  convert hY using 1
  ring
theorem stationary_transport_undivided (P : PairedPath ι Unit) {t : ℝ}
    (ht : t ∈ P.T)
    (hRef : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      reflect z ∉ closedBall (P.C ()).center (P.C ()).radius)
    (hAtom : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      ∀ i, site ((P.α t).1 i) ≠ z)
    (hSt : ∀ᶠ s in 𝓝 t, ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      phaseDeriv P.n (P.α s) z * variation P.n (P.α s) z = lowerSpatial P.n (P.α s) z)
    {w : ℂ} (hin : w ∈ ball (P.C ()).center (P.C ()).radius) :
    phaseDeriv P.n (P.α t) w * deriv (fun s => variation P.n (P.α s) w) t =
      -physicalMark P.C P.G P.n (P.α t) w *
        ((I * w / (P.n : ℂ)) * deriv (variation P.n (P.α t)) w) := by
  let c := P.C ()
  let V := variation P.n (P.α t)
  let B := physicalMark P.C P.G P.n (P.α t)
  let d := phaseDeriv P.n (P.α t)
  let a := I * w / (P.n : ℂ)
  let YF := Y (fun x => lowerPart P.n (diskFunction (P.α x)))
  let J (s : ℝ) := lowerSpatial P.n (P.α s) w
  have hcl := ball_subset_closedBall hin
  have hw0 : w ≠ 0 := fun h => P.omitZero () (h ▸ hcl)
  have hV := (analyticAt_variation P.n (P.α t) hw0).differentiableAt
  have hB := (MixedAtomicPhase.analytic_mark_fixed P.C P.G P.n (P.α t) (hAtom w hcl)).differentiableAt
  have hY : timeDeriv YF t 1 =ᶠ[𝓝 w] fun z => -B z * V z + scalarCorrection P t := by
    filter_upwards [isOpen_ball.mem_nhds hin] with z hz
    have h := hasDerivAt_Y_of_stationary_slice P ht hRef hAtom hSt.self_of_nhds hz
    simpa only [timeDeriv, iteratedDeriv_one] using h.deriv
  have hSpatial : HasDerivAt (fun z => -B z * V z + scalarCorrection P t)
      (-deriv B w * V w + -B w * deriv V w) w :=
    (hB.hasDerivAt.neg.mul hV.hasDerivAt).add_const (scalarCorrection P t)
  have hα := P.smooth.contDiffAt (P.timeOpen.mem_nhds ht)
  have hAngular := angular_timeDeriv_Y P.n hα 1 hw0
  have ha : 2 * (I / (2 * (P.n : ℂ))) * w = a := by
    have hn : (P.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hn
    dsimp only [a]
    field_simp
  change (2 * (I / (2 * (P.n : ℂ))) * w) * deriv (timeDeriv YF t 1) w =
    timeDeriv (fun s => lowerSpatial P.n (P.α s)) t 1 w at hAngular
  rw [ha, hY.deriv_eq, hSpatial.deriv] at hAngular
  have hJ : a * (-deriv B w * V w + -B w * deriv V w) = deriv J t := by
    simpa only [timeDeriv, iteratedDeriv_one, J] using hAngular
  have hSlope := slope_time_derivative P.C P.G P.n (P.ode t ht) (hAtom w hcl)
  have hVtime := (differentiableAt_variation_time P ht w).hasDerivAt
  have hProduct : HasDerivAt J
      (-a * deriv B w * V w + d w * deriv (fun s => variation P.n (P.α s) w) t) t := by
    exact (hSlope.fun_mul hVtime).congr_of_eventuallyEq
      (hSt.mono fun s hs => (hs w hcl).symm)
  have he := hProduct.deriv.symm.trans hJ.symm
  change d w * deriv (fun s => variation P.n (P.α s) w) t =
    -B w * (a * deriv V w)
  linear_combination he
theorem phase_displacement_deriv_at_mark_one_zero (P : PairedPath ι Unit) {t₀ t : ℝ}
    (ht : t ∈ P.T) (hm : P.mark () = fun _ => 1)
    {w : ℂ} (hin : w ∈ ball (P.C ()).center (P.C ()).radius)
    (hRef : reflect w ∉ closedBall (P.C ()).center (P.C ()).radius)
    (hAtom : ∀ i, site ((P.α t).1 i) ≠ w) (hz : phaseDeriv P.n (P.α t) w = 0) :
    HasDerivAt (fun s => phaseDisplacement P.α t₀ s w) (-1) t := by
  have hb := mark_eq_mark_add_slope_raw_inside P.G (P.safe t ht) P.mark P.trace P.hol P.pos
    P.omitZero () hin (fun k hk => by cases k; exact (hk rfl).elim)
    (fun k => by cases k; exact hRef) hAtom
  rw [hm, hz, zero_mul, add_zero] at hb
  have h := hasDerivAt_phaseDisplacement (t₀ := t₀) P.C P.G P.n (P.ode t ht) hAtom
  rwa [hb] at h
end Krzyz.StationaryPhaseFlow
end Replay_StationaryPhaseFlow
noncomputable section Replay_MixedContourFubini
namespace Krzyz.MixedContourFubini
open Complex MeasureTheory Metric Set
open scoped Real
theorem circleIntegral_swap {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    {K : ℂ × ℂ → ℂ} (hK : ContinuousOn K (sphere c₁ r₁ ×ˢ sphere c₂ r₂)) :
    (∮ z in C(c₁, r₁), ∮ w in C(c₂, r₂), K (z, w)) =
      (∮ w in C(c₂, r₂), ∮ z in C(c₁, r₁), K (z, w)) := by
  let T := Icc (0 : ℝ) (2 * π)
  let A (p : ℝ × ℝ) := (circleMap c₁ r₁ p.1, circleMap c₂ r₂ p.2)
  let D₁ (s : ℝ) := circleMap 0 r₁ s * I
  let D₂ (t : ℝ) := circleMap 0 r₂ t * I
  let k (p : ℝ × ℝ) := D₁ p.1 * (D₂ p.2 * K (A p))
  have hA : Continuous A := ((continuous_circleMap c₁ r₁).comp continuous_fst).prodMk
    ((continuous_circleMap c₂ r₂).comp continuous_snd)
  have hMap : MapsTo A (T ×ˢ T) (sphere c₁ r₁ ×ˢ sphere c₂ r₂) := by
    intro p _
    exact ⟨circleMap_mem_sphere c₁ hr₁ p.1, circleMap_mem_sphere c₂ hr₂ p.2⟩
  have hD₁ : Continuous (fun p : ℝ × ℝ => D₁ p.1) :=
    ((continuous_circleMap 0 r₁).comp continuous_fst).mul continuous_const
  have hD₂ : Continuous (fun p : ℝ × ℝ => D₂ p.2) :=
    ((continuous_circleMap 0 r₂).comp continuous_snd).mul continuous_const
  have hk : ContinuousOn k (T ×ˢ T) :=
    hD₁.continuousOn.mul (hD₂.continuousOn.mul (hK.comp hA.continuousOn hMap))
  let μ : Measure ℝ := volume.restrict T
  have hInt : Integrable k (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    exact hk.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hSwap : (∫ s in T, ∫ t in T, k (s, t)) = ∫ t in T, ∫ s in T, k (s, t) :=
    integral_integral_swap (f := fun s t => k (s, t)) hInt
  simp only [circleIntegral_def_Icc, deriv_circleMap, smul_eq_mul, ← integral_const_mul]
  change (∫ s in T, ∫ t in T, k (s, t)) =
    ∫ t in T, ∫ s in T, D₂ t * (D₁ s * K (A (s, t)))
  rw [hSwap]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _
  unfold k
  ring
end Krzyz.MixedContourFubini
end Replay_MixedContourFubini
noncomputable section Replay_MixedContourCross
namespace Krzyz.MixedContourCross
open Complex Metric Set
open AtomMotion ContourAtomMotion MixedContourFubini
def normalizedIntegral (c : Contour) (F : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C(c.center, c.radius), F z
def angularProject (c : Contour) (n : ℕ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  (I * w / (n : ℂ)) * normalizedIntegral c (fun u => kernelDerivative w u * F u)
theorem kernelDerivative_swap (w u : ℂ) :
    kernelDerivative w u = kernelDerivative u w := by
  unfold kernelDerivative
  rw [show u - w = -(w - u) by ring, inv_neg, neg_sq]
theorem normalized_cross_eq_drift (c₁ c₂ : Contour) {n : ℕ} (hn : n ≠ 0)
    {d W : ℂ → ℂ} (hd : ContinuousOn d (sphere c₁.center c₁.radius))
    (hW : ContinuousOn W (sphere c₂.center c₂.radius))
    (hd0 : ∀ z ∈ sphere c₁.center c₁.radius, d z ≠ 0)
    (h10 : ∀ z ∈ sphere c₁.center c₁.radius, z ≠ 0)
    (h20 : ∀ u ∈ sphere c₂.center c₂.radius, u ≠ 0)
    (hsep : ∀ z ∈ sphere c₁.center c₁.radius, ∀ u ∈ sphere c₂.center c₂.radius, z ≠ u) :
    normalizedIntegral c₁ (fun z => angularProject c₂ n W z / (z * d z)) =
      normalizedIntegral c₂ (fun u => angularProject c₁ n (fun z => (d z)⁻¹) u * W u / u) := by
  let T : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹
  let a : ℂ := (I / (n : ℂ)) * T
  let K : ℂ × ℂ → ℂ := fun p => kernelDerivative p.1 p.2 * (d p.1)⁻¹ * W p.2
  let S := sphere c₁.center c₁.radius ×ˢ sphere c₂.center c₂.radius
  have hK : ContinuousOn K S := by
    have hker : ContinuousOn (fun p : ℂ × ℂ => kernelDerivative p.1 p.2) S := by
      unfold kernelDerivative
      exact (((continuous_fst.sub continuous_snd).continuousOn.inv₀
        (fun p hp => sub_ne_zero.mpr (hsep p.1 hp.1 p.2 hp.2))).pow 2).neg
    have hd' : ContinuousOn (fun p : ℂ × ℂ => (d p.1)⁻¹) S :=
      (hd.inv₀ hd0).comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have hW' : ContinuousOn (fun p : ℂ × ℂ => W p.2) S :=
      hW.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    exact (hker.mul hd').mul hW'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hleft (z : ℂ) (hz : z ∈ sphere c₁.center c₁.radius) :
      angularProject c₂ n W z / (z * d z) =
        a * (∮ u in C(c₂.center, c₂.radius), K (z, u)) := by
    have hinner :
        (∮ u in C(c₂.center, c₂.radius), K (z, u)) =
          (d z)⁻¹ * (∮ u in C(c₂.center, c₂.radius), kernelDerivative z u * W u) := calc
      _ = ∮ u in C(c₂.center, c₂.radius), (d z)⁻¹ * (kernelDerivative z u * W u) := by
        apply circleIntegral.integral_congr c₂.nonneg
        intro u _
        change kernelDerivative z u * (d z)⁻¹ * W u = _
        ring
      _ = _ := circleIntegral.integral_const_mul _ _ _ _
    unfold angularProject normalizedIntegral
    rw [hinner]
    dsimp only [a, T]
    field_simp [h10 z hz, hd0 z hz, hn']
  have hright (u : ℂ) (hu : u ∈ sphere c₂.center c₂.radius) :
      angularProject c₁ n (fun z => (d z)⁻¹) u * W u / u =
        a * (∮ z in C(c₁.center, c₁.radius), K (z, u)) := by
    have hinner :
        (∮ z in C(c₁.center, c₁.radius), K (z, u)) =
          W u * (∮ z in C(c₁.center, c₁.radius), kernelDerivative u z * (d z)⁻¹) := calc
      _ = ∮ z in C(c₁.center, c₁.radius), W u * (kernelDerivative u z * (d z)⁻¹) := by
        apply circleIntegral.integral_congr c₁.nonneg
        intro z _
        change kernelDerivative z u * (d z)⁻¹ * W u = _
        rw [kernelDerivative_swap z u]
        ring
      _ = _ := circleIntegral.integral_const_mul _ _ _ _
    unfold angularProject normalizedIntegral
    rw [hinner]
    dsimp only [a, T]
    field_simp [h20 u hu, hn']
  unfold normalizedIntegral
  rw [circleIntegral.integral_congr c₁.nonneg hleft, circleIntegral.integral_congr c₂.nonneg hright,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    circleIntegral_swap c₁.nonneg c₂.nonneg hK]
theorem circleIntegral_mul_deriv_eq_neg_deriv_mul (c : Contour) {v W : ℂ → ℂ}
    (hv : ∀ z ∈ sphere c.center c.radius, AnalyticAt ℂ v z)
    (hW : ∀ z ∈ sphere c.center c.radius, AnalyticAt ℂ W z) :
    (∮ z in C(c.center, c.radius), v z * deriv W z) =
      -(∮ z in C(c.center, c.radius), deriv v z * W z) := by
  have hv₀ : ContinuousOn v (sphere c.center c.radius) :=
    fun z hz => (hv z hz).continuousAt.continuousWithinAt
  have hW₀ : ContinuousOn W (sphere c.center c.radius) :=
    fun z hz => (hW z hz).continuousAt.continuousWithinAt
  have hv₁ : ContinuousOn (deriv v) (sphere c.center c.radius) :=
    fun z hz => (hv z hz).deriv.continuousAt.continuousWithinAt
  have hW₁ : ContinuousOn (deriv W) (sphere c.center c.radius) :=
    fun z hz => (hW z hz).deriv.continuousAt.continuousWithinAt
  have hzero :
      (∮ z in C(c.center, c.radius), deriv v z * W z + v z * deriv W z) = 0 := by
    apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt
      (f := fun z => v z * W z) c.nonneg
    intro z hz
    exact ((hv z hz).differentiableAt.hasDerivAt.fun_mul
      ((hW z hz).differentiableAt.hasDerivAt)).hasDerivWithinAt
  change (∮ z in C(c.center, c.radius), (deriv v * W) z + (v * deriv W) z) = 0 at hzero
  rw [circleIntegral.integral_add ((hv₁.mul hW₀).circleIntegrable c.nonneg)
    ((hv₀.mul hW₁).circleIntegrable c.nonneg)] at hzero
  exact eq_neg_of_add_eq_zero_right hzero
end Krzyz.MixedContourCross
end Replay_MixedContourCross
noncomputable section Replay_MixedContourReflection
namespace Krzyz.MixedContourReflection
open Complex Metric Set
open ContourAtomMotion ContourReflection MeromorphicProjector
open MixedContourCross ReflectedProjector
open scoped ComplexConjugate
def reflectedContour (c : Contour) (hc : c.radius < ‖c.center‖) : Contour where
  center := reflectedCenter c.center c.radius
  radius := reflectedRadius c.center c.radius
  nonneg := div_nonneg c.nonneg
    (sub_pos.mpr ((sq_lt_sq₀ c.nonneg (norm_nonneg _)).mpr hc)).le
theorem reflectedContour_pos (c : Contour) (hr : 0 < c.radius)
    (hc : c.radius < ‖c.center‖) : 0 < (reflectedContour c hc).radius :=
  div_pos hr (sub_pos.mpr ((sq_lt_sq₀ hr.le (norm_nonneg _)).mpr hc))
theorem reflectedContour_omit_zero (c : Contour) (hc : c.radius < ‖c.center‖) :
    (0 : ℂ) ∉ closedBall (reflectedContour c hc).center (reflectedContour c hc).radius := by
  have hd : 0 < ‖c.center‖ ^ 2 - c.radius ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ c.nonneg (norm_nonneg _)).mpr hc)
  have h : reflectedRadius c.center c.radius < ‖reflectedCenter c.center c.radius‖ := by
    rw [reflectedRadius, reflectedCenter, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    exact div_lt_div_of_pos_right hc hd
  simpa [reflectedContour, mem_closedBall, dist_eq_norm] using h.not_ge
theorem project_eq_of_eqOn (c : Contour) {F G : ℂ → ℂ} (w : ℂ)
    (h : EqOn F G (sphere c.center c.radius)) :
    project c.center c.radius F w = project c.center c.radius G w := by
  unfold project
  congr 1
  apply circleIntegral.integral_congr c.nonneg
  intro u hu
  change differentialKernel w u * F u = differentialKernel w u * G u
  rw [h hu]
theorem project_zero_eq_response (c : Contour) (Q : ℂ → ℂ)
    (h0 : (0 : ℂ) ∉ sphere c.center c.radius) :
    project c.center c.radius Q 0 =
      -(1 / 2 : ℂ) * normalizedIntegral c (fun u => Q u / u) := by
  have hpoint : EqOn (fun u => differentialKernel 0 u * Q u)
      (fun u => -(1 / 2 : ℂ) * (Q u / u)) (sphere c.center c.radius) := by
    intro u hu
    have hne : u ≠ 0 := fun he => h0 (he ▸ hu)
    unfold differentialKernel
    field_simp [hne]
    ring
  change (∮ u in C(c.center, c.radius), differentialKernel 0 u * Q u) /
      (2 * (Real.pi : ℂ) * I) = _
  rw [circleIntegral.integral_congr c.nonneg hpoint, circleIntegral.integral_const_mul]
  simp only [normalizedIntegral, div_eq_mul_inv]
  ring
theorem sharp_differentiableOn (c : Contour) (hc : c.radius < ‖c.center‖)
    {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H (closedBall c.center c.radius)) :
    DifferentiableOn ℂ (sharp H)
      (closedBall (reflectedContour c hc).center (reflectedContour c hc).radius) := by
  intro z hz
  have hz0 : z ≠ 0 := fun e => reflectedContour_omit_zero c hc (e ▸ hz)
  have hrz : reflect z ∈ closedBall c.center c.radius :=
    (reflect_mem_closedBall_iff c.nonneg hc hz0).mpr hz
  have hf := (hH _ hrz).differentiableAt
  have hq : DifferentiableAt ℂ (conj ∘ H ∘ conj) (z⁻¹) :=
    differentiableAt_conj_conj_iff.mpr (by simpa only [reflect, map_inv₀] using hf)
  have he : (fun x => conj (H (conj (x : ℂ)⁻¹))) = sharp H := by
    funext x
    simp [sharp, reflect]
  have hd : DifferentiableAt ℂ (fun x => conj (H (conj (x : ℂ)⁻¹))) z :=
    hq.comp z (differentiableAt_id.inv hz0)
  rw [he] at hd
  exact hd.differentiableWithinAt
theorem normalized_response_sharp_of_principal (c : Contour) (hr : 0 < c.radius)
    (hc : c.radius < ‖c.center‖)
    {ι : Type*} {S : Finset ι} {a : ι → ℂ} {m : ι → ℕ} {v : ι → ℂ} {Q H : ℂ → ℂ}
    (ha : ∀ i ∈ S, a i ∈ ball c.center c.radius)
    (hH : AnalyticOnNhd ℂ H (closedBall c.center c.radius))
    (hQ : ∀ z ∈ closedBall c.center c.radius, (∀ i ∈ S, z ≠ a i) →
      Q z = principal S a m v z + H z) :
    normalizedIntegral (reflectedContour c hc) (fun z => sharp Q z / z) =
      -conj (normalizedIntegral c (fun z => Q z / z)) := by
  let c' := reflectedContour c hc
  let P := principal S a m v
  let R := reflectedPrincipal S a m v
  let H' : ℂ → ℂ := fun z => conj (P 0) + sharp H z
  have hr' : 0 < c'.radius := reflectedContour_pos c hr hc
  have h0 : (0 : ℂ) ∉ closedBall c.center c.radius := by
    simpa [mem_closedBall, dist_eq_norm] using hc.not_ge
  have h0' : (0 : ℂ) ∉ closedBall c'.center c'.radius := reflectedContour_omit_zero c hc
  have ha0 (i : ι) (hi : i ∈ S) : a i ≠ 0 :=
    fun he => h0 (he ▸ ball_subset_closedBall (ha i hi))
  have ha' (i : ι) (hi : i ∈ S) : reflect (a i) ∈ ball c'.center c'.radius := by
    have hne : reflect (a i) ≠ 0 := by simp [reflect, ha0 i hi]
    apply (reflect_mem_ball_iff c.nonneg hc hne).mp
    simpa [reflect] using ha i hi
  have hp' (i : Sigma fun _ : ι => ℕ)
      (hi : i ∈ S.sigma fun j => Finset.range (m j + 1)) :
      reflect (a i.1) ∈ ball c'.center c'.radius :=
    ha' _ (Finset.mem_sigma.mp hi).1
  have hshape : EqOn Q (fun z => P z + H z) (sphere c.center c.radius) := by
    intro z hz
    exact hQ z (sphere_subset_closedBall hz) (fun i hi he => (ne_of_lt (ha i hi)) (he ▸ hz))
  have hshape' : EqOn (sharp Q) (fun z => R z + H' z) (sphere c'.center c'.radius) := by
    intro z hz
    have hz0 : z ≠ 0 := fun he => h0' (he ▸ sphere_subset_closedBall hz)
    have hzA (i : ι) (hi : i ∈ S) : z ≠ reflect (a i) :=
      fun he => (ne_of_lt (ha' i hi)) (he ▸ hz)
    have hza (i : ι) (hi : i ∈ S) : reflect z ≠ a i := by
      intro he
      exact hzA i hi (by simpa [reflect] using congrArg reflect he)
    have hrz : reflect z ∈ closedBall c.center c.radius :=
      (reflect_mem_closedBall_iff c.nonneg hc hz0).mpr (sphere_subset_closedBall hz)
    change conj (Q (reflect z)) = _
    rw [hQ _ hrz hza, map_add]
    change sharp P z + sharp H z = R z + H' z
    rw [sharp_principal S a m v hz0 ha0 hzA]
    unfold H'
    ring
  have hH' : DifferentiableOn ℂ H' (closedBall c'.center c'.radius) :=
    (differentiableOn_const _).add (sharp_differentiableOn c hc hH)
  have hproj :
      project c.center c.radius Q 0 = P 0 + constant c.center c.radius P := by
    rw [project_eq_of_eqOn c 0 hshape]
    exact (project_principal_add_regular hr h0 ha hH.differentiableOn).1 h0
  have hproj' :
      project c'.center c'.radius (sharp Q) 0 = R 0 + constant c'.center c'.radius R := by
    rw [project_eq_of_eqOn c' 0 hshape']
    unfold R reflectedPrincipal
    exact (project_principal_add_regular hr' h0' hp' hH').1 h0'
  have hconst : constant c.center c.radius P = -P 0 / 2 :=
    constant_principal_eq_neg_half hr h0 ha
  have hconst' : constant c'.center c'.radius R = -R 0 / 2 := by
    unfold R reflectedPrincipal
    exact constant_principal_eq_neg_half hr' h0' hp'
  rw [hconst, project_zero_eq_response c Q (fun hz => h0 (sphere_subset_closedBall hz))] at hproj
  rw [hconst', project_zero_eq_response c' (sharp Q) (fun hz => h0' (sphere_subset_closedBall hz))]
    at hproj'
  have hresp : normalizedIntegral c (fun z => Q z / z) = -P 0 := by
    linear_combination -2 * hproj
  have hresp' : normalizedIntegral c' (fun z => sharp Q z / z) = -R 0 := by
    linear_combination -2 * hproj'
  rw [hresp, hresp', show R 0 = -conj (P 0) from reflectedPrincipal_zero S a m v ha0]
  simp
theorem normalized_response_sharp_of_quotient (c : Contour) (hr : 0 < c.radius)
    (hc : c.radius < ‖c.center‖)
    {G d : ℂ → ℂ} (S : Finset ℂ) (m : ℂ → ℕ) (hS : ∀ z ∈ S, z ∈ ball c.center c.radius)
    (hG : AnalyticOnNhd ℂ G (closedBall c.center c.radius))
    (hd : AnalyticOnNhd ℂ d (closedBall c.center c.radius))
    (hm : ∀ z ∈ S, analyticOrderAt d z = m z) (hpositive : ∀ z ∈ S, 0 < m z)
    (hn : ∀ z ∈ closedBall c.center c.radius, z ∉ S → d z ≠ 0) :
    normalizedIntegral (reflectedContour c hc) (fun z => sharp (fun u => G u / d u) z / z) =
      -conj (normalizedIntegral c (fun z => (G z / d z) / z)) := by
  obtain ⟨b, R, hR, he⟩ := PoleDecomposition.finite_quotient_decomposition S m
    (fun z hz => ball_subset_closedBall (hS z hz)) hG hd hm hn
  let T := (Finset.univ : Finset S).sigma fun z => Finset.range (m z)
  let a (p : Sigma fun _ : S => ℕ) : ℂ := p.1
  let j (p : Sigma fun _ : S => ℕ) : ℕ := m p.1 - 1 - p.2
  let v (p : Sigma fun _ : S => ℕ) : ℂ := b p.1 p.2
  have hT : ∀ p ∈ T, a p ∈ ball c.center c.radius := fun p _ => hS _ p.1.prop
  have hQ : ∀ z ∈ closedBall c.center c.radius, (∀ p ∈ T, z ≠ a p) →
      G z / d z = principal T a j v z + R z := by
    intro z hz hzT
    by_cases hzS : z ∈ S
    · exact (hzT ⟨⟨z, hzS⟩, 0⟩ (by simp [T, hpositive z hzS]) rfl).elim
    · rw [he z hzS]
      unfold MeromorphicProjector.principal T a j v
      rw [Finset.sum_sigma]
  exact normalized_response_sharp_of_principal c hr hc hT hR hQ
theorem angular_deriv_sharp {Q : ℂ → ℂ} {n : ℕ} (hn : n ≠ 0)
    {w : ℂ} (hw : w ≠ 0) (hQ : DifferentiableAt ℂ Q (reflect w)) :
    (I * w / (n : ℂ)) * deriv (sharp Q) w =
      sharp (fun z => (I * z / (n : ℂ)) * deriv Q z) w := by
  have hc : HasDerivAt (conj ∘ Q ∘ conj)
      (conj (deriv Q (reflect w))) w⁻¹ := hasDerivAt_conj_conj_iff.mpr <| by
    simpa only [conj_conj, reflect, map_inv₀] using hQ.hasDerivAt
  have hi := hc.comp w (hasDerivAt_inv hw)
  have hd : HasDerivAt (sharp Q)
      (conj (deriv Q (reflect w)) * -(w ^ 2)⁻¹) w := by
    have hfun : (conj ∘ Q ∘ conj) ∘ Inv.inv = sharp Q := by
      funext z
      simp only [Function.comp_apply, sharp, reflect, map_inv₀]
    rw [← hfun]
    exact hi
  rw [hd.deriv]
  simp only [sharp, map_mul, map_div₀, Complex.conj_I, map_natCast, reflect, map_inv₀, conj_conj]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hw, hn']
end Krzyz.MixedContourReflection
end Replay_MixedContourReflection
noncomputable section Replay_MixedContourChart
namespace Krzyz.MixedContourChart
open Complex Filter Metric Set
open AtomMotion ContourAtomMotion ContourReflection
open MixedContourPhaseZeros MixedContourReflection
open scoped Topology ComplexConjugate
variable {ι : Type*} [Fintype ι]
theorem eventually_phase_nonzero_punctured (n : ℕ) (p : Shape ι) {w : ℂ}
    (hAtom : ∀ i, site (p.1 i) ≠ w) :
    ∀ᶠ z in 𝓝 w, z ≠ w → phaseDeriv n p z ≠ 0 := by
  let d := phaseDeriv n p
  let U := (Set.range fun i => site (p.1 i))ᶜ
  have hU : IsConnected U := by
    apply (Set.finite_range fun i => site (p.1 i)).countable.isConnected_compl_of_one_lt_rank
    rw [Complex.rank_real_complex]
    norm_num
  have hwU : w ∈ U := by
    rintro ⟨i, hi⟩
    exact hAtom i hi
  have h0U : (0 : ℂ) ∈ U := by
    rintro ⟨i, hi⟩
    exact (Complex.exp_ne_zero _) hi
  have hD : AnalyticOnNhd ℂ d U := by
    intro z hz
    apply analyticAt_phaseDeriv_off_atoms
    intro i hi
    exact hz ⟨i, hi⟩
  have h0d : d 0 ≠ 0 := by simp [d, phaseDeriv]
  have h0order : analyticOrderAt d 0 ≠ ⊤ := by
    rw [(hD 0 h0U).analyticOrderAt_eq_zero.mpr h0d]
    exact ENat.zero_ne_top
  have hworder := hD.analyticOrderAt_ne_top_of_isPreconnected hU.isPreconnected h0U hwU h0order
  rcases (hD w hwU).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact (hworder (analyticOrderAt_eq_top.mpr h)).elim
  · exact eventually_nhdsWithin_iff.mp h
omit [Fintype ι] in
theorem reflect_ne_self_of_norm_ne_one {w : ℂ}
    (hw : w ≠ 0) (hNorm : ‖w‖ ≠ 1) : reflect w ≠ w := by
  intro he
  have hn : ‖w‖ = ‖w‖⁻¹ := by
    calc
      ‖w‖ = ‖reflect w‖ := congrArg norm he.symm
      _ = ‖w‖⁻¹ := by simp [reflect, norm_inv]
  have hwPos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsq : ‖w‖ * ‖w‖ = 1 := by
    calc
      ‖w‖ * ‖w‖ = ‖w‖⁻¹ * ‖w‖ := congrArg (fun x : ℝ => x * ‖w‖) hn
      _ = 1 := inv_mul_cancel₀ hwPos.ne'
  have hProd : (‖w‖ - 1) * (‖w‖ + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hProd with h | h
  · exact hNorm (sub_eq_zero.mp h)
  · linarith
theorem exists_isolating_radii (n : ℕ) (p : Shape ι) {w : ℂ}
    (hzero : phaseDeriv n p w = 0) (hNorm : ‖w‖ ≠ 1) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ R < ‖w‖ ∧
      ∀ z ∈ closedBall w R, z ≠ 0 ∧ (∀ i, site (p.1 i) ≠ z) ∧
        (z ≠ w → phaseDeriv n p z ≠ 0) ∧ reflect z ∉ closedBall w R := by
  have hw : w ≠ 0 := by
    intro he
    simp [he, phaseDeriv] at hzero
  have hAtom : ∀ i, site (p.1 i) ≠ w :=
    fun i he => hNorm (he ▸ norm_site (p.1 i))
  have hRef : reflect w ≠ w := reflect_ne_self_of_norm_ne_one hw hNorm
  let ρ := dist w (reflect w) / 4
  have hρ : 0 < ρ := div_pos (dist_pos.mpr hRef.symm) (by norm_num)
  have hReflect : ContinuousAt reflect w := by
    unfold reflect
    exact continuous_star.continuousAt.inv₀ (by simpa using hw)
  have hnearR : ∀ᶠ z in 𝓝 w, reflect z ∈ ball (reflect w) ρ :=
    hReflect (ball_mem_nhds _ hρ)
  have hnearA : ∀ᶠ z in 𝓝 w, ∀ i, site (p.1 i) ≠ z :=
    eventually_all.mpr fun i => (eventually_ne_nhds (hAtom i).symm).mono fun _ h => h.symm
  obtain ⟨ε, hε, hNear⟩ := Metric.eventually_nhds_iff_ball.mp
    (hnearA.and ((eventually_phase_nonzero_punctured n p hAtom).and hnearR))
  let R := min ε (min ρ ‖w‖) / 2
  let r := R / 2
  have hM : 0 < min ε (min ρ ‖w‖) := lt_min hε (lt_min hρ (norm_pos_iff.mpr hw))
  have hR : 0 < R := div_pos hM (by norm_num)
  have hRmin : R < min ε (min ρ ‖w‖) := by
    dsimp [R]
    linarith
  have hRε : R < ε := hRmin.trans_le (min_le_left ε (min ρ ‖w‖))
  have hRbounds : R < min ρ ‖w‖ := hRmin.trans_le (min_le_right ε (min ρ ‖w‖))
  have hRρ : R < ρ := hRbounds.trans_le (min_le_left ρ ‖w‖)
  have hRw : R < ‖w‖ := hRbounds.trans_le (min_le_right ρ ‖w‖)
  refine ⟨r, R, div_pos hR (by norm_num), by dsimp [r]; linarith, hRw, ?_⟩
  intro z hz
  obtain ⟨ha, hD, hRz⟩ := hNear z (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hRε))
  refine ⟨?_, ha, hD, ?_⟩
  · intro he
    have hz' : ‖w‖ ≤ R := by simpa [he, dist_eq_norm] using mem_closedBall.mp hz
    exact (not_le_of_gt hRw) hz'
  · intro he
    have hm : dist w (reflect z) ≤ R := by simpa only [dist_comm] using mem_closedBall.mp he
    have ht := dist_triangle w (reflect z) (reflect w)
    have hp := mem_ball.mp hRz
    dsimp [ρ] at hRρ hp
    linarith
omit [Fintype ι] in
theorem disjoint_reflected_source (c : Contour) (hc : c.radius < ‖c.center‖) {R : ℝ}
    (hle : c.radius ≤ R)
    (hregular : ∀ z ∈ closedBall c.center R, z ≠ 0 ∧ reflect z ∉ closedBall c.center R) :
    Disjoint (closedBall c.center R)
      (closedBall (reflectedContour c hc).center (reflectedContour c hc).radius) := by
  apply Set.disjoint_left.mpr
  intro z hz hrz
  obtain ⟨hz0, hReflect⟩ := hregular z hz
  exact hReflect (closedBall_subset_closedBall hle
    ((ReflectedProjector.reflect_mem_closedBall_iff c.nonneg hc hz0).mpr hrz))
theorem eventually_regular_disks (n : ℕ) (p : Shape ι) {r R : ℝ} {w : ℂ}
    (hr : 0 < r) (hle : r ≤ R)
    (hD : ∀ z ∈ closedBall w R, (∀ i, site (p.1 i) ≠ z) ∧
      (z ≠ w → phaseDeriv n p z ≠ 0)) :
    ∀ᶠ q in 𝓝 p, (∀ z ∈ closedBall w r, ∀ i, site (q.1 i) ≠ z) ∧
      (∀ z ∈ closedBall w R \ ball w r, (∀ i, site (q.1 i) ≠ z) ∧
        phaseDeriv n q z ≠ 0) := by
  have hAnn : IsCompact (closedBall w R \ ball w r) :=
    (isCompact_closedBall w R).diff isOpen_ball
  have h₁ := eventually_compact_off_atoms (isCompact_closedBall w r)
    (fun z hz => (hD z (closedBall_subset_closedBall hle hz)).1)
  have h₂ := eventually_compact_phase_regular n hAnn fun z hz =>
    ⟨(hD z hz.1).1, (hD z hz.1).2 fun e => hz.2 (e ▸ mem_ball_self hr)⟩
  exact h₁.and h₂
end Krzyz.MixedContourChart
end Replay_MixedContourChart
noncomputable section Replay_MixedContourPaths
namespace Krzyz.MixedContourPaths
open Complex Set Metric AtomMotion ContourAtomMotion ContourReflection
open PhysicalAdmissiblePath PhysicalCubic
open scoped ComplexConjugate ContDiff
theorem norm_reflect (z : ℂ) : ‖reflect z‖ = ‖z‖⁻¹ := by
  simp only [reflect, norm_inv, Complex.norm_conj]
theorem exists_inner_radius (c : Contour) (hc : c.radius < ‖c.center‖) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (∀ w ∈ sphere (0 : ℂ) r, w ∉ closedBall c.center c.radius) ∧
      (∀ w ∈ sphere (0 : ℂ) r, reflect w ∉ closedBall c.center c.radius) ∧
      (∀ u ∈ sphere c.center c.radius, r < ‖u‖ ∧ r < ‖reflect u‖) := by
  let a := ‖c.center‖ - c.radius
  let b := ‖c.center‖ + c.radius
  have ha : 0 < a := sub_pos.mpr hc
  have hb : 0 < b := add_pos_of_pos_of_nonneg (c.nonneg.trans_lt hc) c.nonneg
  let r := min 1 (min a b⁻¹) / 2
  have hp : 0 < min 1 (min a b⁻¹) := lt_min Real.zero_lt_one (lt_min ha (inv_pos.mpr hb))
  have hr : 0 < r := div_pos hp (by norm_num)
  have hlt : r < min 1 (min a b⁻¹) := by
    dsimp [r]
    linarith
  have h1 : r < 1 := hlt.trans_le (min_le_left 1 (min a b⁻¹))
  have hab : r < min a b⁻¹ := hlt.trans_le (min_le_right 1 (min a b⁻¹))
  have hra : r < a := hab.trans_le (min_le_left a b⁻¹)
  have hrb : r < b⁻¹ := hab.trans_le (min_le_right a b⁻¹)
  have hIn (u : ℂ) (hu : u ∈ closedBall c.center c.radius) : a ≤ ‖u‖ ∧ ‖u‖ ≤ b := by
    have hdu : ‖u - c.center‖ ≤ c.radius := by simpa only [dist_eq_norm] using mem_closedBall.mp hu
    have hdc : ‖c.center - u‖ ≤ c.radius := by rwa [norm_sub_rev]
    exact ⟨by dsimp [a]; linarith [norm_sub_norm_le c.center u],
      by dsimp [b]; linarith [norm_sub_norm_le u c.center]⟩
  refine ⟨r, hr, h1, ?_, ?_, ?_⟩
  · intro w hw hi
    have hnorm : ‖w‖ = r := by simpa only [dist_zero_right] using mem_sphere.mp hw
    exact (not_le.mpr hra) (hnorm ▸ (hIn w hi).1)
  · intro w hw hi
    have hnorm : ‖w‖ = r := by simpa only [dist_zero_right] using mem_sphere.mp hw
    have hi' : r⁻¹ ≤ b := by
      simpa only [norm_reflect, hnorm] using (hIn (reflect w) hi).2
    have hrinv : b < r⁻¹ := by
      have hr' : (b⁻¹)⁻¹ < r⁻¹ := (inv_lt_inv₀ (inv_pos.mpr hb) hr).mpr hrb
      simpa only [inv_inv] using hr'
    exact (not_le.mpr hrinv) hi'
  · intro u hu
    obtain ⟨huA, huB⟩ := hIn u (sphere_subset_closedBall hu)
    refine ⟨hra.trans_le huA, ?_⟩
    rw [norm_reflect]
    exact hrb.trans_le (inv_anti₀ (ha.trans_le huA) huB)
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem exists_path_for_trace (c : Contour) (hpos : 0 < c.radius) (hc : c.radius < ‖c.center‖)
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι) (hs : Safe (fun _ : Unit => c) n p)
    (hmass : ∀ i, 0 < p.2 i) (hsite : Function.Injective fun i => site (p.1 i))
    (mark : ℂ → ℂ) (hmark : AnalyticOnNhd ℂ mark (closedBall c.center c.radius))
    (G : OnContour c) (htrace : ∀ z : sphere c.center c.radius, mark z = G z) :
    ∃ P : PairedPath ι Unit,
      P.n = n ∧ P.C () = c ∧ P.mark () = mark ∧ P.α 0 = p ∧ 0 ∈ P.T ∧
        P.velocity = pairedAtomVelocity (fun _ : Unit => c) (fun _ => G) n := by
  obtain ⟨r, hr, hr1, hExt, hReflect, hSource⟩ := exists_inner_radius c hc
  have h0 : (0 : ℂ) ∉ closedBall c.center c.radius := by
    simpa only [mem_closedBall, dist_zero_left] using hc.not_ge
  let C : Unit → Contour := fun _ => c
  obtain ⟨α, hα0, ε, hε, hα, hode⟩ :=
    exists_paired_motion (c := C) (fun _ => G) hs hmass hsite
  let T := Ioo (-ε) ε ∩ α ⁻¹' {q | Safe C n q}
  have hOpen : IsOpen T := hα.continuousOn.isOpen_inter_preimage isOpen_Ioo (isOpen_safe C n)
  let P : PairedPath ι Unit :=
    { n := n, hn := hn, C := C, G := fun _ => G, mark := fun _ => mark,
      trace := fun _ z => htrace z, hol := fun _ => hmark.differentiableOn,
      pos := fun _ => hpos, omitZero := fun _ => h0, α := α, T := T, timeOpen := hOpen,
      smooth := hα.mono inter_subset_left, ode := fun t ht => (hode t ht.1).1,
      safe := fun _ ht => ht.2, r := r, rpos := hr, rlt := hr1,
      exterior := fun w hw _ => hExt w hw, reflectedExterior := fun w hw _ => hReflect w hw,
      insideSources := fun _ θ _ => hSource _ (ActualCoefficientVariation.sourcePoint c θ).property }
  refine ⟨P, rfl, rfl, rfl, hα0, ⟨⟨neg_lt_zero.mpr hε, hε⟩, ?_⟩, rfl⟩
  change Safe C n (α 0)
  rwa [hα0]
end Krzyz.MixedContourPaths
end Replay_MixedContourPaths
noncomputable section Replay_SameDiskMaximizer
namespace Krzyz.Proofs.SameDiskMaximizer
open Complex Filter Set Metric AtomMotion ContourAtomMotion ContourReflection
open PhysicalCubic PhysicalObjectiveJets PhysicalYForcing PhysicalInteriorPhase
  MovingQuotientJets SameDiskTransport SameDiskContact FourierDefectMotion
open AtomicReflectedEvolution MixedContourReflection
  StationaryPhasePolynomial MixedContourPaths
open scoped Topology ComplexConjugate ContDiff
theorem stationary_slice {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i) {w : ℂ} (hw : w ≠ 0)
    (hAtom : ∀ i, site (p.1 i) ≠ w) :
    lowerSpatial n p w = phaseDeriv n p w * variation n p w := by
  have hReal : ((coeff n (diskFunction p)).re : ℂ) = coeff n (diskFunction p) := by
    calc
      _ = (‖coeff n (diskFunction p)‖ : ℂ) := by
        have h := congrArg (fun z : ℂ => (z.re : ℂ)) hMax.2.2
        simpa only [Complex.ofReal_re] using h
      _ = _ := hMax.2.2.symm
  exact (StationaryPhase.phase_mul_variation_eq_lowerSpatial n hn p hMax.1.1
    hMass (fun _ hg => hMax.realPartMax hg) hReal hw hAtom).symm
theorem isLocalMax_objective {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    (hMax : NormalizedGlobalMaximizer P.n (diskFunction (P.α t)))
    (hadm : ∀ s ∈ P.T, Admissible (diskFunction (P.α s))) :
    IsLocalMax P.objective t := by
  filter_upwards [P.timeOpen.mem_nhds ht] with u hu
  exact hMax.realPartMax (hadm u hu)
theorem objective_second_eq_zero {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T) (D : StationaryData P t)
    (E : FirstQuotientExtension D) :
    iteratedDeriv 2 P.objective t = 0 := by
  unfold PairedPath.objective
  rw [iteratedDeriv_objective_eq_contour P.G P.hn P.timeOpen ht
      P.smooth P.ode P.safe P.rpos P.rlt P.mark P.trace P.hol P.pos P.omitZero P.exterior
      P.reflectedExterior P.insideSources 1]
  apply Finset.sum_eq_zero
  intro k _
  let H (z : ℂ) := (P.mark k z * (-I / z)) * E.S k z
  have hH : DifferentiableOn ℂ H (closedBall (P.C k).center (P.C k).radius) := by
    refine ((P.hol k).mul ((differentiableOn_const (-I)).div
      differentiableOn_id ?_)).mul (E.regular k)
    intro z hz e
    exact P.omitZero k (e ▸ hz)
  have he : EqOn (timeDeriv (fun s z => pairedNumerator P.n (P.α s) (P.mark k) z /
        phaseDeriv P.n (P.α s) z) t 1) H (sphere (P.C k).center (P.C k).radius) := by
    intro z hz
    have hc := sphere_subset_closedBall hz
    have hp : z ≠ D.pole k := fun e => (ne_of_lt (D.poleInterior k)) (e ▸ hz)
    rw [PhysicalCubicResidue.timeJet_paired_eq_spatial, iteratedDeriv_one,
      (hasDerivAt_quotient_stationary P ht D k hc hp).deriv, ← E.agrees k z hc hp]
  rw [circleIntegral.integral_congr (P.C k).nonneg he,
    (hH.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero (P.C k).nonneg,
    mul_zero, Complex.zero_re]
def crossingMark (s z : ℂ) : ℂ := I * (z - s) / (z + s) / 2
theorem analyticAt_crossingMark (s : ℂ) {z : ℂ} (hz : z + s ≠ 0) :
    AnalyticAt ℂ (crossingMark s) z :=
  ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
    (analyticAt_id.add analyticAt_const) hz).div_const
theorem crossingMark_factor (s z : ℂ) : 2 * crossingMark s z = (z - s) * (I / (z + s)) := by
  simp only [crossingMark, div_eq_mul_inv]
  ring
theorem crossingMark_reflected (s z : ℂ) (hs : ‖s‖ = 1) (hz : z ≠ 0)
    (hadd : z + s ≠ 0) : conj (crossingMark s (reflect z)) = crossingMark s z := by
  have hs0 : s ≠ 0 := by
    intro e
    simp [e] at hs
  have hsc : conj s * s = 1 := by
    rw [Complex.conj_mul', hs]
    norm_num
  have hc : conj s = s⁻¹ := by
    apply mul_right_cancel₀ hs0
    rw [hsc, inv_mul_cancel₀ hs0]
  have hinv : z⁻¹ + s⁻¹ ≠ 0 := by
    intro e
    apply hadd
    field_simp [hz, hs0] at e
    linear_combination e
  simp only [crossingMark, reflect, map_div₀, map_mul, map_sub, map_add, map_inv₀,
    conj_conj, conj_I, map_ofNat, hc]
  have hsum : s + z ≠ 0 := by simpa only [add_comm] using hadd
  (field_simp [hz, hs0, hadd, hinv, hsum]; ring)
theorem objective_third_eq_zero {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T) (hmax : IsLocalMax P.objective t)
    (h₂ : iteratedDeriv 2 P.objective t = 0) :
    iteratedDeriv 3 P.objective t = 0 := by
  let f := P.objective
  have hSmooth : ContDiffOn ℝ ∞ f P.T :=
    AtomicCoefficientSmooth.contDiffOn_objective_along P.n P.smooth
  have hAt : ContDiffAt ℝ ∞ f t := hSmooth.contDiffAt (P.timeOpen.mem_nhds ht)
  have h₁ : deriv f t = 0 := hmax.deriv_eq_zero
  obtain ⟨l, u, ⟨hlt, htu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (P.timeOpen.mem_nhds ht)
  let S := Ioo l u
  have hS : t ∈ S := ⟨hlt, htu⟩
  have hS' : S ∈ 𝓝 t := isOpen_Ioo.mem_nhds hS
  have hjet (k : ℕ) : iteratedDerivWithin k f S t = iteratedDeriv k f t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo l u)
      (contDiffAt_infty.mp hAt k) hS
  let a := iteratedDeriv 3 f t / 6
  have hpol (x : ℝ) : taylorWithinEval f 3 S t x = f t + a * (x - t)^3 := by
    rw [taylor_within_apply]
    simp only [hjet, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
      iteratedDeriv_one, h₁, show iteratedDeriv 2 f t = 0 from h₂, smul_eq_mul, mul_zero,
      add_zero, pow_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul]
    dsimp [a]
    ring
  have hq := Real.taylor_tendsto (convex_Ioo l u) hS
    ((contDiffOn_infty.mp hSmooth 3).mono hsub)
  let q (x : ℝ) := (f x - f t) / (x - t)^3
  have hlim (V : Set ℝ) (hneq : ∀ᶠ x in 𝓝[V] t, x ≠ t) : Tendsto q (𝓝[V] t) (𝓝 a) := by
    have hq' := hq.mono_left (nhdsWithin_le_of_mem (mem_nhdsWithin_of_mem_nhds hS') :
      𝓝[V] t ≤ 𝓝[S] t)
    have hplus := hq'.add (tendsto_const_nhds (x := a))
    simp only [zero_add] at hplus
    apply hplus.congr'
    filter_upwards [hneq] with x hx
    dsimp [q]
    rw [hpol, show f x - (f t + a*(x-t)^3) = (f x-f t) - a*(x-t)^3 by ring,
      sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 3 (sub_ne_zero.mpr hx)), sub_add_cancel]
  have hright : Tendsto q (𝓝[>] t) (𝓝 a) :=
    hlim (Ioi t) ((show ∀ᶠ x in 𝓝[>] t, x ∈ Ioi t from self_mem_nhdsWithin).mono
      (fun _ hx => ne_of_gt (show t < _ from hx)))
  have hleft : Tendsto q (𝓝[<] t) (𝓝 a) :=
    hlim (Iio t) ((show ∀ᶠ x in 𝓝[<] t, x ∈ Iio t from self_mem_nhdsWithin).mono
      (fun _ hx => ne_of_lt (show _ < t from hx)))
  have hmax' : ∀ᶠ x in 𝓝 t, f x ≤ f t := hmax
  have hle : a ≤ 0 := le_of_tendsto hright (by
    filter_upwards [hmax'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx ht'
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
      (pow_nonneg (sub_nonneg.mpr (le_of_lt (show t < x from ht'))) _))
  have hge : 0 ≤ a := ge_of_tendsto hleft (by
    filter_upwards [hmax'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx ht'
    have hsub : x - t < 0 := sub_neg.mpr (show x < t from ht')
    have hpow : (x-t)^3 ≤ 0 := by
      rw [pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hsub.le
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hx) hpow)
  have hz : a = 0 := le_antisymm hle hge
  dsimp [a] at hz
  linarith
def initialR {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) (z : ℂ) : ℂ :=
  (I * z / (n : ℂ) * deriv (variation n p) z) / phaseDeriv n p z
theorem analytic_slope {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι)
    {z : ℂ} (hoff : ∀ i, site (p.1 i) ≠ z) :
    AnalyticAt ℂ (phaseDeriv n p) z := by
  unfold phaseDeriv
  refine analyticAt_const.add (analyticAt_id.div_const.mul ?_)
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.div ((analyticAt_const.sub analyticAt_id).pow _)
    (pow_ne_zero _ (sub_ne_zero.mpr (hoff i)))
def stationaryData {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : PairedPath ι σ) (t : ℝ) (D : Geometry P t)
    (hMax : NormalizedGlobalMaximizer P.n (diskFunction (P.α t)))
    (hMass : ∀ i, 0 < (P.α t).2 i) : StationaryData P t where
  toGeometry := D
  V := fun _ => variation P.n (P.α t)
  R := fun _ => initialR P.n (P.α t)
  regularV k z hz :=
    (StationaryPhaseFlow.analyticAt_variation P.n (P.α t)
      (fun e => P.omitZero k (e ▸ hz))).differentiableAt.differentiableWithinAt
  regularR k z hz hp :=
    (((analyticAt_const.mul analyticAt_id).div_const).mul
      (StationaryPhaseFlow.analyticAt_variation P.n (P.α t)
        (fun e => P.omitZero k (e ▸ hz))).deriv).div
      (analytic_slope P.n (P.α t) (D.offAtom k _ hz)) (D.slopeNonzero k _ hz hp)
  stationary k z hz := stationary_slice P.n P.hn (P.α t) hMax hMass
    (fun e => P.omitZero k (e ▸ hz)) (D.offAtom k z hz)
  angularV k z hz hp := by
    unfold initialR
    rw [mul_comm (phaseDeriv P.n (P.α t) z), div_mul_cancel₀ _ (D.slopeNonzero k z hz hp)]
  reflectV _ z _ := reflected_variation P.n (P.α t) z
theorem exists_marked_path {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    (c : Contour) (hc : c.radius < ‖c.center‖) (hpos : 0 < c.radius)
    (m : ℂ → ℂ) (hM : AnalyticOnNhd ℂ m (closedBall c.center c.radius))
    (hSafe : Safe (fun _ : Unit => c) n p) :
    ∃ P : PairedPath ι Unit, P.n = n ∧ P.C () = c ∧ P.mark () = m ∧
      P.α 0 = p ∧ 0 ∈ P.T ∧ (∀ t ∈ P.T, Admissible (diskFunction (P.α t))) := by
  let C : Unit → Contour := fun _ => c
  let M : Unit → ℂ → ℂ := fun _ => m
  have hCont : ContinuousOn (m) (sphere c.center c.radius) :=
    fun z hz => (hM z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  let G (k : Unit) : OnContour (C k) :=
    ⟨fun z => m z, continuousOn_iff_continuous_restrict.mp hCont⟩
  have h0 : (0 : ℂ) ∉ closedBall c.center c.radius := by
    simpa only [mem_closedBall, dist_zero_left] using hc.not_ge
  obtain ⟨r, hr, hr1, hExt, hReflect, hSource⟩ := exists_inner_radius c hc
  obtain ⟨P, hN, hC, hMark, hP, ht, hAdm, _⟩ := PhysicalAdmissiblePath.exists_path
    n hn C G M (fun _ _ => rfl) (fun _ => hM.differentiableOn) (fun _ => hpos)
    (fun _ => h0) r hr hr1 (fun w hw _ => hExt w hw) (fun w hw _ => hReflect w hw)
    (fun k θ _ => hSource _ (ActualCoefficientVariation.sourcePoint (C k) θ).property)
    p hSafe hMass hSite
  exact ⟨P, hN, congrFun hC (), congrFun hMark (), hP, ht, hAdm⟩
theorem exists_crossing_path {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    (c : Contour) (hc : c.radius < ‖c.center‖) (hpos : 0 < c.radius)
    (s : ℂ) (hns : ∀ z ∈ closedBall c.center c.radius, z + s ≠ 0)
    (hSafe : Safe (fun _ : Unit => c) n p) :
    ∃ P : PairedPath ι Unit, P.n = n ∧ P.C () = c ∧ P.mark () = crossingMark s ∧
      P.α 0 = p ∧ 0 ∈ P.T ∧ (∀ t ∈ P.T, Admissible (diskFunction (P.α t))) := by
  exact exists_marked_path n hn p hMass hSite c hc hpos (crossingMark s)
    (fun z hz => analyticAt_crossingMark s (hns z hz)) hSafe
theorem cubic_residue_real_eq_zero {ι : Type*} [Fintype ι]
    (P : PairedPath ι Unit) {t : ℝ} (ht : t ∈ P.T) (D : Geometry P t)
    (hMax : NormalizedGlobalMaximizer P.n (diskFunction (P.α t)))
    (hMass : ∀ i, 0 < (P.α t).2 i)
    (hAdm : ∀ u ∈ P.T, Admissible (diskFunction (P.α u)))
    (hs : ‖D.pole ()‖ = 1) (hsr : reflect (D.pole ()) = D.pole ())
    (hmark : P.mark () = crossingMark (D.pole ()))
    (href : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      reflect z ∈ closedBall (P.C ()).center (P.C ()).radius)
    (hns : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius, z + D.pole () ≠ 0)
    (U R₁ L : ℂ → ℂ)
    (hU : AnalyticOnNhd ℂ U (closedBall (P.C ()).center (P.C ()).radius))
    (hUn : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius, U z ≠ 0)
    (hR₁ : AnalyticOnNhd ℂ R₁ (closedBall (P.C ()).center (P.C ()).radius))
    (hL : AnalyticOnNhd ℂ L (closedBall (P.C ()).center (P.C ()).radius))
    (hd : ∀ z ∈ sphere (P.C ()).center (P.C ()).radius,
      phaseDeriv P.n (P.α t) z = (z - D.pole ())^2 * U z)
    (hR : ∀ z ∈ sphere (P.C ()).center (P.C ()).radius,
      (z - D.pole ())^2 * deriv (initialR P.n (P.α t)) z = R₁ z)
    (hLr : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius, z ≠ D.pole () →
      L z = (2 * P.mark () z) * initialR P.n (P.α t) z) :
    ((I / (D.pole () + D.pole ()))^3 * R₁ (D.pole ()) /
      ((2 * (P.n : ℂ)) * U (D.pole ()))).re = 0 := by
  let S := stationaryData P t D hMax hMass
  let g₁ (z : ℂ) := I / (z + D.pole ())
  have hA (k : Unit) : AnalyticOnNhd ℂ (P.mark k) (closedBall (P.C k).center (P.C k).radius) := by
    cases k
    rw [hmark]
    exact fun z hz => analyticAt_crossingMark (D.pole ()) (hns z hz)
  have hV (k : Unit) : AnalyticOnNhd ℂ (S.V k) (closedBall (P.C k).center (P.C k).radius) := by
    intro z hz
    exact StationaryPhaseFlow.analyticAt_variation P.n (P.α t) (fun e => P.omitZero k (e ▸ hz))
  have hreal (k : Unit) (z : ℂ) (hz : z ∈ closedBall (P.C k).center (P.C k).radius) :
      conj (P.mark k (reflect z)) = P.mark k z := by
    cases k
    rw [hmark]
    exact crossingMark_reflected _ _ hs (fun e => P.omitZero () (e ▸ hz)) (hns z hz)
  have hGR (k : Unit) (z : ℂ) (hz : z ∈ closedBall (P.C k).center (P.C k).radius)
      (hp : z ≠ S.pole k) :
      L z = (P.mark k z + conj (P.mark k (reflect z))) * S.R k z := by
    cases k
    rw [hreal () z hz]
    simpa [two_mul, S, stationaryData] using hLr z hz hp
  obtain ⟨E⟩ := nonempty_firstQuotientExtension P ht S (fun k => by cases k; exact hsr)
    hA hV (fun k => by cases k; exact href) (fun _ => L)
    (fun k => by cases k; exact hL) hGR
  have h₂ := objective_second_eq_zero P ht S E
  have h₃ := objective_third_eq_zero P ht (isLocalMax_objective P ht hMax hAdm) h₂
  have hC := SameDiskResidue.cubic_at_double_phase_poles P ht S hA
    (fun k => by cases k; exact href) hreal E (fun _ => U) (fun _ => g₁)
    (fun _ => R₁) (fun _ => L)
    (fun k => by cases k; exact hU) (fun k => by cases k; exact hUn)
    (fun k => by
      cases k
      exact fun z hz => analyticAt_const.div (analyticAt_id.add analyticAt_const) (hns z hz))
    (fun k => by cases k; exact hR₁) (fun k => by cases k; exact hL)
    (fun k => by cases k; exact hd)
    (fun k z _ => by cases k; rw [hmark]; exact crossingMark_factor _ _)
    (fun k => by cases k; exact hR)
    (fun k z hz => by
      cases k
      exact (hLr z (sphere_subset_closedBall hz)
        (fun e => (ne_of_lt (D.poleInterior ())) (e ▸ hz))).symm)
  rw [h₃, Fintype.sum_unique] at hC
  exact hC.symm
theorem cubic_simple_factor_real_eq_zero {ι : Type*} [Fintype ι]
    (P : PairedPath ι Unit) {t : ℝ} (ht : t ∈ P.T) (D : Geometry P t)
    (hMax : NormalizedGlobalMaximizer P.n (diskFunction (P.α t)))
    (hMass : ∀ i, 0 < (P.α t).2 i)
    (hAdm : ∀ u ∈ P.T, Admissible (diskFunction (P.α u)))
    (hs : ‖D.pole ()‖ = 1) (hsr : reflect (D.pole ()) = D.pole ())
    (hmark : P.mark () = crossingMark (D.pole ()))
    (href : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      reflect z ∈ closedBall (P.C ()).center (P.C ()).radius)
    (hns : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius, z + D.pole () ≠ 0)
    (U K : ℂ → ℂ)
    (hU : AnalyticOnNhd ℂ U (closedBall (P.C ()).center (P.C ()).radius))
    (hUn : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius, U z ≠ 0)
    (hK : AnalyticOnNhd ℂ K (closedBall (P.C ()).center (P.C ()).radius))
    (hd : ∀ z ∈ sphere (P.C ()).center (P.C ()).radius,
      phaseDeriv P.n (P.α t) z = (z - D.pole ())^2 * U z)
    (hquot : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius, z ≠ D.pole () →
      initialR P.n (P.α t) =ᶠ[𝓝 z] fun w => K w / (w - D.pole ())) :
    ((I / (D.pole () + D.pole ()))^3 * (-K (D.pole ())) /
      ((2 * (P.n : ℂ)) * U (D.pole ()))).re = 0 := by
  let s := D.pole ()
  let L (z : ℂ) := (I / (z + s)) * K z
  let R₁ (z : ℂ) := (z - s) * deriv K z - K z
  have hL : AnalyticOnNhd ℂ L (closedBall (P.C ()).center (P.C ()).radius) := by
    intro z hz
    exact (analyticAt_const.div (analyticAt_id.add analyticAt_const) (hns z hz)).mul (hK z hz)
  have hR₁ : AnalyticOnNhd ℂ R₁ (closedBall (P.C ()).center (P.C ()).radius) := by
    intro z hz
    exact ((analyticAt_id.sub analyticAt_const).mul (hK z hz).deriv).sub (hK z hz)
  have hR (z : ℂ) (hz : z ∈ sphere (P.C ()).center (P.C ()).radius) :
      (z - s)^2 * deriv (initialR P.n (P.α t)) z = R₁ z := by
    have hp : z ≠ s := fun e => (ne_of_lt (D.poleInterior ())) (e ▸ hz)
    have he := (hquot z (sphere_subset_closedBall hz) hp).deriv_eq
    have hD : HasDerivAt (fun w : ℂ => w - s) 1 z := (hasDerivAt_id z).sub_const s
    rw [he, ((hK z (sphere_subset_closedBall hz)).differentiableAt.hasDerivAt.fun_div
      hD (sub_ne_zero.mpr hp)).deriv]
    dsimp [R₁]
    field_simp [sub_ne_zero.mpr hp]
  have hLr (z : ℂ) (hz : z ∈ closedBall (P.C ()).center (P.C ()).radius) (hp : z ≠ s) :
      L z = (2 * P.mark () z) * initialR P.n (P.α t) z := by
    rw [hmark, crossingMark_factor, (hquot z hz hp).eq_of_nhds]
    change (I/(z+s))*K z = ((z-s)*(I/(z+s))) * (K z/(z-s))
    field_simp [sub_ne_zero.mpr hp, show z + s ≠ 0 from hns z hz]
  have hC := cubic_residue_real_eq_zero P ht D hMax hMass hAdm hs hsr hmark href hns
    U R₁ L hU hUn hR₁ hL hd hR hLr
  simpa [R₁, s] using hC
theorem initialR_reflected {ι : Type*} [Fintype ι] (n : ℕ) (hn : n ≠ 0)
    (p : Shape ι) {z : ℂ} (hz : z ≠ 0) (ha : ∀ i, site (p.1 i) ≠ z) :
    conj (initialR n p (reflect z)) = initialR n p z := by
  have hzr : reflect z ≠ 0 := by
    simp [reflect, hz]
  have hV : ReflectedProjector.sharp (variation n p) = variation n p :=
    funext (reflected_variation n p)
  have haV := angular_deriv_sharp (Q := variation n p) hn hz
    (StationaryPhaseFlow.analyticAt_variation n p hzr).differentiableAt
  rw [hV] at haV
  change _ = conj (I * reflect z / (n : ℂ) * deriv (variation n p) (reflect z)) at haV
  unfold initialR
  rw [map_div₀, phaseDeriv_reflect n p hz ha, conj_conj, ← haV]
theorem simple_coefficient_eq_zero {s K U n : ℂ}
    (hs : ‖s‖ = 1) (hU : U ≠ 0) (hn : n ≠ 0) (hnr : conj n = n)
    (hKrel : K = -s^2 * conj K) (hUrel : conj U = s^4 * U)
    (hzero : (((I / (s+s))^3 * (-K)) / ((2*n)*U)).re = 0) :
    K = 0 := by
  have hs0 : s ≠ 0 := by intro e; simp [e] at hs
  have hs2 : s + s ≠ 0 := by
    intro e
    exact hs0 (by linear_combination (1/2 : ℂ) * e)
  have hsc : conj s * s = 1 := by
    rw [Complex.conj_mul', hs]
    norm_num
  have hsi : conj s = s⁻¹ := by
    apply mul_right_cancel₀ hs0
    rw [hsc, inv_mul_cancel₀ hs0]
  let g : ℂ := I / (s+s)
  have hg0 : g ≠ 0 := div_ne_zero I_ne_zero hs2
  have hgc : conj g = -s^2 * g := by
    simp only [g, map_div₀, map_add, conj_I, hsi]
    have he : s⁻¹ + s⁻¹ ≠ 0 := by
      intro e
      exact (inv_ne_zero hs0) (by linear_combination (1/2 : ℂ) * e)
    field_simp [hs0, hs2, he]
  have hKc : conj K = -K / s^2 := by
    apply (eq_div_iff (pow_ne_zero _ hs0)).mpr
    linear_combination hKrel
  let X := -(g*K) * ((g^2/U) / (2*n))
  have hre : X.re = 0 := by
    convert hzero using 1
    dsimp [X, g]
    ring
  have hX : conj X = X := by
    simp only [X, map_neg, map_mul, map_div₀, map_pow, map_ofNat, hgc, hKc, hUrel, hnr]
    field_simp [hs0, hU, hn]
  have he : X = 0 := by
    apply Complex.ext
    · simpa using hre
    · have hi := congrArg Complex.im hX
      simp only [Complex.conj_im] at hi
      simp only [Complex.zero_im]
      linarith
  by_contra hk
  exact (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hg0 hk))
    (div_ne_zero (div_ne_zero (pow_ne_zero _ hg0) hU) (mul_ne_zero (by norm_num) hn))) he
theorem leading_coefficients_reflected {ι : Type*} [Fintype ι] {n : ℕ} (hn : n ≠ 0)
    (p : Shape ι) {c : Contour} {s : ℂ} (hs : ‖s‖ = 1) (hsr : reflect s = s)
    (hinside : s ∈ ball c.center c.radius)
    (href : ∀ z ∈ ball c.center c.radius, reflect z ∈ ball c.center c.radius)
    (h0 : (0 : ℂ) ∉ closedBall c.center c.radius)
    (ha : ∀ z ∈ closedBall c.center c.radius, ∀ i, site (p.1 i) ≠ z)
    {U K : ℂ → ℂ} (hU : ContinuousAt U s) (hK : ContinuousAt K s)
    (hd : ∀ z ∈ ball c.center c.radius, phaseDeriv n p z = (z-s)^2 * U z)
    (hR : ∀ z ∈ ball c.center c.radius, z ≠ s → initialR n p z = K z / (z-s)) :
    K s = -s^2 * conj (K s) ∧ conj (U s) = s^4 * U s := by
  have hs0 : s ≠ 0 := fun e => h0 (e ▸ ball_subset_closedBall hinside)
  have hsc : conj s * s = 1 := by
    rw [Complex.conj_mul', hs]
    norm_num
  have hsi : conj s = s⁻¹ := by
    apply mul_right_cancel₀ hs0
    rw [hsc, inv_mul_cancel₀ hs0]
  have hRef : ContinuousAt reflect s := by
    unfold reflect
    exact continuous_star.continuousAt.inv₀ (by simpa using hs0)
  have hcr : Tendsto reflect (𝓝 s) (𝓝 s) := by simpa only [hsr] using hRef.tendsto
  have hConjK : Tendsto (fun z : ℂ => conj (K (reflect z))) (𝓝 s) (𝓝 (conj (K s))) :=
    (Complex.continuous_conj.continuousAt (x := K s)).tendsto.comp
      (hK.tendsto.comp (f := reflect) hcr)
  have hFac : Tendsto (fun z : ℂ => -(z*s)) (𝓝 s) (𝓝 (-(s*s))) :=
    (((continuousAt_id (x := s)).mul continuousAt_const).neg).tendsto
  have hA : Tendsto (fun z : ℂ => -(z*s) * conj (K (reflect z))) (𝓝 s)
      (𝓝 (-(s*s) * conj (K s))) := hFac.mul hConjK
  have hB : Tendsto (fun z : ℂ => (z*s)^2 * U z) (𝓝 s) (𝓝 ((s*s)^2 * U s)) :=
    ((continuousAt_id.mul continuousAt_const).pow _).mul hU
  have hUref : Tendsto (fun z => conj (U (reflect z))) (𝓝 s) (𝓝 (conj (U s))) :=
    (Complex.continuous_conj.continuousAt (x := U s)).tendsto.comp (hU.tendsto.comp (f := reflect) hcr)
  have hE : ∀ᶠ z in 𝓝[≠] s,
      K z = -(z*s) * conj (K (reflect z)) ∧ conj (U (reflect z)) = (z*s)^2 * U z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hinside),
      self_mem_nhdsWithin (s := ({s} : Set ℂ)ᶜ) (a := s)] with z hz hp
    have hp' : z ≠ s := hp
    have hz0 : z ≠ 0 := fun e => h0 (e ▸ ball_subset_closedBall hz)
    have hdz := sub_ne_zero.mpr hp'
    have hzr := href z hz
    have hpr : reflect z ≠ s := by
      intro e
      exact hp' (by simpa only [reflect_reflect, hsr] using congrArg reflect e)
    have hsRel : conj (reflect z - s) = -(z-s)/(z*s) := by
      simp only [reflect, map_sub, map_inv₀, conj_conj, hsi]
      field_simp [hs0, hz0]
      ring
    constructor
    · have hq := initialR_reflected n hn p hz0 (ha z (ball_subset_closedBall hz))
      rw [hR _ hzr hpr, hR _ hz hp', map_div₀, hsRel] at hq
      have he : (-(z-s)/(z*s)) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hdz) (mul_ne_zero hz0 hs0)
      calc
        K z = (conj (K (reflect z)) / (-(z-s)/(z*s))) * (z-s) :=
          ((eq_div_iff hdz).mp hq).symm
        _ = -(z*s) * conj (K (reflect z)) := by
          field_simp [he, hs0, hz0, hdz]
    · have hq := congrArg conj (phaseDeriv_reflect n p hz0 (ha z (ball_subset_closedBall hz)))
      rw [conj_conj, hd _ hzr, hd z hz, map_mul, map_pow, hsRel] at hq
      field_simp [hz0, hs0] at hq
      simpa only [mul_pow] using hq
  have hK' : K s = -(s*s) * conj (K s) :=
    tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] s)
      (hK.mono_left nhdsWithin_le_nhds) (hA.mono_left nhdsWithin_le_nhds)
      (hE.mono (fun _ he => he.1))
  have hU' : conj (U s) = (s*s)^2 * U s :=
    tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] s)
      (hUref.mono_left nhdsWithin_le_nhds) (hB.mono_left nhdsWithin_le_nhds)
      (hE.mono (fun _ he => he.2))
  constructor
  · simpa only [pow_two] using hK'
  · convert hU' using 1
    ring
theorem simple_pole_coefficient_eq_zero {ι : Type*} [Fintype ι]
    (P : PairedPath ι Unit) {t : ℝ} (ht : t ∈ P.T) (D : Geometry P t)
    (hMax : NormalizedGlobalMaximizer P.n (diskFunction (P.α t)))
    (hMass : ∀ i, 0 < (P.α t).2 i)
    (hAdm : ∀ u ∈ P.T, Admissible (diskFunction (P.α u)))
    (hs : ‖D.pole ()‖ = 1) (hsr : reflect (D.pole ()) = D.pole ())
    (hmark : P.mark () = crossingMark (D.pole ()))
    (href : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      reflect z ∈ closedBall (P.C ()).center (P.C ()).radius)
    (hns : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius, z + D.pole () ≠ 0)
    (U K : ℂ → ℂ)
    (hU : AnalyticOnNhd ℂ U (closedBall (P.C ()).center (P.C ()).radius))
    (hUn : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius, U z ≠ 0)
    (hK : AnalyticOnNhd ℂ K (closedBall (P.C ()).center (P.C ()).radius))
    (hd : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      phaseDeriv P.n (P.α t) z = (z - D.pole ())^2 * U z)
    (hquot : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius, z ≠ D.pole () →
      initialR P.n (P.α t) =ᶠ[𝓝 z] fun w => K w / (w - D.pole ())) :
    K (D.pole ()) = 0 := by
  have hcl := ball_subset_closedBall (D.poleInterior ())
  obtain ⟨hKr, hUr⟩ := leading_coefficients_reflected P.hn (P.α t) hs hsr
    (D.poleInterior ()) (D.sameDisk ()) (P.omitZero ()) (D.offAtom ())
    (hU _ hcl).continuousAt (hK _ hcl).continuousAt
    (fun z hz => hd z (ball_subset_closedBall hz))
    (fun z hz hp => (hquot z (ball_subset_closedBall hz) hp).eq_of_nhds)
  have hzero := cubic_simple_factor_real_eq_zero P ht D hMax hMass hAdm hs hsr hmark href hns
    U K hU hUn hK (fun z hz => hd z (sphere_subset_closedBall hz)) hquot
  exact simple_coefficient_eq_zero hs (hUn _ hcl) (Nat.cast_ne_zero.mpr P.hn)
    (by simp) hKr hUr hzero
theorem objective_second_folded_integral {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T) (D : StationaryData P t)
    (hA : ∀ k, AnalyticOnNhd ℂ (P.mark k) (closedBall (P.C k).center (P.C k).radius))
    (hV : ∀ k, AnalyticOnNhd ℂ (D.V k) (closedBall (P.C k).center (P.C k).radius))
    (href : ∀ k z, z ∈ closedBall (P.C k).center (P.C k).radius →
      reflect z ∈ closedBall (P.C k).center (P.C k).radius)
    (hreal : ∀ k z, z ∈ closedBall (P.C k).center (P.C k).radius →
      conj (P.mark k (reflect z)) = P.mark k z) :
    iteratedDeriv 2 P.objective t =
      ∑ k, ((2 * (Real.pi : ℂ) * I)⁻¹ *
        (∮ z in C((P.C k).center, (P.C k).radius),
          (I / (2*z)) * (2 * P.mark k z)^2 * D.R k z)).re := by
  unfold PairedPath.objective
  rw [iteratedDeriv_objective_eq_contour P.G P.hn P.timeOpen ht
      P.smooth P.ode P.safe P.rpos P.rlt P.mark P.trace P.hol P.pos P.omitZero P.exterior
      P.reflectedExterior P.insideSources 1]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨J, hJ, hj⟩ := exists_folded_contact_quotient P ht D.toGeometry k (hA k) (href k)
  let E (z : ℂ) := (I / z) * P.mark k z * J z *
    ((I * z / (P.n : ℂ)) * deriv (D.V k) z)
  let F (z : ℂ) := (I / (2*z)) * (2 * P.mark k z)^2 * D.R k z
  have hz0 (z : ℂ) (hz : z ∈ closedBall (P.C k).center (P.C k).radius) : z ≠ 0 :=
    fun e => P.omitZero k (e ▸ hz)
  have hp (z : ℂ) (hz : z ∈ sphere (P.C k).center (P.C k).radius) : z ≠ D.pole k :=
    fun e => (ne_of_lt (D.poleInterior k)) (e ▸ hz)
  have hE : DifferentiableOn ℂ E (closedBall (P.C k).center (P.C k).radius) := by
    intro z hz
    have ha : AnalyticAt ℂ (fun w : ℂ => I * w / (P.n : ℂ)) z :=
      (analyticAt_const.mul analyticAt_id).div_const
    exact (((((analyticAt_const.div analyticAt_id (hz0 z hz)).mul (hA k z hz)).mul
      (hJ z hz)).mul (ha.mul (hV k z hz).deriv))).differentiableAt.differentiableWithinAt
  have hF : ContinuousOn F (sphere (P.C k).center (P.C k).radius) := by
    intro z hz
    have hc := sphere_subset_closedBall hz
    have ha : AnalyticAt ℂ F z :=
      ((analyticAt_const.div (analyticAt_const.mul analyticAt_id)
        (mul_ne_zero (by norm_num) (hz0 z hc))).mul
        (((analyticAt_const.mul (hA k z hc)).pow 2))).mul (D.regularR k hc (hp z hz))
    exact ha.continuousAt.continuousWithinAt
  have he : EqOn (timeDeriv (fun s z => pairedNumerator P.n (P.α s) (P.mark k) z /
      phaseDeriv P.n (P.α s) z) t 1) (fun z => F z + E z)
        (sphere (P.C k).center (P.C k).radius) := by
    intro z hz
    have hc := sphere_subset_closedBall hz
    have hp' := hp z hz
    have hb := (div_eq_iff (D.slopeNonzero k z hc hp')).mp (hj z hc hp')
    rw [hreal k z hc] at hb
    rw [PhysicalCubicResidue.timeJet_paired_eq_spatial, iteratedDeriv_one,
      (hasDerivAt_quotient_stationary P ht D k hc hp').deriv]
    dsimp [F, E]
    rw [D.angularV k z hc hp']
    have hscale : I / (2 * z) * (2 * P.mark k z)^2 =
        I / z * P.mark k z * (P.mark k z + P.mark k z) := by
      field_simp [hz0 z hc]
      ring
    rw [hscale]
    linear_combination (I / z * P.mark k z * D.R k z) * hb
  rw [circleIntegral.integral_congr (P.C k).nonneg he,
    circleIntegral.integral_add (hF.circleIntegrable (P.C k).nonneg)
      ((hE.continuousOn.mono sphere_subset_closedBall).circleIntegrable (P.C k).nonneg),
    (hE.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero (P.C k).nonneg,
    add_zero]
theorem objective_second_nonpos {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T) (hmax : IsLocalMax P.objective t) :
    iteratedDeriv 2 P.objective t ≤ 0 := by
  let f := P.objective
  have hSmooth : ContDiffOn ℝ ∞ f P.T :=
    AtomicCoefficientSmooth.contDiffOn_objective_along P.n P.smooth
  have hAt : ContDiffAt ℝ ∞ f t := hSmooth.contDiffAt (P.timeOpen.mem_nhds ht)
  have h₁ : deriv f t = 0 := hmax.deriv_eq_zero
  obtain ⟨l, u, ⟨hlt, htu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (P.timeOpen.mem_nhds ht)
  let S := Ioo l u
  have hS : t ∈ S := ⟨hlt, htu⟩
  have hS' : S ∈ 𝓝 t := isOpen_Ioo.mem_nhds hS
  have hjet (k : ℕ) : iteratedDerivWithin k f S t = iteratedDeriv k f t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo l u)
      (contDiffAt_infty.mp hAt k) hS
  let a := iteratedDeriv 2 f t / 2
  have hpol (x : ℝ) : taylorWithinEval f 2 S t x = f t + a * (x - t)^2 := by
    rw [taylor_within_apply]
    simp only [hjet, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
      iteratedDeriv_one, h₁, smul_eq_mul, mul_zero, add_zero, pow_zero, Nat.factorial,
      Nat.cast_one, Nat.cast_mul]
    dsimp [a]
    ring
  have hq := Real.taylor_tendsto (convex_Ioo l u) hS
    ((contDiffOn_infty.mp hSmooth 2).mono hsub)
  let q (x : ℝ) := (f x - f t) / (x - t)^2
  have hlim : Tendsto q (𝓝[>] t) (𝓝 a) := by
    have hq' := hq.mono_left (nhdsWithin_le_of_mem (mem_nhdsWithin_of_mem_nhds hS') :
      𝓝[>] t ≤ 𝓝[S] t)
    have hplus := hq'.add (tendsto_const_nhds (x := a))
    simp only [zero_add] at hplus
    apply hplus.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi t) (a := t)] with x hx
    dsimp [q]
    have hx' : t < x := hx
    rw [hpol, show f x - (f t + a*(x-t)^2) = (f x-f t) - a*(x-t)^2 by ring,
      sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt hx'))),
      sub_add_cancel]
  have hmax' : ∀ᶠ x in 𝓝 t, f x ≤ f t := hmax
  have hle : a ≤ 0 := le_of_tendsto hlim (by
    filter_upwards [hmax'.filter_mono nhdsWithin_le_nhds] with x hx
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sq_nonneg _))
  dsimp [a] at hle
  linarith
end Krzyz.Proofs.SameDiskMaximizer
end Replay_SameDiskMaximizer
noncomputable section Replay_SameDiskQuadratic
namespace Krzyz.Proofs.SameDiskQuadratic
open Complex Filter Metric Set AtomMotion ContourAtomMotion ContourReflection
open PhysicalCubic SameDiskTransport SameDiskMaximizer AtomicReflectedEvolution
open scoped Topology ComplexConjugate
theorem quadratic_mark_affine (c : Contour) (s : ℂ)
    (hsi : s ∈ ball c.center c.radius)
    (h0 : (0 : ℂ) ∉ closedBall c.center c.radius)
    (hns : ∀ z ∈ closedBall c.center c.radius, z + s ≠ 0)
    {R K : ℂ → ℂ}
    (hK : AnalyticOnNhd ℂ K (closedBall c.center c.radius))
    (hRK : ∀ z ∈ sphere c.center c.radius, R z = K z / (z - s)^2)
    (a : ℝ) :
    ((2 * (Real.pi : ℂ) * I)⁻¹ *
      (∮ z in C(c.center,c.radius), (I / (2*z)) *
        (1 + (a : ℂ) * (2 * crossingMark s z))^2 * R z)).re =
    ((2 * (Real.pi : ℂ) * I)⁻¹ *
      (∮ z in C(c.center,c.radius), (I / (2*z)) * R z)).re +
      a * (-K s / (s * (s+s))).re := by
  let F (z : ℂ) := (I / (2*z)) * R z
  let L (z : ℂ) := -K z / (z * (z+s))
  let H (z : ℂ) := (I / (2*z)) * (I / (z+s))^2 * K z
  have hzn (z : ℂ) (hz : z ∈ closedBall c.center c.radius) : z ≠ 0 :=
    fun e => h0 (e ▸ hz)
  have hzp (z : ℂ) (hz : z ∈ sphere c.center c.radius) : z - s ≠ 0 :=
    sub_ne_zero.mpr (fun e => (ne_of_lt hsi) (e ▸ hz))
  have hL : AnalyticOnNhd ℂ L (closedBall c.center c.radius) := by
    intro z hz
    exact (hK z hz).neg.div (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
      (mul_ne_zero (hzn z hz) (hns z hz))
  have hH : AnalyticOnNhd ℂ H (closedBall c.center c.radius) := by
    intro z hz
    exact (((analyticAt_const.div (analyticAt_const.mul analyticAt_id)
      (mul_ne_zero (by norm_num) (hzn z hz))).mul
      ((analyticAt_const.div (analyticAt_id.add analyticAt_const) (hns z hz)).pow 2))).mul (hK z hz)
  have hIntF : CircleIntegrable F c.center c.radius := by
    refine ContinuousOn.circleIntegrable c.nonneg ?_
    intro z hz
    have hc := sphere_subset_closedBall hz
    have hFoo : AnalyticAt ℂ (fun w => (I / (2*w)) * (K w / (w-s)^2)) z :=
      (analyticAt_const.div (analyticAt_const.mul analyticAt_id)
        (mul_ne_zero (by norm_num) (hzn z hc))).mul
        ((hK z hc).div ((analyticAt_id.sub analyticAt_const).pow 2) (pow_ne_zero _ (hzp z hz)))
    exact hFoo.continuousAt.continuousWithinAt.congr (fun w hw => by simp [F, hRK w hw])
      (by simp [F, hRK z hz])
  let B (z : ℂ) := (z-s)⁻¹ * L z
  have hIntB : CircleIntegrable B c.center c.radius :=
    (((continuousOn_id.sub continuousOn_const).inv₀ hzp).mul
      (hL.continuousOn.mono sphere_subset_closedBall)).circleIntegrable c.nonneg
  have hIntH : CircleIntegrable H c.center c.radius :=
    (hH.continuousOn.mono sphere_subset_closedBall).circleIntegrable c.nonneg
  have haB : CircleIntegrable (fun z => (a : ℂ) * B z) c.center c.radius := by
    simpa only [smul_eq_mul] using (hIntB.const_fun_smul (a := (a : ℂ)))
  have haH : CircleIntegrable (fun z => (a : ℂ)^2 * H z) c.center c.radius := by
    simpa only [smul_eq_mul] using (hIntH.const_fun_smul (a := (a : ℂ)^2))
  have he : EqOn (fun z => (I / (2*z)) *
      (1 + (a : ℂ) * (2 * crossingMark s z))^2 * R z)
      (fun z => F z + (a : ℂ) * B z + (a : ℂ)^2 * H z) (sphere c.center c.radius) := by
    intro z hz
    have hc := sphere_subset_closedBall hz
    dsimp [F, B, L, H]
    rw [crossingMark_factor, hRK z hz]
    field_simp [hzn z hc, hns z hc, hzp z hz]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hCl := (hL.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
  have hC := hCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hsi
  change (2 * (Real.pi : ℂ) * I)⁻¹ * (∮ z in C(c.center,c.radius), B z) = L s at hC
  have hHzero : (∮ z in C(c.center,c.radius), H z) = 0 :=
    (hH.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero c.nonneg
  have hadd : (∮ z in C(c.center,c.radius), F z + (a : ℂ) * B z + (a : ℂ)^2 * H z) =
      (∮ z in C(c.center,c.radius), F z) +
      (∮ z in C(c.center,c.radius), (a : ℂ) * B z) +
      (∮ z in C(c.center,c.radius), (a : ℂ)^2 * H z) := by
    calc
      _ = (∮ z in C(c.center,c.radius), F z + (a : ℂ) * B z) +
          (∮ z in C(c.center,c.radius), (a : ℂ)^2 * H z) := by
        simpa only [Pi.add_apply] using circleIntegral.integral_add (hIntF.add haB) haH
      _ = _ := by rw [circleIntegral.integral_add hIntF haB]
  rw [circleIntegral.integral_congr c.nonneg he, hadd,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul, hHzero, mul_zero, add_zero]
  rw [mul_add, Complex.add_re]
  congr 1
  rw [show (2 * (Real.pi : ℂ)*I)⁻¹ * ((a : ℂ) * (∮ z in C(c.center,c.radius), B z)) =
    (a : ℂ) * ((2 * (Real.pi : ℂ)*I)⁻¹ * (∮ z in C(c.center,c.radius), B z)) by ring,
    hC, Complex.mul_re]
  simp [L]
theorem affine_slope_eq_zero {b m : ℝ} (h : ∀ a : ℝ, b + a*m ≤ 0) : m = 0 := by
  by_contra hm
  have he := h ((1-b)/m)
  rw [div_mul_cancel₀ _ hm] at he
  linarith
theorem quadratic_real_coefficient_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    (c : Contour) (hc : c.radius < ‖c.center‖) (hpos : 0 < c.radius)
    (s : ℂ) (hs : ‖s‖ = 1) (hsi : s ∈ ball c.center c.radius)
    (hns : ∀ z ∈ closedBall c.center c.radius, z + s ≠ 0)
    (href : ∀ z ∈ closedBall c.center c.radius, reflect z ∈ closedBall c.center c.radius)
    (hrefi : ∀ z ∈ ball c.center c.radius, reflect z ∈ ball c.center c.radius)
    (ha : ∀ z ∈ closedBall c.center c.radius, ∀ i, site (p.1 i) ≠ z)
    (hd : ∀ z ∈ closedBall c.center c.radius, z ≠ s → phaseDeriv n p z ≠ 0)
    (hSafe : Safe (fun _ : Unit => c) n p)
    (K : ℂ → ℂ)
    (hK : AnalyticOnNhd ℂ K (closedBall c.center c.radius))
    (hRK : ∀ z ∈ sphere c.center c.radius, initialR n p z = K z / (z-s)^2) :
    (-K s / (s * (s+s))).re = 0 := by
  have h0 : (0 : ℂ) ∉ closedBall c.center c.radius := by
    simpa only [mem_closedBall, dist_zero_left] using hc.not_ge
  apply affine_slope_eq_zero
    (b := ((2 * (Real.pi : ℂ) * I)⁻¹ *
      (∮ z in C(c.center,c.radius), (I / (2*z)) * initialR n p z)).re)
  intro a
  let m (z : ℂ) := (1 + (a : ℂ) * (2 * crossingMark s z)) / 2
  have hm : AnalyticOnNhd ℂ m (closedBall c.center c.radius) := by
    intro z hz
    exact (analyticAt_const.add (analyticAt_const.mul
      (analyticAt_const.mul (analyticAt_crossingMark s (hns z hz))))).div_const
  obtain ⟨P, hN, hC, hM, hP, ht, hAdm⟩ :=
    exists_marked_path n hn p hMass hSite c hc hpos m hm hSafe
  have hMaxP : NormalizedGlobalMaximizer P.n (diskFunction (P.α 0)) := by
    simpa only [hN,hP] using hMax
  have hMassP : ∀ i, 0 < (P.α 0).2 i := by
    simpa only [hP] using hMass
  let D : Geometry P 0 :=
    { pole := fun _ => s
      poleInterior := fun k => by cases k; simpa only [hC] using hsi
      sameDisk := fun k z hz => by cases k; simpa only [hC] using hrefi z (hC ▸ hz)
      otherExterior := fun j _ _ k hne => by cases j; cases k; exact (hne rfl).elim
      offAtom := fun k z hz => by cases k; simpa only [hP,hC] using ha z (hC ▸ hz)
      slopeNonzero := fun k z hz hp => by cases k; simpa only [hN,hP,hC] using hd z (hC ▸ hz) hp }
  let S := stationaryData P 0 D hMaxP hMassP
  have hF (k : Unit) : AnalyticOnNhd ℂ (P.mark k) (closedBall (P.C k).center (P.C k).radius) := by
    cases k
    simpa only [hC,hM] using hm
  have hV (k : Unit) : AnalyticOnNhd ℂ (S.V k) (closedBall (P.C k).center (P.C k).radius) :=
    fun z hz => StationaryPhaseFlow.analyticAt_variation P.n (P.α 0) (fun e => P.omitZero k (e ▸ hz))
  have hReal (k : Unit) (z : ℂ) (hz : z ∈ closedBall (P.C k).center (P.C k).radius) :
      conj (P.mark k (reflect z)) = P.mark k z := by
    cases k
    have hz' : z ∈ closedBall c.center c.radius := hC ▸ hz
    rw [hM]
    simp only [m, map_div₀, map_add, map_mul, map_one, map_ofNat, Complex.conj_ofReal,
      crossingMark_reflected s z hs (fun e => h0 (e ▸ hz')) (hns z hz')]
  have hfold := objective_second_folded_integral P ht S hF hV
    (fun k z hz => by cases k; simpa only [hC] using href z (hC ▸ hz)) hReal
  have hlocal := objective_second_nonpos P ht (isLocalMax_objective P ht hMaxP hAdm)
  rw [hfold, Fintype.sum_unique] at hlocal
  have hg (z : ℂ) : 2 * P.mark () z = 1 + (a : ℂ) * (2 * crossingMark s z) := by
    rw [hM]
    dsimp [m]
    ring
  have hRR (z : ℂ) : S.R () z = initialR n p z := by
    change initialR P.n (P.α 0) z = _
    rw [hN,hP]
  simp only [hC,hg,hRR] at hlocal
  rw [quadratic_mark_affine c s hsi h0 hns hK hRK a] at hlocal
  exact hlocal
theorem double_coefficient_eq_zero {ι : Type*} [Fintype ι] {n : ℕ} (hn : n ≠ 0)
    (p : Shape ι) {c : Contour} {s : ℂ} (hs : ‖s‖ = 1) (hsr : reflect s = s)
    (hsi : s ∈ ball c.center c.radius)
    (href : ∀ z ∈ ball c.center c.radius, reflect z ∈ ball c.center c.radius)
    (h0 : (0 : ℂ) ∉ closedBall c.center c.radius)
    (ha : ∀ z ∈ closedBall c.center c.radius, ∀ i, site (p.1 i) ≠ z)
    {K : ℂ → ℂ} (hK : ContinuousAt K s)
    (hR : ∀ z ∈ ball c.center c.radius, z ≠ s → initialR n p z = K z / (z-s)^2)
    (hzero : (-K s / (s*(s+s))).re = 0) :
    K s = 0 := by
  have hs0 : s ≠ 0 := fun e => h0 (e ▸ ball_subset_closedBall hsi)
  have hsc : conj s * s = 1 := by
    rw [Complex.conj_mul', hs]
    norm_num
  have hsi' : conj s = s⁻¹ := by
    apply mul_right_cancel₀ hs0
    rw [hsc, inv_mul_cancel₀ hs0]
  have hRef : ContinuousAt reflect s := by
    unfold reflect
    exact continuous_star.continuousAt.inv₀ (by simpa using hs0)
  have hcr : Tendsto reflect (𝓝 s) (𝓝 s) := by simpa only [hsr] using hRef.tendsto
  have hConjK : Tendsto (fun z : ℂ => conj (K (reflect z))) (𝓝 s) (𝓝 (conj (K s))) :=
    (Complex.continuous_conj.continuousAt (x := K s)).tendsto.comp
      (hK.tendsto.comp (f := reflect) hcr)
  have hFac : Tendsto (fun z : ℂ => (z*s)^2) (𝓝 s) (𝓝 ((s*s)^2)) :=
    (((continuousAt_id (x := s)).mul continuousAt_const).pow _).tendsto
  have hA : Tendsto (fun z : ℂ => (z*s)^2 * conj (K (reflect z))) (𝓝 s)
      (𝓝 ((s*s)^2 * conj (K s))) := hFac.mul hConjK
  have hE : (fun z => K z) =ᶠ[𝓝[≠] s] fun z => (z*s)^2 * conj (K (reflect z)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hsi),
      self_mem_nhdsWithin (s := ({s} : Set ℂ)ᶜ) (a := s)] with z hz hp
    have hp' : z ≠ s := hp
    have hz0 : z ≠ 0 := fun e => h0 (e ▸ ball_subset_closedBall hz)
    have hdz := sub_ne_zero.mpr hp'
    have hzr := href z hz
    have hpr : reflect z ≠ s := by
      intro e
      exact hp' (by simpa only [reflect_reflect, hsr] using congrArg reflect e)
    have hsRel : conj (reflect z - s) = -(z-s)/(z*s) := by
      simp only [reflect, map_sub, map_inv₀, conj_conj, hsi']
      field_simp [hs0, hz0]
      ring
    have hq := initialR_reflected n hn p hz0 (ha z (ball_subset_closedBall hz))
    rw [hR _ hzr hpr, hR _ hz hp', map_div₀, map_pow, hsRel] at hq
    calc
      K z = (conj (K (reflect z)) / (-(z-s)/(z*s))^2) * (z-s)^2 :=
        ((eq_div_iff (pow_ne_zero 2 hdz)).mp hq).symm
      _ = (z*s)^2 * conj (K (reflect z)) := by
        have he : (-(z-s)/(z*s)) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hdz) (mul_ne_zero hz0 hs0)
        field_simp [he, hs0, hz0, hdz]
  have hK' : K s = (s*s)^2 * conj (K s) :=
    tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] s)
      (hK.mono_left nhdsWithin_le_nhds) (hA.mono_left nhdsWithin_le_nhds) hE
  have hKc : conj (K s) = K s / (s*s)^2 :=
    (eq_div_iff (pow_ne_zero _ (mul_ne_zero hs0 hs0))).mpr (by linear_combination -hK')
  have hs2 : s + s ≠ 0 := by
    intro e
    exact hs0 (by linear_combination (1/2 : ℂ) * e)
  have hs2i : s⁻¹ + s⁻¹ ≠ 0 := by
    intro e
    exact (inv_ne_zero hs0) (by linear_combination (1/2 : ℂ) * e)
  let X := -K s / (s*(s+s))
  have hX : conj X = X := by
    simp only [X, map_div₀, map_neg, map_mul, map_add, hsi', hKc]
    field_simp [hs0, hs2, hs2i]
  have hX0 : X = 0 := by
    apply Complex.ext
    · simpa [X] using hzero
    · have hi := congrArg Complex.im hX
      simp only [Complex.conj_im] at hi
      simp only [Complex.zero_im]
      linarith
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp hX0).resolve_right (mul_ne_zero hs0 hs2))
end Krzyz.Proofs.SameDiskQuadratic
end Replay_SameDiskQuadratic
noncomputable section Replay_SourceReflectedCircle
namespace Krzyz.SourceReflectedCircle
open Complex Filter Metric Set
open scoped Topology
open ContourAtomMotion ContourReflection MixedContourReflection ReflectedProjector
def sourceCircle (s : ℂ) (r : ℝ) (hr : 0 ≤ r) : Contour :=
  ⟨(Real.sqrt (1 + r ^ 2) : ℂ) * s, r, hr⟩
theorem norm_source_center {s : ℂ} (hs : ‖s‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖(sourceCircle s r hr).center‖ = Real.sqrt (1 + r ^ 2) := by
  change ‖(Real.sqrt (1 + r ^ 2) : ℂ) * s‖ = _
  rw [norm_mul, hs, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
theorem radius_lt_norm_center {s : ℂ} (hs : ‖s‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    r < ‖(sourceCircle s r hr).center‖ := by
  rw [norm_source_center hs hr]
  have hsquare := Real.sq_sqrt (show 0 ≤ 1 + r ^ 2 by positivity)
  by_contra! h
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg (1 + r ^ 2)) h
  nlinarith
theorem point_mem_sourceCircle {s : ℂ} (hs : ‖s‖ = 1) {r : ℝ} (hr : 0 < r) :
    s ∈ ball (sourceCircle s r hr.le).center r := by
  let x := Real.sqrt (1 + r ^ 2)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hsq : x ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hx1 : 1 ≤ x := by
    by_contra! h
    have hlt := mul_self_lt_mul_self hx h
    nlinarith
  have hx2 : x < 1 + r := by
    by_contra! h
    have hle := mul_self_le_mul_self (show 0 ≤ 1 + r by positivity) h
    nlinarith
  apply mem_ball.mpr
  rw [dist_eq_norm]
  change ‖s - (x : ℂ) * s‖ < r
  rw [show s - (x : ℂ) * s = (1 - (x : ℂ)) * s by ring, norm_mul, hs, mul_one,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hx1)]
  linarith
theorem contour_eq {c d : Contour} (hc : c.center = d.center)
    (hr : c.radius = d.radius) : c = d := by
  cases c
  cases d
  simp_all
theorem reflected_sourceCircle {s : ℂ} (hs : ‖s‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    reflectedContour (sourceCircle s r hr) (radius_lt_norm_center hs hr) = sourceCircle s r hr := by
  let c := sourceCircle s r hr
  have hD : ‖c.center‖ ^ 2 - c.radius ^ 2 = 1 := by
    change ‖(sourceCircle s r hr).center‖ ^ 2 - r ^ 2 = 1
    rw [norm_source_center hs hr, Real.sq_sqrt (by positivity)]
    ring
  have hc : reflectedCenter c.center c.radius = c.center := by
    unfold reflectedCenter
    rw [hD, Complex.ofReal_one, div_one]
  have hR : reflectedRadius c.center c.radius = c.radius := by
    unfold reflectedRadius
    rw [hD, div_one]
  change reflectedContour c (radius_lt_norm_center hs hr) = c
  exact contour_eq hc hR
theorem exists_sourceCircle_inside {s : ℂ} (hs : ‖s‖ = 1)
    {U : Set ℂ} (hU : U ∈ 𝓝 s) :
    ∃ c : Contour, 0 < c.radius ∧ c.radius < ‖c.center‖ ∧
      s ∈ ball c.center c.radius ∧ closedBall c.center c.radius ⊆ U ∧
      MapsTo reflect (ball c.center c.radius) (ball c.center c.radius) ∧
      MapsTo reflect (closedBall c.center c.radius) (closedBall c.center c.radius) := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  let r := ε / 3
  have hr : 0 < r := by dsimp [r]; positivity
  let c := sourceCircle s r hr.le
  have hc : c.radius < ‖c.center‖ := radius_lt_norm_center hs hr.le
  have hi : s ∈ ball c.center c.radius := point_mem_sourceCircle hs hr
  have h0 : (0 : ℂ) ∉ closedBall c.center c.radius := by
    simpa only [mem_closedBall, dist_zero_left] using hc.not_ge
  have hRe := reflected_sourceCircle hs hr.le
  have hcenter : reflectedCenter c.center c.radius = c.center := congrArg Contour.center hRe
  have hrad : reflectedRadius c.center c.radius = c.radius := congrArg Contour.radius hRe
  refine ⟨c, hr, hc, hi, ?_, ?_, ?_⟩
  · intro z hz
    apply hsub
    have hzt := dist_triangle z c.center s
    have hza := mem_closedBall.mp hz
    have hac := mem_ball.mp hi
    have hcz : c.radius = r := rfl
    rw [dist_comm s c.center] at hac
    apply mem_ball.mpr
    dsimp only [r] at hcz
    linarith
  · intro z hz
    have hz0 : z ≠ 0 := fun e => h0 (e ▸ ball_subset_closedBall hz)
    apply (reflect_mem_ball_iff c.nonneg hc hz0).mpr
    simpa only [hcenter, hrad] using hz
  · intro z hz
    have hz0 : z ≠ 0 := fun e => h0 (e ▸ hz)
    apply (reflect_mem_closedBall_iff c.nonneg hc hz0).mpr
    simpa only [hcenter, hrad] using hz
end Krzyz.SourceReflectedCircle
end Replay_SourceReflectedCircle
noncomputable section Replay_RealDoublePhase
namespace Krzyz.Proofs.RealDoublePhase
open Complex Filter Metric Set AtomMotion ContourAtomMotion ContourReflection
open PhysicalCubic SameDiskTransport SameDiskMaximizer SameDiskQuadratic SourceReflectedCircle
open scoped Topology ComplexConjugate
theorem exists_analytic_linear_factor {K : ℂ → ℂ} {s : ℂ}
    (hK : AnalyticAt ℂ K s) (h0 : K s = 0) :
    ∃ T : ℂ → ℂ, AnalyticAt ℂ T s ∧ K =ᶠ[𝓝 s] fun z => (z-s) * T z := by
  have horder : (1 : ℕ∞) ≤ analyticOrderAt K s :=
    Order.one_le_iff_ne_zero.mpr (analyticOrderAt_ne_zero.mpr ⟨hK,h0⟩)
  obtain ⟨T, hT, he⟩ := (natCast_le_analyticOrderAt (n := 1) hK).mp (by simpa using horder)
  exact ⟨T, hT, by simpa only [Filter.EventuallyEq, pow_one, smul_eq_mul] using he⟩
theorem exists_source_disk {ι : Type*} [Fintype ι] (n : ℕ)
    (p : Shape ι) {s : ℂ} (hs : ‖s‖ = 1)
    (ha : ∀ i, site (p.1 i) ≠ s) {U K : ℂ → ℂ} (hU : AnalyticAt ℂ U s) (hUn : U s ≠ 0)
    (hK : AnalyticAt ℂ K s) (j : ℕ) {order : ℕ}
    (hd : phaseDeriv n p =ᶠ[𝓝 s] fun z => (z-s)^order * U z)
    (hquot : ∀ᶠ z in 𝓝 s, z ≠ s → initialR n p z = K z / (z-s)^j) :
    ∃ c : Contour, 0 < c.radius ∧ c.radius < ‖c.center‖ ∧ s ∈ ball c.center c.radius ∧
      MapsTo reflect (ball c.center c.radius) (ball c.center c.radius) ∧
      MapsTo reflect (closedBall c.center c.radius) (closedBall c.center c.radius) ∧
      (∀ z ∈ closedBall c.center c.radius, z+s ≠ 0) ∧
      (∀ z ∈ closedBall c.center c.radius, ∀ i, site (p.1 i) ≠ z) ∧
      (∀ z ∈ closedBall c.center c.radius, z ≠ s → phaseDeriv n p z ≠ 0) ∧
      Safe (fun _ : Unit => c) n p ∧
      AnalyticOnNhd ℂ U (closedBall c.center c.radius) ∧
      (∀ z ∈ closedBall c.center c.radius, U z ≠ 0) ∧
      AnalyticOnNhd ℂ K (closedBall c.center c.radius) ∧
      (∀ z ∈ closedBall c.center c.radius, phaseDeriv n p z = (z-s)^order * U z) ∧
      (∀ z ∈ closedBall c.center c.radius, z ≠ s →
        initialR n p =ᶠ[𝓝 z] fun w => K w / (w-s)^j) := by
  have hs0 : s ≠ 0 := by intro e; simp [e] at hs
  have hs2 : s+s ≠ 0 := by
    intro e
    exact hs0 (by linear_combination (1/2 : ℂ) * e)
  have hna : ∀ᶠ z in 𝓝 s, z+s ≠ 0 :=
    (continuousAt_id.add continuousAt_const).eventually_ne hs2
  have hnatom : ∀ᶠ z in 𝓝 s, ∀ i, site (p.1 i) ≠ z := by
    apply eventually_all.mpr
    intro i
    exact (eventually_ne_nhds (ha i).symm).mono fun _ h => h.symm
  have hu : ∀ᶠ z in 𝓝 s, U z ≠ 0 := hU.continuousAt.eventually_ne hUn
  have hAll := hna.and (hnatom.and (hU.eventually_analyticAt.and
    (hu.and (hK.eventually_analyticAt.and (hd.and hquot)))))
  obtain ⟨Ω, hΩ, hOpen, hsΩ⟩ := _root_.eventually_nhds_iff.mp hAll
  obtain ⟨c, hc, hc0, hi, hsub, hri, hrc⟩ :=
    exists_sourceCircle_inside hs (hOpen.mem_nhds hsΩ)
  have data (z : ℂ) (hz : z ∈ closedBall c.center c.radius) :=
    hΩ z (hsub hz)
  have hSlope (z : ℂ) (hz : z ∈ closedBall c.center c.radius) (hp : z ≠ s) :
      phaseDeriv n p z ≠ 0 := by
    rw [(data z hz).2.2.2.2.2.1]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hp)) (data z hz).2.2.2.1
  have hz0 : (0 : ℂ) ∉ closedBall c.center c.radius := by
    simpa only [mem_closedBall, dist_zero_left] using hc0.not_ge
  have hSafe : Safe (fun _ : Unit => c) n p := by
    intro k z
    have hcl := sphere_subset_closedBall z.property
    have hp : (z : ℂ) ≠ s := fun e => (ne_of_lt hi) (e ▸ z.property)
    exact ⟨fun e => hz0 (e ▸ hcl), (data z hcl).2.1, hSlope z hcl hp⟩
  refine ⟨c,hc,hc0,hi,hri,hrc,fun z hz => (data z hz).1,
    fun z hz => (data z hz).2.1,hSlope,hSafe,fun z hz => (data z hz).2.2.1,
    fun z hz => (data z hz).2.2.2.1,fun z hz => (data z hz).2.2.2.2.1,
    fun z hz => (data z hz).2.2.2.2.2.1,?_⟩
  intro z hz hp
  filter_upwards [hOpen.mem_nhds (hsub hz), eventually_ne_nhds hp] with w hw hw'
  exact (hΩ w hw).2.2.2.2.2.2 hw'
theorem initialR_regular_at_double_phase {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {s : ℂ} (hs : ‖s‖ = 1) (hsr : reflect s = s) (ha : ∀ i, site (p.1 i) ≠ s)
    (hOrder : analyticOrderAt (phaseDeriv n p) s = 2) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R s ∧ initialR n p =ᶠ[𝓝[≠] s] R := by
  have hs0 : s ≠ 0 := by intro e; simp [e] at hs
  have hda : AnalyticAt ℂ (phaseDeriv n p) s := by
    unfold phaseDeriv
    refine analyticAt_const.add (analyticAt_id.div_const.mul ?_)
    apply Finset.analyticAt_fun_sum
    intro i _
    exact analyticAt_const.div ((analyticAt_const.sub analyticAt_id).pow _)
      (pow_ne_zero _ (sub_ne_zero.mpr (ha i)))
  obtain ⟨U,hU,hUn,hd⟩ := (hda.analyticOrderAt_eq_natCast (n := 2)).mp (by simpa using hOrder)
  have hd' : phaseDeriv n p =ᶠ[𝓝 s] fun z => (z-s)^2 * U z := by
    simpa only [Filter.EventuallyEq, smul_eq_mul] using hd
  let N (z : ℂ) := I*z/(n:ℂ) * deriv (StationaryPhasePolynomial.variation n p) z
  let K₂ (z : ℂ) := N z / U z
  have hN : AnalyticAt ℂ N s :=
    (analyticAt_const.mul analyticAt_id).div_const.mul
      (StationaryPhaseFlow.analyticAt_variation n p hs0).deriv
  have hK₂ : AnalyticAt ℂ K₂ s := hN.div hU hUn
  have hq₂ : ∀ᶠ z in 𝓝 s, z ≠ s → initialR n p z = K₂ z / (z-s)^2 := by
    filter_upwards [hd'] with z hz
    intro _
    unfold initialR
    rw [hz]
    simp only [K₂,N,div_eq_mul_inv,mul_inv_rev]
    ring
  obtain ⟨c,hc,hc0,hi,hri,hrc,hns,hAtom,hSlope,hSafe,hUc,hUnc,hKc,hdc,hqc⟩ :=
    exists_source_disk n p hs ha hU hUn hK₂ 2 hd' hq₂
  have h0 : (0 : ℂ) ∉ closedBall c.center c.radius := by
    simpa only [mem_closedBall, dist_zero_left] using hc0.not_ge
  have hRim (z : ℂ) (hz : z ∈ sphere c.center c.radius) : initialR n p z = K₂ z / (z-s)^2 :=
    (hqc z (sphere_subset_closedBall hz) (fun e => (ne_of_lt hi) (e ▸ hz))).eq_of_nhds
  have hQuad := quadratic_real_coefficient_eq_zero n hn p hMax hMass hSite c hc0 hc s hs hi
    hns hrc hri hAtom hSlope hSafe K₂ hKc hRim
  have hK₂0 := double_coefficient_eq_zero hn p hs hsr hi hri h0 hAtom hK₂.continuousAt
    (fun z hz hp => (hqc z (ball_subset_closedBall hz) hp).eq_of_nhds) hQuad
  obtain ⟨K₁,hK₁,hlin⟩ := exists_analytic_linear_factor hK₂ hK₂0
  have hq₁ : ∀ᶠ z in 𝓝 s, z ≠ s → initialR n p z = K₁ z / (z-s) := by
    filter_upwards [hq₂,hlin] with z hq hK hp
    rw [hq hp, hK]
    field_simp [sub_ne_zero.mpr hp]
  obtain ⟨c',hc',hc0',hi',hri',hrc',hns',hAtom',hSlope',hSafe',hUc',hUnc',hKc',hdc',hqc'⟩ :=
    exists_source_disk n p hs ha hU hUn hK₁ 1 hd' (by simpa only [pow_one] using hq₁)
  obtain ⟨P,hPN,hPC,hPM,hP0,ht,hAdm⟩ :=
    exists_crossing_path n hn p hMass hSite c' hc0' hc' s hns' hSafe'
  let D : Geometry P 0 :=
    { pole := fun _ => s
      poleInterior := fun k => by cases k; simpa only [hPC] using hi'
      sameDisk := fun k z hz => by cases k; simpa only [hPC] using hri' (hPC ▸ hz)
      otherExterior := fun j _ _ k hne => by cases j; cases k; exact (hne rfl).elim
      offAtom := fun k z hz => by cases k; simpa only [hP0,hPC] using hAtom' z (hPC ▸ hz)
      slopeNonzero := fun k z hz hp => by
        cases k
        simpa only [hPN,hP0,hPC] using hSlope' z (hPC ▸ hz) hp }
  have hK₁0 : K₁ s = 0 := by
    apply simple_pole_coefficient_eq_zero P ht D
      (by simpa only [hPN,hP0] using hMax) (by simpa only [hP0] using hMass)
      hAdm hs hsr hPM (fun z hz => by simpa only [hPC] using hrc' (hPC ▸ hz))
      (by simpa only [hPC] using hns') U K₁
    · simpa only [hPC] using hUc'
    · simpa only [hPC] using hUnc'
    · simpa only [hPC] using hKc'
    · simpa only [hPC,hPN,hP0,D] using hdc'
    · simpa only [hPC,hPN,hP0,D,pow_one] using hqc'
  obtain ⟨R,hR,hLast⟩ := exists_analytic_linear_factor hK₁ hK₁0
  refine ⟨R,hR,?_⟩
  filter_upwards [hq₁.filter_mono nhdsWithin_le_nhds,
    hLast.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (s := ({s} : Set ℂ)ᶜ) (a := s)]
    with z hq hK hp
  rw [hq hp, hK, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hp)]
end Krzyz.Proofs.RealDoublePhase
end Replay_RealDoublePhase
noncomputable section Replay_StationarySpatialDefect
namespace Krzyz.StationarySpatialDefect
open Complex AtomMotion AtomicReflectedEvolution FourierDefectMotion SpatialCoefficientSplit
open scoped ComplexConjugate BigOperators
theorem analyticAt_Y (n : ℕ) (f : ℂ → ℂ) {w : ℂ} (hw : w ≠ 0) :
    AnalyticAt ℂ (Yspatial (lowerPart n f)) w := by
  have hL : AnalyticAt ℂ (lowerPart n f) w := by
    unfold lowerPart
    apply Finset.analyticAt_fun_sum
    intro j _
    exact analyticAt_const.mul ((analyticAt_id.inv hw).pow _)
  have hS : AnalyticAt ℂ (sharp (lowerPart n f)) w := by
    rw [show sharp (lowerPart n f) = _ from funext (StationaryPhasePolynomial.sharp_lowerPart_eq_sum n f)]
    apply Finset.analyticAt_fun_sum
    intro j _
    exact analyticAt_const.mul (analyticAt_id.pow _)
  exact (hS.sub hL).div_const (c := I)
theorem hasDerivAt_modes (n : ℕ) (c : ℕ → ℂ) (k : ℕ → ℤ) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (fun z => ∑ j ∈ Finset.range n, c j * z ^ (k j))
      (∑ j ∈ Finset.range n, c j * (k j : ℂ) * (w ^ (k j) / w)) w := by
  apply HasDerivAt.fun_sum
  intro j _
  apply ((hasDerivAt_zpow (k j) w (.inl hw)).const_mul (c j)).congr_deriv
  rw [zpow_sub₀ hw, zpow_one, mul_assoc]
theorem angular_deriv_Y {ι : Type*} [Fintype ι] {n : ℕ} (hn : n ≠ 0) (p : Shape ι)
    {w : ℂ} (hw : w ≠ 0) :
    (I * w / (n : ℂ)) * deriv (Yspatial (lowerPart n (diskFunction p))) w =
      PhysicalYForcing.lowerSpatial n p w := by
  let a (j : ℕ) := coeff j (diskFunction p)
  let k (j : ℕ) : ℤ := (n - j : ℕ)
  let L : ℂ → ℂ := lowerPart n (diskFunction p)
  let B : ℂ → ℂ := PhysicalObjectiveJets.lowerMultiplier n p
  let v := I * w / (n : ℂ)
  have hLC : L = fun z => ∑ j ∈ Finset.range n, a j * z ^ (-k j) := by
    funext z
    simp only [L, lowerPart, a, k, zpow_neg, zpow_natCast, inv_pow]
  have hSC : sharp L = fun z => ∑ j ∈ Finset.range n, conj (a j) * z ^ (k j) := by
    funext z
    simp only [L, StationaryPhasePolynomial.sharp_lowerPart_eq_sum, a, k, zpow_natCast]
  have hL : HasDerivAt L (∑ j ∈ Finset.range n, a j * ((-k j : ℤ) : ℂ) * (w ^ (-k j) / w)) w := by
    rw [hLC]
    exact hasDerivAt_modes n a (fun j => -k j) hw
  have hS : HasDerivAt (sharp L) (∑ j ∈ Finset.range n, conj (a j) * (k j : ℂ) * (w ^ (k j) / w)) w := by
    rw [hSC]
    exact hasDerivAt_modes n (fun j => conj (a j)) k hw
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hscaled (c : ℂ) (l : ℤ) :
      v * (c * (l : ℂ) * (w ^ l / w)) = (I / (n : ℂ) * (l : ℂ) * c) * w ^ l := by
    dsimp only [v]
    field_simp [hw, hnc]
  have hcast (j : ℕ) (hj : j ∈ Finset.range n) : (k j : ℂ) = (n : ℂ) - (j : ℂ) := by
    dsimp only [k]
    rw [Int.cast_natCast, Nat.cast_sub (Finset.mem_range.mp hj).le]
  have hpow (j : ℕ) : w ^ (k j) = w ^ (n - j) := by simp only [k, zpow_natCast]
  have hneg : v * deriv L w = B w := by
    change v * deriv L w = PhysicalObjectiveJets.lowerMultiplier n p w
    rw [hL.deriv, Finset.mul_sum, PhysicalObjectiveJets.lower_eq_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hscaled, PhysicalObjectiveJets.mode, Int.cast_neg, hcast j hj, zpow_neg, hpow j, ← inv_pow]
    dsimp only [a]
    field_simp [hnc]
    ring
  have hpos : v * deriv (sharp L) w = sharp B w := by
    rw [hS.deriv, Finset.mul_sum]
    change (∑ j ∈ Finset.range n, v * (conj (a j) * (k j : ℂ) * (w ^ (k j) / w))) =
      conj (PhysicalObjectiveJets.lowerMultiplier n p (ContourReflection.reflect w))
    rw [PhysicalObjectiveJets.reflected_eq_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hscaled, PhysicalObjectiveJets.mode, hcast j hj, hpow j]
    simp only [a, map_mul, map_div₀, map_sub, map_ofNat, map_natCast, Complex.conj_I]
    field_simp [hnc]
    ring
  have hY : HasDerivAt (Yspatial L) ((deriv (sharp L) w - deriv L w) / I) w := by
    change HasDerivAt (fun z => (sharp L z - L z) / I) _ w
    simpa only [hS.deriv, hL.deriv] using (hS.fun_sub hL).div_const I
  change v * deriv (Yspatial L) w = Yspatial B w
  rw [hY.deriv, Yspatial, ← hpos, ← hneg]
  ring
end Krzyz.StationarySpatialDefect
end Replay_StationarySpatialDefect
noncomputable section Replay_RealDualOrigin
namespace Krzyz.Proofs.RealDualOrigin
open Complex Filter Metric Set AtomMotion ContourAtomMotion ContourReflection
open FourierDefectMotion PhysicalYForcing PhysicalYFourier SpatialCoefficientSplit
open StationaryPhasePolynomial PhysicalObjectiveJets SameDiskMaximizer
open scoped Topology ComplexConjugate
def initialY {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) (w : ℂ) : ℂ :=
  (sharp (lowerPart n (diskFunction p)) w - lowerPart n (diskFunction p) w) / I
theorem analyticAt_initialY {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι)
    {w : ℂ} (hw : w ≠ 0) : AnalyticAt ℂ (initialY n p) w :=
  StationarySpatialDefect.analyticAt_Y n (diskFunction p) hw
theorem initialY_reflected {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) (w : ℂ) :
    conj (initialY n p (reflect w)) = initialY n p w := by
  have he : reflect (reflect w) = w := by simp [reflect,map_inv₀]
  simp only [initialY,sharp,map_div₀,map_sub,conj_I,conj_conj,he,div_neg]
  rw [← neg_div, neg_sub]
def positiveVariation {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) (w : ℂ) : ℂ :=
  ((coeff n (diskFunction p)).re : ℂ) + 2 * sharp (lowerPart n (diskFunction p)) w
theorem positiveVariation_eq {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) (w : ℂ) :
    positiveVariation n p w = variation n p w + I * initialY n p w := by
  have he : I * ((sharp (lowerPart n (diskFunction p)) w - lowerPart n (diskFunction p) w)/I) =
      sharp (lowerPart n (diskFunction p)) w - lowerPart n (diskFunction p) w := by
    rw [mul_comm,div_mul_cancel₀ _ I_ne_zero]
  unfold positiveVariation variation initialY
  rw [he]
  ring
theorem dual_origin_extension {ι : Type*} [Fintype ι] (n : ℕ) (hn : n ≠ 0)
    (p : Shape ι) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i) :
    ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0 = ((coeff n (diskFunction p)).re : ℂ) ∧
      (fun w => I * (initialY n p w + initialR n p w)) =ᶠ[𝓝[≠] (0 : ℂ)] D := by
  let U := positiveVariation n p
  let d := phaseDeriv n p
  let a (w : ℂ) := I * w / (n : ℂ)
  let D (w : ℂ) := U w + I * (a w * deriv U w / d w)
  have hdA : AnalyticAt ℂ d 0 :=
    MixedContourPhaseZeros.analyticAt_phaseDeriv_off_atoms n p (fun _ => Complex.exp_ne_zero _)
  have hd0 : d 0 = 1 := by
    simp [d,phaseDeriv]
  have hpoly (w : ℂ) : AnalyticAt ℂ (sharp (lowerPart n (diskFunction p))) w := by
    simp only [funext (sharp_lowerPart_eq_sum n (diskFunction p))]
    apply Finset.analyticAt_fun_sum
    intro i _
    exact analyticAt_const.mul (analyticAt_id.pow _)
  have hU : AnalyticAt ℂ U 0 :=
    analyticAt_const.add (analyticAt_const.mul (hpoly 0))
  have hU0 : U 0 = ((coeff n (diskFunction p)).re : ℂ) := by
    unfold U positiveVariation
    rw [sharp_lowerPart_eq_sum]
    have hs : ∑ j ∈ Finset.range n, conj (coeff j (diskFunction p)) * (0:ℂ)^(n-j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj)),mul_zero]
    rw [hs,mul_zero,add_zero]
  have ha : AnalyticAt ℂ a 0 := (analyticAt_const.mul analyticAt_id).div_const
  have hD : AnalyticAt ℂ D 0 :=
    hU.add (analyticAt_const.mul ((ha.mul hU.deriv).div hdA (by rw [hd0]; exact one_ne_zero)))
  refine ⟨D,hD,?_,?_⟩
  · simp [D,a,hU0]
  · have hC : ∀ᶠ w in 𝓝 (0:ℂ), d w ≠ 0 := hdA.continuousAt.eventually_ne (by rw [hd0]; exact one_ne_zero)
    have hDisk : disk ∈ 𝓝 (0:ℂ) := Metric.isOpen_ball.mem_nhds zero_mem_disk
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds,mem_nhdsWithin_of_mem_nhds hDisk,
      self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ) (a := (0:ℂ))] with w hdn hwDisk hw0
    have hw : w ≠ 0 := hw0
    have hAtom (i : ι) : site (p.1 i) ≠ w := by
      intro he
      have ha := hwDisk
      rw [← he] at ha
      simp [disk,dist_zero_right,norm_site] at ha
    have hY := (analyticAt_initialY n p hw).differentiableAt
    have hV := (StationaryPhaseFlow.analyticAt_variation n p hw).differentiableAt
    have hDer : deriv U w = deriv (variation n p) w + I * deriv (initialY n p) w := by
      have hEq : U = fun z => variation n p z + I * initialY n p z := funext (positiveVariation_eq n p)
      rw [hEq]
      exact (hV.hasDerivAt.fun_add (hY.hasDerivAt.const_mul I)).deriv
    have hY' : a w * deriv (initialY n p) w = d w * variation n p w :=
      (StationarySpatialDefect.angular_deriv_Y hn p hw).trans
        (stationary_slice n hn p hMax hMass hw hAtom)
    dsimp [D]
    rw [hDer,show U w = variation n p w + I * initialY n p w from positiveVariation_eq n p w]
    change I * (initialY n p w + a w * deriv (variation n p) w / d w) = _
    have hSplit : a w * (deriv (variation n p) w + I * deriv (initialY n p) w) =
        a w * deriv (variation n p) w + I * (d w * variation n p w) := by
      calc
        _ = a w * deriv (variation n p) w + I * (a w * deriv (initialY n p) w) := by ring
        _ = _ := by rw [hY']
    rw [hSplit]
    field_simp [hdn]
    ring_nf
    simp only [Complex.I_sq]
    ring
end Krzyz.Proofs.RealDualOrigin
end Replay_RealDualOrigin
noncomputable section Replay_RealDualRepresentation
namespace Krzyz.Proofs.RealDualRepresentation
open Complex Filter Metric Set ContourReflection AtomicReflectedEvolution
open RealDualSign
open scoped Topology ComplexConjugate
theorem exists_regularization (F : ℂ → ℂ) (E : Set ℂ) (hE : E.Finite)
    (hReg : ∀ z ∉ E, AnalyticAt ℂ F z)
    (hRem : ∀ z ∈ E, ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧ F =ᶠ[𝓝[≠] z] G) :
    ∃ H : ℂ → ℂ, (∀ z, AnalyticAt ℂ H z) ∧ EqOn H F Eᶜ ∧
      (∀ z ∈ E, H =ᶠ[𝓝[≠] z] F) := by
  classical
  let R (z : ℂ) (hz : z ∈ E) := Classical.choose (hRem z hz)
  let H (z : ℂ) := if hz : z ∈ E then R z hz z else F z
  have hEq (z : ℂ) (hz : z ∉ E) : H z = F z := dif_neg hz
  have hN (z : ℂ) : (E \ {z})ᶜ ∈ 𝓝 z :=
    ((hE.sdiff).isClosed.isOpen_compl).mem_nhds (by simp)
  have hP (z : ℂ) : H =ᶠ[𝓝[≠] z] F := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hN z),
      self_mem_nhdsWithin (s := ({z} : Set ℂ)ᶜ) (a := z)] with w hw hz
    exact hEq w fun he => hw ⟨he,hz⟩
  refine ⟨H,?_,hEq,fun z _ => hP z⟩
  intro z
  by_cases hz : z ∈ E
  · have hR := Classical.choose_spec (hRem z hz)
    have hPunc : H =ᶠ[𝓝[≠] z] R z hz := (hP z).trans hR.2
    have hValue : H z = R z hz z := dif_pos hz
    have hAll : H =ᶠ[𝓝 z] R z hz := by
      have hsup : 𝓝[≠] z ⊔ 𝓝[({z} : Set ℂ)] z = 𝓝 z := by
        rw [← nhdsWithin_union]
        simp
      change ∀ᶠ w in 𝓝 z, H w = R z hz w
      rw [← hsup,eventually_sup]
      exact ⟨hPunc,by simpa using hValue⟩
    exact hR.1.congr hAll.symm
  · apply (hReg z hz).congr
    filter_upwards [hE.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact (hEq w hw).symm
theorem anti_reflection_of_regularization (F H : ℂ → ℂ) (E : Set ℂ) (hE : E.Finite)
    (hA : ∀ z, AnalyticAt ℂ H z) (hEq : EqOn H F Eᶜ)
    (hInv : MapsTo reflect Eᶜ Eᶜ)
    (hRef : ∀ z ∉ E, z ≠ 0 → conj (F (reflect z)) = -F z) :
    ∀ w : ℂ, w ≠ 0 → conj (H (reflect w)) = -H w := by
  intro w hw
  have hC : ContinuousAt reflect w := by
    unfold reflect
    exact continuous_star.continuousAt.inv₀ (by simpa using hw)
  have hLeft : ContinuousAt (fun z => conj (H (reflect z))) w :=
    continuous_star.continuousAt.tendsto.comp ((hA (reflect w)).continuousAt.tendsto.comp hC.tendsto)
  have hRight : ContinuousAt (fun z => -H z) w := (hA w).continuousAt.neg
  have hNear : (E \ {w})ᶜ ∈ 𝓝 w :=
    ((hE.sdiff).isClosed.isOpen_compl).mem_nhds (by simp)
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] w)
    (hLeft.mono_left nhdsWithin_le_nhds) (hRight.mono_left nhdsWithin_le_nhds)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hNear,
    self_mem_nhdsWithin (s := ({w} : Set ℂ)ᶜ) (a := w),
    (eventually_ne_nhds hw).filter_mono nhdsWithin_le_nhds] with z hz hzw hz0
  have hzE : z ∉ E := fun hzE => hz ⟨hzE,hzw⟩
  rw [hEq (hInv hzE),hEq hzE]
  exact hRef z hzE hz0
theorem unit_reflection {a : ℂ} (ha : ‖a‖ = 1) : reflect a = a := by
  have ha0 : a ≠ 0 := by intro e; simp [e] at ha
  have hc : conj a = a⁻¹ := by
    apply mul_right_cancel₀ ha0
    rw [Complex.conj_mul',ha,inv_mul_cancel₀ ha0]
    norm_num
  simp [reflect,hc]
theorem kernel_anti_reflected {a w : ℂ} (ha : ‖a‖ = 1) (hw : w ≠ 0) (haw : a ≠ w) :
    conj (kernel a (reflect w)) = -kernel a w := by
  have ha0 : a ≠ 0 := by intro e; simp [e] at ha
  have hc : conj a = a⁻¹ := by
    apply mul_right_cancel₀ ha0
    rw [Complex.conj_mul',ha,inv_mul_cancel₀ ha0]
    norm_num
  have hinv : a⁻¹ - w⁻¹ ≠ 0 := by
    intro he
    apply haw
    simpa using congrArg Inv.inv (sub_eq_zero.mp he)
  simp only [kernel,reflect,map_div₀,map_add,map_sub,map_inv₀,conj_conj,hc]
  field_simp [ha0,hw,sub_ne_zero.mpr haw,hinv]
  ring
theorem kernel_analytic {a z : ℂ} (ha : a ≠ z) : AnalyticAt ℂ (kernel a) z :=
  (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id)
    (sub_ne_zero.mpr ha)
theorem representation_of_finite_anti_reflected_poles {κ : Type*} [Fintype κ]
    (a : κ → ℂ) (ha : ∀ i, ‖a i‖ = 1) (hDistinct : Function.Injective a)
    (m : κ → ℝ) (K : κ → ℂ) (hMass : ∀ i, (m i : ℂ) * (-2 * a i) = I * K i)
    (B : Set ℂ) (hB : B.Finite) (hBfixed : ∀ z ∈ B, reflect z = z)
    (D : ℂ → ℂ)
    (hAux : ∀ z ∈ B, ∃ U : ℂ → ℂ, AnalyticAt ℂ U z ∧ D =ᶠ[𝓝[≠] z] U)
    (hReg : ∀ z : ℂ, z ≠ 0 → (∀ i, a i ≠ z) → z ∉ B → AnalyticAt ℂ D z)
    (hRef : ∀ z : ℂ, z ≠ 0 → (∀ i, a i ≠ z) → z ∉ B → conj (D (reflect z)) = -D z)
    (hOrigin : ∃ U : ℂ → ℂ, AnalyticAt ℂ U 0 ∧ conj (U 0) = U 0 ∧
      D =ᶠ[𝓝[≠] (0 : ℂ)] U)
    (hPoles : ∀ i, ∃ U : ℂ → ℂ, AnalyticAt ℂ U (a i) ∧
      D =ᶠ[𝓝[≠] (a i)] fun z => U z + I * K i / (z - a i)) :
    (∀ z : ℂ, z ≠ 0 → (∀ i, a i ≠ z) → z ∉ B → D z = ∑ i, (m i : ℂ) * kernel (a i) z) ∧
      (∀ U : ℂ → ℂ, AnalyticAt ℂ U 0 → D =ᶠ[𝓝[≠] (0 : ℂ)] U →
        U 0 = ∑ i, (m i : ℂ)) := by
  classical
  let M (z : ℂ) := ∑ i, (m i : ℂ) * kernel (a i) z
  let E : Set ℂ := insert 0 (Set.range a ∪ B)
  let F (z : ℂ) := D z - M z
  have ha0 (i : κ) : a i ≠ 0 := by
    intro e
    have := ha i
    simp [e] at this
  have hE : E.Finite := ((Set.finite_range a).union hB).insert _
  have hOff (z : ℂ) : z ∉ E ↔ z ≠ 0 ∧ (∀ i, a i ≠ z) ∧ z ∉ B := by
    simp [E]
  have hM (z : ℂ) (hz : ∀ i, a i ≠ z) : AnalyticAt ℂ M z := by
    exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (kernel_analytic (hz i))
  obtain ⟨U,hU,hUr,hUe⟩ := hOrigin
  have hRem0 : ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ F =ᶠ[𝓝[≠] (0 : ℂ)] G :=
    ⟨fun z => U z - M z, hU.sub (hM 0 ha0),
      hUe.mono fun _ hz => by simp [F,hz]⟩
  have hRemRoot (i : κ) : ∃ G : ℂ → ℂ, AnalyticAt ℂ G (a i) ∧ F =ᶠ[𝓝[≠] (a i)] G := by
    obtain ⟨G,hG,hGe⟩ := hPoles i
    let Other (z : ℂ) := ∑ j ∈ Finset.univ.erase i, (m j : ℂ) * kernel (a j) z
    have hOther : AnalyticAt ℂ Other (a i) := by
      apply Finset.analyticAt_fun_sum
      intro j hj
      exact analyticAt_const.mul (kernel_analytic (fun he =>
        (Finset.mem_erase.mp hj).1 (hDistinct he)))
    refine ⟨fun z => G z + (m i : ℂ) - Other z, (hG.add analyticAt_const).sub hOther,?_⟩
    filter_upwards [hGe,self_mem_nhdsWithin (s := ({a i} : Set ℂ)ᶜ) (a := a i)] with z hz hp
    have hp' : z ≠ a i := hp
    have hG' : D z = G z + I*K i/(z-a i) := hz
    have hSum : M z = Other z + (m i : ℂ) * kernel (a i) z := by
      unfold M Other
      exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    have hKernel : kernel (a i) z = -1 + (-2*a i)/(z-a i) := by
      unfold kernel
      field_simp [sub_ne_zero.mpr hp', sub_ne_zero.mpr hp'.symm]
      ring
    unfold F
    rw [hG',hSum,hKernel,mul_add]
    simp only [← mul_div_assoc,hMass]
    ring
  have hRem (z : ℂ) (hz : z ∈ E) : ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧
      F =ᶠ[𝓝[≠] z] G := by
    rcases hz with h | (⟨i,hi⟩ | hb)
    · subst z; exact hRem0
    · subst z; exact hRemRoot i
    · by_cases hs : z ∈ Set.range a
      · obtain ⟨i,hi⟩ := hs
        subst z
        exact hRemRoot i
      · obtain ⟨G,hG,hGe⟩ := hAux z hb
        have hza : ∀ i, a i ≠ z := fun i e => hs ⟨i,e⟩
        exact ⟨fun w => G w - M w,hG.sub (hM z hza),hGe.mono fun w e => by simp [F,e]⟩
  obtain ⟨H,hHA,hHe,hHp⟩ := exists_regularization F E hE
    (fun z hz => ((hReg z (hOff z |>.mp hz).1 (hOff z |>.mp hz).2.1
      (hOff z |>.mp hz).2.2)).sub (hM z (hOff z |>.mp hz).2.1)) hRem
  have hInv : MapsTo reflect Eᶜ Eᶜ := by
    intro z hz
    obtain ⟨hz0,hza,hzB⟩ := (hOff z).mp hz
    apply (hOff (reflect z)).mpr
    refine ⟨by simp [reflect,hz0],?_,?_⟩
    · intro i hi
      apply hza i
      have h := congrArg reflect hi
      simpa only [unit_reflection (ha i),reflect_reflect] using h
    · intro hz'
      have he := hBfixed _ hz'
      rw [reflect_reflect] at he
      exact hzB (he.symm ▸ hz')
  have hFR (z : ℂ) (hz : z ∉ E) (hz0 : z ≠ 0) : conj (F (reflect z)) = -F z := by
    have hza := (hOff z).mp hz |>.2.1
    unfold F M
    rw [map_sub,hRef z hz0 hza ((hOff z).mp hz).2.2,map_sum]
    simp_rw [map_mul,Complex.conj_ofReal,kernel_anti_reflected (ha _) hz0 (hza _),mul_neg]
    rw [Finset.sum_neg_distrib]
    ring
  have hHR := anti_reflection_of_regularization F H E hE hHA hHe hInv hFR
  have hConst := anti_reflected_residual_constant H (fun z _ => hHA z) hHR
  have hM0 : M 0 = ∑ i, (m i : ℂ) := by
    simp [M,kernel,ha0]
  have hOriginH (V : ℂ → ℂ) (hV : AnalyticAt ℂ V 0) (he : D =ᶠ[𝓝[≠] (0:ℂ)] V) :
      H 0 = V 0 - M 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0:ℂ))
      ((hHA 0).continuousAt.mono_left nhdsWithin_le_nhds)
      ((hV.continuousAt.sub (hM 0 ha0).continuousAt).mono_left nhdsWithin_le_nhds)
    exact (hHp 0 (by simp [E])).trans (he.mono fun _ hz => by simp [F,hz])
  have hHreal : conj (H 0) = H 0 := by
    rw [hOriginH U hU hUe,hM0,map_sub,hUr,map_sum]
    simp only [Complex.conj_ofReal]
  have hHanti : conj (H 0) = -H 0 := by
    have h := hHR 1 one_ne_zero
    rw [hConst (reflect 1),hConst 1] at h
    exact h
  have hZero : H 0 = 0 := by linear_combination -(1/2 : ℂ) * (hHanti.symm.trans hHreal)
  constructor
  · intro z hz0 hza hzB
    have h := hHe ((hOff z).mpr ⟨hz0,hza,hzB⟩)
    change H z = D z - M z at h
    rw [hConst z,hZero] at h
    exact sub_eq_zero.mp h.symm
  · intro V hV he
    exact (sub_eq_zero.mp ((hOriginH V hV he).symm.trans hZero)).trans hM0
end Krzyz.Proofs.RealDualRepresentation
end Replay_RealDualRepresentation
noncomputable section Replay_RealDualPoles
namespace Krzyz.Proofs.RealDualPoles
open Complex Filter Metric Set AtomMotion ContourAtomMotion ContourReflection
open PhysicalCubic SameDiskTransport SameDiskMaximizer RealDoublePhase
  RealDualOrigin RealDualSign AtomicReflectedEvolution
open scoped Topology ComplexConjugate
theorem quadratic_simple_pole_nonpos {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {s : ℂ} (hs : ‖s‖ = 1) (ha : ∀ i, site (p.1 i) ≠ s)
    {U K : ℂ → ℂ} (hU : AnalyticAt ℂ U s) (hUn : U s ≠ 0)
    (hK : AnalyticAt ℂ K s)
    (hd : phaseDeriv n p =ᶠ[𝓝 s] fun z => (z-s) * U z)
    (hR : ∀ᶠ z in 𝓝 s, z ≠ s → initialR n p z = K z / (z-s)) :
    (I*K s/(2*s)).re ≤ 0 := by
  obtain ⟨c,hc,hc0,hi,hri,hrc,hns,hAtom,hSlope,hSafe,hUc,hUnc,hKc,hdc,hqc⟩ :=
    exists_source_disk n p hs ha hU hUn hK 1 (order := 1)
      (by simpa only [pow_one] using hd) (by simpa only [pow_one] using hR)
  let m (_ : ℂ) : ℂ := 1/2
  obtain ⟨P,hPN,hPC,hPM,hP0,ht,hAdm⟩ := exists_marked_path n hn p hMass hSite c hc0 hc m
    (fun _ _ => analyticAt_const) hSafe
  let D : Geometry P 0 :=
    { pole := fun _ => s
      poleInterior := fun k => by cases k; simpa only [hPC] using hi
      sameDisk := fun k z hz => by cases k; simpa only [hPC] using hri (hPC ▸ hz)
      otherExterior := fun j _ _ k hne => by cases j; cases k; exact (hne rfl).elim
      offAtom := fun k z hz => by cases k; simpa only [hP0,hPC] using hAtom z (hPC ▸ hz)
      slopeNonzero := fun k z hz hp => by
        cases k
        simpa only [hPN,hP0,hPC] using hSlope z (hPC ▸ hz) hp }
  have hMaxP : NormalizedGlobalMaximizer P.n (diskFunction (P.α 0)) := by
    simpa only [hPN,hP0] using hMax
  let S := stationaryData P 0 D hMaxP (by simpa only [hP0] using hMass)
  have hF (k : Unit) : AnalyticOnNhd ℂ (P.mark k) (closedBall (P.C k).center (P.C k).radius) := by
    cases k
    rw [hPM]
    exact fun _ _ => analyticAt_const
  have hV (k : Unit) : AnalyticOnNhd ℂ (S.V k) (closedBall (P.C k).center (P.C k).radius) :=
    fun z hz => StationaryPhaseFlow.analyticAt_variation P.n (P.α 0) (fun e => P.omitZero k (e ▸ hz))
  have hFold := objective_second_folded_integral P ht S hF hV
    (fun k z hz => by cases k; simpa only [hPC] using hrc (hPC ▸ hz)) (fun k z _ => by
      cases k
      rw [hPM]
      simp [m,map_ofNat])
  have hNonpos := objective_second_nonpos P ht (isLocalMax_objective P ht hMaxP hAdm)
  rw [hFold,Fintype.sum_unique] at hNonpos
  have hRR (z : ℂ) : S.R () z = initialR n p z := by
    change initialR P.n (P.α 0) z = _
    rw [hPN,hP0]
  have hm (z : ℂ) : (2 * m z)^2 = 1 := by norm_num [m]
  simp only [hPC,hPM,hRR,hm,mul_one] at hNonpos
  let F (z : ℂ) := I*K z/(2*z)
  have h0 : (0 : ℂ) ∉ closedBall c.center c.radius := by
    simpa only [mem_closedBall,dist_zero_left] using hc0.not_ge
  have hF' : DifferentiableOn ℂ F (closedBall c.center c.radius) := by
    intro z hz
    have hz0 : z ≠ 0 := fun e => h0 (e ▸ hz)
    exact (((analyticAt_const.mul (hKc z hz)).div (analyticAt_const.mul analyticAt_id)
      (mul_ne_zero (by norm_num) hz0)).differentiableAt.differentiableWithinAt)
  have hEq : EqOn (fun z => (I/(2*z)) * initialR n p z) (fun z => (z-s)⁻¹ * F z)
      (sphere c.center c.radius) := by
    intro z hz
    have hz0 : z ≠ 0 := fun e => h0 (e ▸ sphere_subset_closedBall hz)
    have hzS : z ≠ s := fun e => (ne_of_lt hi) (e ▸ hz)
    have hqp := (hqc z (sphere_subset_closedBall hz) hzS).eq_of_nhds
    rw [pow_one] at hqp
    change (I/(2*z))*initialR n p z = (z-s)⁻¹ * F z
    rw [hqp]
    dsimp [F]
    ring
  rw [circleIntegral.integral_congr hc.le hEq] at hNonpos
  have hCl := (hF'.mono closure_ball_subset_closedBall).diffContOnCl
  have hC := hCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hi
  change ((2 * (Real.pi : ℂ) * I)⁻¹ * (∮ z in C(c.center,c.radius), (z-s)⁻¹ * F z)) = F s at hC
  rw [hC] at hNonpos
  exact hNonpos
theorem simple_mass_reflected {ι : Type*} [Fintype ι] {n : ℕ} (hn : n ≠ 0)
    (p : Shape ι) {s : ℂ} (hs : ‖s‖ = 1) (hsr : reflect s = s)
    (ha : ∀ i, site (p.1 i) ≠ s)
    {K : ℂ → ℂ} (hK : ContinuousAt K s)
    (hEq : ∀ᶠ z in 𝓝 s, z ≠ s → initialR n p z = K z / (z-s)) :
    conj ((-I)*K s/(2*s)) = (-I)*K s/(2*s) := by
  have hs0 : s ≠ 0 := by intro e; simp [e] at hs
  have hsi : conj s = s⁻¹ := by
    apply mul_right_cancel₀ hs0
    rw [Complex.conj_mul',hs,inv_mul_cancel₀ hs0]
    norm_num
  have hRef : ContinuousAt reflect s := by
    unfold reflect
    exact continuous_star.continuousAt.inv₀ (by simpa using hs0)
  have hcr : Tendsto reflect (𝓝 s) (𝓝 s) := by simpa only [hsr] using hRef.tendsto
  have hConjK : Tendsto (fun z : ℂ => conj (K (reflect z))) (𝓝 s) (𝓝 (conj (K s))) :=
    (Complex.continuous_conj.continuousAt (x := K s)).tendsto.comp
      (hK.tendsto.comp (f := reflect) hcr)
  have hFac : Tendsto (fun z : ℂ => -(z*s)) (𝓝 s) (𝓝 (-(s*s))) :=
    ((continuousAt_id.mul continuousAt_const).neg).tendsto
  have hT : Tendsto (fun z : ℂ => -(z*s) * conj (K (reflect z))) (𝓝 s)
      (𝓝 (-(s*s) * conj (K s))) := hFac.mul hConjK
  have hAtom : ∀ᶠ z in 𝓝 s, ∀ i, site (p.1 i) ≠ z := by
    apply eventually_all.mpr
    intro i
    exact (eventually_ne_nhds (ha i).symm).mono fun _ h => h.symm
  have hRefEq : ∀ᶠ z in 𝓝 s, reflect z ≠ s → initialR n p (reflect z) = K (reflect z) / (reflect z-s) := hcr hEq
  have he : K =ᶠ[𝓝[≠] s] fun z => -(z*s)*conj (K (reflect z)) := by
    filter_upwards [hEq.filter_mono nhdsWithin_le_nhds, hRefEq.filter_mono nhdsWithin_le_nhds,
      hAtom.filter_mono nhdsWithin_le_nhds, (eventually_ne_nhds hs0).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := ({s} : Set ℂ)ᶜ) (a := s)] with z hz hz' hza hz0 hp
    have hp' : z ≠ s := hp
    have hpr : reflect z ≠ s := by
      intro e
      exact hp' (by simpa only [reflect_reflect,hsr] using congrArg reflect e)
    have hdz := sub_ne_zero.mpr hp'
    have hsRel : conj (reflect z - s) = -(z-s)/(z*s) := by
      simp only [reflect,map_sub,map_inv₀,conj_conj,hsi]
      field_simp [hs0,hz0]
      ring
    have hq := initialR_reflected n hn p hz0 hza
    rw [hz' hpr,hz hp',map_div₀,hsRel] at hq
    calc
      K z = conj (K (reflect z)) / (-(z-s)/(z*s)) * (z-s) := ((eq_div_iff hdz).mp hq).symm
      _ = -(z*s) * conj (K (reflect z)) := by
        have hden := div_ne_zero (neg_ne_zero.mpr hdz) (mul_ne_zero hz0 hs0)
        field_simp [hden,hs0,hz0,hdz]
  have hK' : K s = -(s*s)*conj (K s) :=
    tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] s)
      (hK.mono_left nhdsWithin_le_nhds) (hT.mono_left nhdsWithin_le_nhds) he
  have hKc : conj (K s) = -K s/(s*s) :=
    (eq_div_iff (mul_ne_zero hs0 hs0)).mpr (by linear_combination hK')
  simp only [map_div₀,map_mul,map_neg,map_ofNat,conj_I,neg_neg,hsi,hKc]
  field_simp [hs0]
theorem positive_dual_pole_at_simple_phase {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {s : ℂ} (hs : ‖s‖ = 1) (hsr : reflect s = s) (ha : ∀ i, site (p.1 i) ≠ s)
    (hOrder : analyticOrderAt (phaseDeriv n p) s = 1) :
    ∃ (m : ℝ) (K : ℂ) (H : ℂ → ℂ), 0 ≤ m ∧ (m : ℂ) * (-2*s) = I*K ∧
      AnalyticAt ℂ H s ∧
      (fun z => I*(initialY n p z + initialR n p z)) =ᶠ[𝓝[≠] s] fun z => H z + I*K/(z-s) := by
  have hs0 : s ≠ 0 := by intro e; simp [e] at hs
  have hda := MixedContourPhaseZeros.analyticAt_phaseDeriv_off_atoms n p ha
  obtain ⟨U,hU,hUn,hd⟩ := (hda.analyticOrderAt_eq_natCast (n := 1)).mp (by simpa using hOrder)
  have hd' : phaseDeriv n p =ᶠ[𝓝 s] fun z => (z-s)*U z := by
    simpa only [Filter.EventuallyEq,pow_one,smul_eq_mul] using hd
  let N (z : ℂ) := I*z/(n:ℂ) * deriv (StationaryPhasePolynomial.variation n p) z
  let K (z : ℂ) := N z/U z
  have hN : AnalyticAt ℂ N s :=
    (analyticAt_const.mul analyticAt_id).div_const.mul
      (StationaryPhaseFlow.analyticAt_variation n p hs0).deriv
  have hK : AnalyticAt ℂ K s := hN.div hU hUn
  have hQ : ∀ᶠ z in 𝓝 s, z ≠ s → initialR n p z = K z/(z-s) := by
    filter_upwards [hd'] with z hz
    intro _
    unfold initialR
    rw [hz]
    simp only [K,N,div_eq_mul_inv,mul_inv_rev]
    ring
  have hQneg := quadratic_simple_pole_nonpos n hn p hMax hMass hSite hs ha hU hUn hK hd' hQ
  have hKr := simple_mass_reflected hn p hs hsr ha hK.continuousAt hQ
  obtain ⟨m,hm,hmK⟩ := mass_nonneg_of_quadratic hs0 hKr hQneg
  obtain ⟨J,hJ,hJe⟩ := exists_analytic_linear_factor (hK.sub analyticAt_const)
    (show K s-K s = 0 from sub_self _)
  let H (z : ℂ) := I*(initialY n p z + J z)
  refine ⟨m,K s,H,hm,hmK,analyticAt_const.mul ((analyticAt_initialY n p hs0).add hJ),?_⟩
  filter_upwards [hQ.filter_mono nhdsWithin_le_nhds,hJe.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := ({s} : Set ℂ)ᶜ) (a := s)] with z hz hJz hzs
  have h0 : z-s ≠ 0 := sub_ne_zero.mpr hzs
  have hKz : K z = K s+(z-s)*J z := by
    change K z-K s = (z-s)*J z at hJz
    linear_combination hJz
  rw [hz hzs,hKz]
  dsimp [H]
  rw [add_div,mul_div_cancel_left₀ _ h0]
  ring
theorem initialR_extension_at_atom {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i)) (i : ι) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R (site (p.1 i)) ∧
      initialR n p =ᶠ[𝓝[≠] (site (p.1 i))] R := by
  classical
  let b := site (p.1 i)
  let L (j : ι) (z : ℂ) := 2 * (p.2 j : ℂ) * site (p.1 j) / (site (p.1 j)-z)^2
  let U (z : ℂ) := (z-b)^2 * (1 + z/(n:ℂ) * ∑ j ∈ Finset.univ.erase i, L j z) +
    z/(n:ℂ) * (2*(p.2 i:ℂ)*b)
  have hb0 : b ≠ 0 := Complex.exp_ne_zero _
  have hN : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hAeach (j : ι) (hj : j ∈ Finset.univ.erase i) : AnalyticAt ℂ (L j) b := by
    have h := fun e => (Finset.mem_erase.mp hj).1 (hSite e)
    exact analyticAt_const.div ((analyticAt_const.sub analyticAt_id).pow _)
      (pow_ne_zero _ (sub_ne_zero.mpr h))
  have hU : AnalyticAt ℂ U b := by
    have hz : AnalyticAt ℂ (fun z : ℂ => z/(n:ℂ)) b := analyticAt_id.div_const
    exact ((((analyticAt_id.sub analyticAt_const).pow 2).mul (analyticAt_const.add
      (hz.mul (Finset.analyticAt_fun_sum _ hAeach)))).add (hz.mul analyticAt_const))
  have hU0 : U b ≠ 0 := by
    have hm : (p.2 i : ℂ) ≠ 0 := by exact_mod_cast (hMass i).ne'
    simpa [U] using mul_ne_zero (div_ne_zero hb0 hN)
      (mul_ne_zero (mul_ne_zero (show (2:ℂ) ≠ 0 by norm_num) hm) hb0)
  let R (z : ℂ) := ((I*z/(n:ℂ) * deriv (StationaryPhasePolynomial.variation n p) z) *
    (z-b)^2) / U z
  have hR : AnalyticAt ℂ R b := by
    have ha : AnalyticAt ℂ (fun z : ℂ => I*z/(n:ℂ)) b :=
      (analyticAt_const.mul analyticAt_id).div_const
    exact ((ha.mul (StationaryPhaseFlow.analyticAt_variation n p hb0).deriv).mul
      ((analyticAt_id.sub analyticAt_const).pow 2)).div hU hU0
  refine ⟨R,hR,?_⟩
  filter_upwards [(hU.continuousAt.eventually_ne hU0).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := ({b} : Set ℂ)ᶜ) (a := b)] with z hUn hbz
  have hbn : z-b ≠ 0 := sub_ne_zero.mpr hbz
  have hsum : ∑ j, L j z = (∑ j ∈ Finset.univ.erase i, L j z) + L i z :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have hId : (z-b)^2 * phaseDeriv n p z = U z := by
    unfold phaseDeriv
    change (z-b)^2*(1+z/(n:ℂ)*∑ j,L j z) = U z
    rw [hsum]
    let q := 2 * (p.2 i : ℂ) * b
    have hq : L i z = q/(z-b)^2 := by
      change q/(b-z)^2 = q/(z-b)^2
      rw [show (b-z)^2 = (z-b)^2 by ring]
    rw [hq]
    change (z-b)^2 * (1 + z/(n:ℂ) * ((∑ j ∈ Finset.univ.erase i, L j z) + q/(z-b)^2)) =
      (z-b)^2 * (1 + z/(n:ℂ) * ∑ j ∈ Finset.univ.erase i, L j z) + z/(n:ℂ)*q
    have hc : (z-b)^2*(q/(z-b)^2) = q := by
      rw [mul_comm,div_mul_cancel₀ _ (pow_ne_zero _ hbn)]
    linear_combination (z/(n:ℂ)) * hc
  have hd : phaseDeriv n p z ≠ 0 := by
    intro he
    exact hUn (by simpa [he] using hId.symm)
  unfold initialR R
  rw [← hId]
  field_simp [hd,hbn]
end Krzyz.Proofs.RealDualPoles
end Replay_RealDualPoles
noncomputable section Replay_SameDiskRegularCubic
namespace Krzyz.Proofs.SameDiskRegularCubic
open Complex Metric Set AtomMotion ContourAtomMotion ContourReflection
open SameDiskMaximizer Filter AtomicReflectedEvolution MixedContourReflection
open PhysicalCubic PhysicalObjectiveJets PhysicalYForcing PhysicalInteriorPhase
  MixedAtomicPhase MovingQuotientJets SameDiskTransport SameDiskContact
open scoped Topology ComplexConjugate ContDiff
theorem objective_third_folded_integral {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T) (D : StationaryData P t)
    (hA : ∀ k, AnalyticOnNhd ℂ (P.mark k) (closedBall (P.C k).center (P.C k).radius))
    (hR : ∀ k, AnalyticOnNhd ℂ (D.R k) (closedBall (P.C k).center (P.C k).radius))
    (href : ∀ k z, z ∈ closedBall (P.C k).center (P.C k).radius →
      reflect z ∈ closedBall (P.C k).center (P.C k).radius)
    (hreal : ∀ k z, z ∈ closedBall (P.C k).center (P.C k).radius →
      conj (P.mark k (reflect z)) = P.mark k z)
    (Q₁ : FirstQuotientExtension D) :
    iteratedDeriv 3 P.objective t =
      ∑ k, ((2 * (Real.pi : ℂ) * I)⁻¹ *
        (∮ z in C((P.C k).center, (P.C k).radius),
          (2 * P.mark k z)^3 * deriv (D.R k) z /
            ((2 * (P.n : ℂ)) * phaseDeriv P.n (P.α t) z))).re := by
  unfold PairedPath.objective
  rw [iteratedDeriv_objective_eq_contour P.G P.hn P.timeOpen ht
      P.smooth P.ode P.safe P.rpos P.rlt P.mark P.trace P.hol P.pos P.omitZero P.exterior
      P.reflectedExterior P.insideSources 2]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨J, hJ, hj⟩ := exists_folded_contact_quotient P ht D.toGeometry k (hA k) (href k)
  let B := physicalMark P.C P.G P.n (P.α t)
  let K := markJet P.C P.G P.n P.α t 1
  let d := phaseDeriv P.n (P.α t)
  let G (z : ℂ) := 2 * P.mark k z
  let A (z : ℂ) := I * z / (P.n : ℂ)
  let F (z : ℂ) := (G z)^3 * deriv (D.R k) z / ((2 * (P.n : ℂ)) * d z)
  let E (z : ℂ) := ((-I / z) / 2) *
    (-K z * G z * D.R k z + J z * G z * (B z + G z) * A z * deriv (D.R k) z)
  have hn : (P.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hn
  have hp (z : ℂ) (hz : z ∈ sphere (P.C k).center (P.C k).radius) : z ≠ D.pole k :=
    fun e => (ne_of_lt (D.poleInterior k)) (e ▸ hz)
  have h0 (z : ℂ) (hz : z ∈ closedBall (P.C k).center (P.C k).radius) : z ≠ 0 :=
    fun e => P.omitZero k (e ▸ hz)
  have hE : DifferentiableOn ℂ E (closedBall (P.C k).center (P.C k).radius) := by
    intro z hz
    have ha := D.offAtom k z hz
    have hα := P.smooth.contDiffAt (P.timeOpen.mem_nhds ht)
    have hKz : AnalyticAt ℂ K z := analytic_markJet P.C P.G P.n hα (P.safe t ht) 1 ha
    have hBz : AnalyticAt ℂ B z := analytic_mark_fixed P.C P.G P.n (P.α t) ha
    have hGz : AnalyticAt ℂ G z := analyticAt_const.mul (hA k z hz)
    have hAz : AnalyticAt ℂ A z := (analyticAt_const.mul analyticAt_id).div_const
    have hOuter : AnalyticAt ℂ (fun w : ℂ => (-I / w)/2) z :=
      (analyticAt_const.div analyticAt_id (h0 z hz)).div_const
    exact (hOuter.mul (((hKz.neg.mul hGz).mul (hR k z hz)).add
      (((((hJ z hz).mul hGz).mul (hBz.add hGz)).mul hAz).mul
      (hR k z hz).deriv))).differentiableAt.differentiableWithinAt
  have hF : ContinuousOn F (sphere (P.C k).center (P.C k).radius) := by
    intro z hz
    have hc := sphere_subset_closedBall hz
    have hD : ContinuousAt d z := by
      unfold d phaseDeriv
      fun_prop (disch := first | exact sub_ne_zero.mpr (D.offAtom k z hc _) |
        exact pow_ne_zero _ (sub_ne_zero.mpr (D.offAtom k z hc _)))
    have hGz : ContinuousAt G z := (analyticAt_const.mul (hA k z hc)).continuousAt
    exact (((hGz.pow 3).mul (hR k z hc).deriv.continuousAt).div
      (continuousAt_const.mul hD)
      (mul_ne_zero (mul_ne_zero (by norm_num) hn) (D.slopeNonzero k z hc (hp z hz)))).continuousWithinAt
  have he : EqOn (timeDeriv (fun s z => pairedNumerator P.n (P.α s) (P.mark k) z /
      phaseDeriv P.n (P.α s) z) t 2) (fun z => F z + E z)
        (sphere (P.C k).center (P.C k).radius) := by
    intro z hz
    have hc := sphere_subset_closedBall hz
    have hdn : d z ≠ 0 := D.slopeNonzero k z hc (hp z hz)
    have hb := (div_eq_iff hdn).mp (hj z hc (hp z hz))
    rw [hreal k z hc] at hb
    have hB : B z = G z + d z * J z := by
      dsimp [B,G,d]
      linear_combination hb
    rw [PhysicalCubicResidue.timeJet_paired_eq_spatial]
    change (P.mark k z * (-I / z)) * timeDeriv (PhysicalCubicTransport.quotient P) t 2 z = _
    rw [second_quotient_on_closedDisk P ht D Q₁ k hc (hp z hz)]
    change (P.mark k z * (-I / z)) *
      (B z^2 * (A z * deriv (D.R k) z) / d z - K z * D.R k z) = _
    have hF' : F z = ((-I / z) / 2) * (G z^3 * A z * deriv (D.R k) z / d z) := by
      dsimp [F,A]
      field_simp [hn,hdn,h0 z hc]
      ring_nf
      simp [Complex.I_sq]
    change _ = F z + E z
    rw [hF']
    dsimp only [E]
    rw [hB]
    dsimp only [G]
    field_simp [hdn,h0 z hc]
    ring
  rw [circleIntegral.integral_congr (P.C k).nonneg he,
    circleIntegral.integral_add (hF.circleIntegrable (P.C k).nonneg)
      ((hE.continuousOn.mono sphere_subset_closedBall).circleIntegrable (P.C k).nonneg),
    (hE.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero (P.C k).nonneg,
    add_zero]
theorem symmetric_cubic_tests_eq_zero (c : Contour) (s : ℂ) {n : ℕ} (hn : n ≠ 0)
    (hsi : s ∈ ball c.center c.radius)
    (hns : ∀ z ∈ closedBall c.center c.radius, z + s ≠ 0)
    (U R : ℂ → ℂ) (hU : AnalyticOnNhd ℂ U (closedBall c.center c.radius))
    (hUn : ∀ z ∈ closedBall c.center c.radius, U z ≠ 0)
    (hR : AnalyticOnNhd ℂ R (closedBall c.center c.radius))
    (hPlus : ((2 * (Real.pi : ℂ) * I)⁻¹ *
      (∮ z in C(c.center,c.radius), (1 + 2 * crossingMark s z)^3 * deriv R z /
        ((2 * (n : ℂ)) * ((z-s)^2 * U z)))).re = 0)
    (hMinus : ((2 * (Real.pi : ℂ) * I)⁻¹ *
      (∮ z in C(c.center,c.radius), (1 - 2 * crossingMark s z)^3 * deriv R z /
        ((2 * (n : ℂ)) * ((z-s)^2 * U z)))).re = 0) :
    (6 * (I/(s+s)) * deriv R s / ((2*(n:ℂ))*U s)).re = 0 := by
  let turn : ℂ := 2 * (Real.pi : ℂ) * I
  let F (z : ℂ) := 6 * (I/(z+s)) * deriv R z / ((2*(n:ℂ))*U z)
  let E (z : ℂ) := 2 * (z-s) * (I/(z+s))^3 * deriv R z / ((2*(n:ℂ))*U z)
  let P (z : ℂ) := (1 + 2 * crossingMark s z)^3 * deriv R z /
        ((2 * (n : ℂ)) * ((z-s)^2 * U z))
  let M (z : ℂ) := (1 - 2 * crossingMark s z)^3 * deriv R z /
        ((2 * (n : ℂ)) * ((z-s)^2 * U z))
  let B (z : ℂ) := (z-s)⁻¹ * F z
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h2n : (2*(n:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hn0
  have hp (z : ℂ) (hz : z ∈ sphere c.center c.radius) : z-s ≠ 0 := by
    exact sub_ne_zero.mpr (fun e => (ne_of_lt hsi) (e ▸ hz))
  have hV (z : ℂ) (hz : z ∈ closedBall c.center c.radius) :
      AnalyticAt ℂ (fun z => I/(z+s)) z :=
    analyticAt_const.div (analyticAt_id.add analyticAt_const) (hns z hz)
  have hF : DifferentiableOn ℂ F (closedBall c.center c.radius) := by
    intro z hz
    exact (((analyticAt_const.mul (hV z hz)).mul (hR z hz).deriv).div
      (analyticAt_const.mul (hU z hz)) (mul_ne_zero h2n (hUn z hz))).differentiableAt.differentiableWithinAt
  have hE : DifferentiableOn ℂ E (closedBall c.center c.radius) := by
    intro z hz
    have hP : AnalyticAt ℂ (fun u => 2 * (u-s) * (I/(u+s))^3 * deriv R u) z :=
      (((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul
        ((hV z hz).pow 3)).mul (hR z hz).deriv)
    have hQ : AnalyticAt ℂ (fun u => (2*(n:ℂ))*U u) z :=
      analyticAt_const.mul (hU z hz)
    exact (hP.div hQ (mul_ne_zero h2n (hUn z hz))).differentiableAt.differentiableWithinAt
  have hB : CircleIntegrable B c.center c.radius := by
    exact (((continuousOn_id.sub continuousOn_const).inv₀ hp).mul
      ((hF.continuousOn).mono sphere_subset_closedBall)).circleIntegrable c.nonneg
  have hEInt := ((hE.continuousOn).mono sphere_subset_closedBall).circleIntegrable c.nonneg
  have hInt (ε : ℂ) : CircleIntegrable (fun z => (1 + ε*(2 * crossingMark s z))^3 * deriv R z /
        ((2 * (n : ℂ)) * ((z-s)^2 * U z))) c.center c.radius := by
    apply ContinuousOn.circleIntegrable c.nonneg
    intro z hz
    have hc := sphere_subset_closedBall hz
    have hN : AnalyticAt ℂ (fun z => (1 + ε*(2 * crossingMark s z))^3 * deriv R z) z :=
      ((analyticAt_const.add (analyticAt_const.mul
        (analyticAt_const.mul (analyticAt_crossingMark s (hns z hc))))).pow 3).mul (hR z hc).deriv
    have hD : AnalyticAt ℂ (fun z => (2 * (n : ℂ)) * ((z-s)^2 * U z)) z :=
      analyticAt_const.mul (((analyticAt_id.sub analyticAt_const).pow 2).mul (hU z hc))
    exact (hN.div hD (mul_ne_zero h2n (mul_ne_zero (pow_ne_zero _ (hp z hz))
      (hUn z hc)))).continuousAt.continuousWithinAt
  have hP : CircleIntegrable P c.center c.radius := by simpa [P] using hInt 1
  have hM : CircleIntegrable M c.center c.radius := by simpa [M, sub_eq_add_neg] using hInt (-1)
  have hEq : EqOn (fun z => P z - M z) (fun z => B z + E z) (sphere c.center c.radius) := by
    intro z hz
    have hc := sphere_subset_closedBall hz
    dsimp [P,M,B,F,E]
    rw [crossingMark_factor]
    field_simp [h2n,hn0,hUn z hc,hns z hc,hp z hz]
    ring_nf
  have hCl := (hF.mono closure_ball_subset_closedBall).diffContOnCl
  have hC := hCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hsi
  have hZero : (∮ z in C(c.center,c.radius), E z) = 0 :=
    (hE.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero c.nonneg
  have hIter : ((turn⁻¹ * (∮ z in C(c.center,c.radius), P z - M z))).re = 0 := by
    rw [circleIntegral.integral_sub hP hM, mul_sub, Complex.sub_re]
    rw [show (turn⁻¹ * (∮ z in C(c.center,c.radius), P z)).re = 0 from hPlus,
      show (turn⁻¹ * (∮ z in C(c.center,c.radius), M z)).re = 0 from hMinus, sub_zero]
  rw [circleIntegral.integral_congr c.nonneg hEq, circleIntegral.integral_add hB hEInt,
    hZero, add_zero] at hIter
  have he : turn⁻¹ * (∮ z in C(c.center,c.radius), B z) = F s := by
    simpa only [smul_eq_mul] using hC
  rw [he] at hIter
  exact hIter
theorem deriv_eq_zero_of_symmetric_residue {s U r : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hs : ‖s‖ = 1) (hU : U ≠ 0)
    (hUr : conj U = s^4 * U)
    (hRr : conj (I * s * r) = I * s * r)
    (hzero : (6 * (I/(s+s)) * r / ((2*(n:ℂ))*U)).re = 0) :
    r = 0 := by
  have hs0 : s ≠ 0 := by intro e; simp [e] at hs
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hs2 : s+s ≠ 0 := by
    intro e
    exact hs0 (by linear_combination (1/2 : ℂ) * e)
  have hsi : conj s = s⁻¹ := by
    apply mul_right_cancel₀ hs0
    rw [Complex.conj_mul',hs,inv_mul_cancel₀ hs0]
    norm_num
  have hden : conj (s^2*U) = s^2*U := by
    simp only [map_mul, map_pow, hsi, hUr]
    field_simp [hs0]
  let X := (3/(2*(n:ℂ))) * ((I*s*r)/(s^2*U))
  have he : X = 6 * (I/(s+s)) * r / ((2*(n:ℂ))*U) := by
    dsimp [X]
    field_simp [hs0,hn0,hU,hs2]
    ring
  have hX : conj X = X := by
    simp only [X,map_mul,map_div₀,map_ofNat,map_natCast,hRr,hden]
  have hx : X = 0 := by
    apply Complex.ext
    · simpa only [he,Complex.zero_re] using hzero
    · have hi := congrArg Complex.im hX
      simp only [Complex.conj_im] at hi
      simp only [Complex.zero_im]
      linarith
  by_contra hr
  have ht : X ≠ 0 := mul_ne_zero
    (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hn0))
    (div_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero hs0) hr)
      (mul_ne_zero (pow_ne_zero _ hs0) hU))
  exact ht hx
theorem angular_deriv_of_extension_reflected {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : n ≠ 0) (p : Shape ι) {s : ℂ} (hs : s ≠ 0) (hfix : reflect s = s)
    (ha : ∀ i, site (p.1 i) ≠ s) {R : ℂ → ℂ} (hR : AnalyticAt ℂ R s)
    (hExt : initialR n p =ᶠ[𝓝[≠] s] R) :
    conj (I*s*deriv R s) = I*s*deriv R s := by
  have hRef : ContinuousAt reflect s := by
    unfold reflect
    exact continuous_star.continuousAt.inv₀ (by simpa using hs)
  have hRefAt : Tendsto reflect (𝓝 s) (𝓝 s) := by simpa only [hfix] using hRef.tendsto
  have hRefNe : Tendsto reflect (𝓝[≠] s) (𝓝[≠] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hRefAt.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin (s := ({s} : Set ℂ)ᶜ) (a := s)] with w hw
    intro h
    exact hw (Set.mem_singleton_iff.mpr (by simpa only [reflect_reflect,hfix] using congrArg reflect h))
  have hAtoms : ∀ᶠ w in 𝓝 s, ∀ i, site (p.1 i) ≠ w := by
    apply eventually_all.mpr
    intro i
    exact (eventually_ne_nhds (ha i).symm).mono (fun _ h => h.symm)
  have hPunc : ReflectedProjector.sharp R =ᶠ[𝓝[≠] s] R := by
    filter_upwards [hExt,hRefNe hExt,(eventually_ne_nhds hs).filter_mono nhdsWithin_le_nhds,
      hAtoms.filter_mono nhdsWithin_le_nhds] with w h h' hw hAtoms'
    change conj (R (reflect w)) = R w
    rw [← h, ← h']
    exact initialR_reflected n hn p hw hAtoms'
  have hSharp : ContinuousAt (ReflectedProjector.sharp R) s := by
    change Tendsto (fun w => conj (R (reflect w))) (𝓝 s) (𝓝 (conj (R (reflect s))))
    rw [hfix]
    exact (Complex.continuous_conj.continuousAt (x := R s)).tendsto.comp
      (hR.continuousAt.tendsto.comp (f := reflect) hRefAt)
  have hStarValue : ReflectedProjector.sharp R s = R s :=
    tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] s)
      (hSharp.mono_left nhdsWithin_le_nhds) (hR.continuousAt.mono_left nhdsWithin_le_nhds) hPunc
  have hNear : ReflectedProjector.sharp R =ᶠ[𝓝 s] R := by
    have hsup : 𝓝[≠] s ⊔ 𝓝[({s} : Set ℂ)] s = 𝓝 s := by
      rw [← nhdsWithin_union]
      simp
    change ∀ᶠ z in 𝓝 s, ReflectedProjector.sharp R z = R z
    rw [← hsup, eventually_sup]
    refine ⟨hPunc,?_⟩
    simpa using hStarValue
  have hD := angular_deriv_sharp (Q := R) hn hs (by rw [hfix]; exact hR.differentiableAt)
  rw [hNear.deriv_eq] at hD
  change (I*s/(n:ℂ))*deriv R s = conj ((I*reflect s/(n:ℂ))*deriv R (reflect s)) at hD
  rw [hfix] at hD
  simp only [div_mul_eq_mul_div, map_div₀, map_natCast] at hD
  have hn0 : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  exact ((div_left_inj' hn0).mp hD).symm
end Krzyz.Proofs.SameDiskRegularCubic
end Replay_SameDiskRegularCubic
noncomputable section Replay_RealDoublePhaseFlat
namespace Krzyz.Proofs.RealDoublePhaseFlat
open Complex Filter Set Metric AtomMotion ContourAtomMotion ContourReflection
open PhysicalCubic SameDiskTransport SameDiskContact SameDiskMaximizer
  SameDiskRegularCubic RealDoublePhase
open scoped Topology ComplexConjugate
theorem cubic_integral_eq_zero {ι : Type*} [Fintype ι]
    (P : PairedPath ι Unit) {t : ℝ} (ht : t ∈ P.T) (D : Geometry P t)
    (hMax : NormalizedGlobalMaximizer P.n (diskFunction (P.α t)))
    (hMass : ∀ i, 0 < (P.α t).2 i)
    (hAdm : ∀ u ∈ P.T, Admissible (diskFunction (P.α u)))
    (hsr : reflect (D.pole ()) = D.pole ())
    (hA : AnalyticOnNhd ℂ (P.mark ()) (closedBall (P.C ()).center (P.C ()).radius))
    (href : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      reflect z ∈ closedBall (P.C ()).center (P.C ()).radius)
    (hreal : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      conj (P.mark () (reflect z)) = P.mark () z)
    (R : ℂ → ℂ) (hR : AnalyticOnNhd ℂ R (closedBall (P.C ()).center (P.C ()).radius))
    (hEq : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius, z ≠ D.pole () →
      initialR P.n (P.α t) z = R z) :
    ((2 * (Real.pi : ℂ) * I)⁻¹ *
      (∮ z in C((P.C ()).center, (P.C ()).radius), (2 * P.mark () z)^3 * deriv R z /
          ((2 * (P.n : ℂ)) * phaseDeriv P.n (P.α t) z))).re = 0 := by
  let S₀ := stationaryData P t D hMax hMass
  let S : StationaryData P t :=
    { S₀ with
      R := fun _ => R
      regularR := fun k z hz _ => by cases k; exact hR z hz
      angularV := by
        intro k z hz hp
        cases k
        have he := S₀.angularV () z hz hp
        change _ = phaseDeriv P.n (P.α t) z * initialR P.n (P.α t) z at he
        rw [hEq z hz hp] at he
        exact he }
  have hA' (k : Unit) : AnalyticOnNhd ℂ (P.mark k) (closedBall (P.C k).center (P.C k).radius) := by
    cases k
    exact hA
  have hV' (k : Unit) : AnalyticOnNhd ℂ (S.V k) (closedBall (P.C k).center (P.C k).radius) :=
    fun z hz => StationaryPhaseFlow.analyticAt_variation P.n (P.α t) (fun e => P.omitZero k (e ▸ hz))
  have hRef' (k : Unit) : ∀ z ∈ closedBall (P.C k).center (P.C k).radius,
      reflect z ∈ closedBall (P.C k).center (P.C k).radius := by cases k; exact href
  have hReal' (k : Unit) : ∀ z ∈ closedBall (P.C k).center (P.C k).radius,
      conj (P.mark k (reflect z)) = P.mark k z := by cases k; exact hreal
  let L (k : Unit) (z : ℂ) := (2 * P.mark k z) * R z
  have hL (k : Unit) : AnalyticOnNhd ℂ (L k) (closedBall (P.C k).center (P.C k).radius) := by
    cases k
    intro z hz
    exact (analyticAt_const.mul (hA z hz)).mul (hR z hz)
  have hGR (k : Unit) (z : ℂ) (hz : z ∈ closedBall (P.C k).center (P.C k).radius)
      (_hp : z ≠ S.pole k) :
      L k z = (P.mark k z + conj (P.mark k (reflect z))) * S.R k z := by
    rw [hReal' k z hz]
    simp only [L,two_mul]
    rfl
  obtain ⟨Q₁⟩ := nonempty_firstQuotientExtension P ht S
    (fun k => by cases k; exact hsr) hA' hV' hRef' L hL hGR
  have h₂ := objective_second_eq_zero P ht S Q₁
  have h₃ := objective_third_eq_zero P ht (isLocalMax_objective P ht hMax hAdm) h₂
  have hC := objective_third_folded_integral P ht S hA'
    (fun k => by cases k; exact hR) hRef' hReal' Q₁
  rw [h₃,Fintype.sum_unique] at hC
  exact hC.symm
theorem extension_deriv_eq_zero_at_double_phase {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {s : ℂ} (hs : ‖s‖ = 1) (hsr : reflect s = s) (ha : ∀ i, site (p.1 i) ≠ s)
    (hOrder : analyticOrderAt (phaseDeriv n p) s = 2)
    (R : ℂ → ℂ) (hR : AnalyticAt ℂ R s) (hEq : initialR n p =ᶠ[𝓝[≠] s] R) :
    deriv R s = 0 := by
  have hs0 : s ≠ 0 := by intro e; simp [e] at hs
  have hda := MixedContourPhaseZeros.analyticAt_phaseDeriv_off_atoms n p ha
  obtain ⟨U,hU,hUn,hd⟩ := (hda.analyticOrderAt_eq_natCast (n := 2)).mp (by simpa using hOrder)
  have hd' : phaseDeriv n p =ᶠ[𝓝 s] fun z => (z-s)^2 * U z :=
    by simpa only [Filter.EventuallyEq,smul_eq_mul] using hd
  have hEq' : ∀ᶠ z in 𝓝 s, z ≠ s → initialR n p z = R z :=
    eventually_nhdsWithin_iff.mp hEq
  obtain ⟨c,hc,hc0,hi,hri,hrc,hns,hAtom,hSlope,hSafe,hUc,hUnc,hRc,hdc,hqc⟩ :=
    exists_source_disk n p hs ha hU hUn hR 0 hd' (by simpa only [pow_zero,div_one] using hEq')
  have h0 : (0 : ℂ) ∉ closedBall c.center c.radius := by
    simpa only [mem_closedBall,dist_zero_left] using hc0.not_ge
  have hTest (ε : ℝ) :
      ((2 * (Real.pi : ℂ) * I)⁻¹ *
        (∮ z in C(c.center,c.radius), (1 + (ε:ℂ) * (2 * crossingMark s z))^3 * deriv R z /
            ((2 * (n:ℂ)) * ((z-s)^2 * U z)))).re = 0 := by
    let m (z : ℂ) := (1 + (ε : ℂ) * (2 * crossingMark s z))/2
    have hm : AnalyticOnNhd ℂ m (closedBall c.center c.radius) := by
      intro z hz
      exact (analyticAt_const.add (analyticAt_const.mul
        (analyticAt_const.mul (analyticAt_crossingMark s (hns z hz))))).div_const
    obtain ⟨P,hPN,hPC,hPM,hP0,ht,hAdm⟩ := exists_marked_path
      n hn p hMass hSite c hc0 hc m hm hSafe
    let D : Geometry P 0 :=
      { pole := fun _ => s
        poleInterior := fun k => by cases k; simpa only [hPC] using hi
        sameDisk := fun k z hz => by cases k; simpa only [hPC] using hri (hPC ▸ hz)
        otherExterior := fun j _ _ k hne => by cases j; cases k; exact (hne rfl).elim
        offAtom := fun k z hz => by cases k; simpa only [hP0,hPC] using hAtom z (hPC ▸ hz)
        slopeNonzero := fun k z hz hp => by
          cases k
          simpa only [hPN,hP0,hPC] using hSlope z (hPC ▸ hz) hp }
    have hReal (z : ℂ) (hz : z ∈ closedBall (P.C ()).center (P.C ()).radius) :
        conj (P.mark () (reflect z)) = P.mark () z := by
      have hzc : z ∈ closedBall c.center c.radius := hPC ▸ hz
      rw [hPM]
      simp only [m,map_div₀,map_add,map_mul,map_one,map_ofNat,Complex.conj_ofReal,
        crossingMark_reflected s z hs (fun e => h0 (e ▸ hzc)) (hns z hzc)]
    have hzR (z : ℂ) (hz : z ∈ closedBall (P.C ()).center (P.C ()).radius) (hp : z ≠ D.pole ()) :
        initialR P.n (P.α 0) z = R z := by
      rw [hPN,hP0]
      simpa only [pow_zero,div_one] using (hqc z (hPC ▸ hz) hp).eq_of_nhds
    have hZero := cubic_integral_eq_zero P ht D
      (by simpa only [hPN,hP0] using hMax) (by simpa only [hP0] using hMass)
      hAdm hsr (by simpa only [hPC,hPM] using hm)
      (fun z hz => by simpa only [hPC] using hrc (hPC ▸ hz)) hReal R (by simpa only [hPC] using hRc) hzR
    rw [hPN,hPC,hPM,hP0] at hZero
    have hmark (z : ℂ) : 2*m z = 1 + (ε:ℂ) * (2 * crossingMark s z) := by
      dsimp [m]
      ring
    simp only [hmark] at hZero
    rw [circleIntegral.integral_congr hc.le
      (g := fun z => (1 + (ε:ℂ) * (2 * crossingMark s z))^3 * deriv R z /
        ((2 * (n:ℂ)) * ((z-s)^2 * U z))) (fun z hz => by
          rw [hdc z (sphere_subset_closedBall hz)])] at hZero
    exact hZero
  have hSimp := symmetric_cubic_tests_eq_zero c s hn hi hns U R hUc hUnc hRc
    (by simpa using hTest 1) (by simpa [sub_eq_add_neg] using hTest (-1))
  obtain ⟨_,hUr⟩ := leading_coefficients_reflected hn p hs hsr hi hri h0 hAtom
    hU.continuousAt (K := fun z => (z-s)*R z) ((continuousAt_id.sub continuousAt_const).mul hR.continuousAt)
    (fun z hz => hdc z (ball_subset_closedBall hz)) (by
      intro z hz hp
      have hq := (hqc z (ball_subset_closedBall hz) hp).eq_of_nhds
      rw [pow_zero,div_one] at hq
      rw [hq,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hp)])
  exact deriv_eq_zero_of_symmetric_residue hn hs hUn hUr
    (angular_deriv_of_extension_reflected hn p hs0 hsr ha hR hEq) hSimp
end Krzyz.Proofs.RealDoublePhaseFlat
end Replay_RealDoublePhaseFlat
noncomputable section Replay_RealPhaseCrossings
namespace Krzyz.Proofs.RealPhaseCrossings
open Complex Filter Metric Set AtomMotion ContourAtomMotion ContourReflection
open RealDualOrigin RealDualSign RealDualRepresentation RealDualPoles RealDoublePhase
  RealDoublePhaseFlat SameDiskMaximizer
open scoped Topology ComplexConjugate
theorem eventualEq_of_punctured {F G : ℂ → ℂ} {s : ℂ}
    (hF : ContinuousAt F s) (hG : ContinuousAt G s)
    (he : F =ᶠ[𝓝[≠] s] G) : F =ᶠ[𝓝 s] G := by
  have hs : F s = G s :=
    tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] s)
      (hF.mono_left nhdsWithin_le_nhds) (hG.mono_left nhdsWithin_le_nhds) he
  have hsup : 𝓝[≠] s ⊔ 𝓝[({s} : Set ℂ)] s = 𝓝 s := by
    rw [← nhdsWithin_union]
    simp
  change ∀ᶠ z in 𝓝 s, F z = G z
  rw [← hsup,eventually_sup]
  exact ⟨he,by simpa using hs⟩
theorem all_simple_of_real_phase_classification {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    (hCoeff : 0 < (coeff n (diskFunction p)).re)
    (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, ‖z‖ = 1 ∧ (∀ i, site (p.1 i) ≠ z) ∧
      (analyticOrderAt (phaseDeriv n p) z = 1 ∨ analyticOrderAt (phaseDeriv n p) z = 2))
    (hZero : ∀ z : ℂ, (∀ i, site (p.1 i) ≠ z) → phaseDeriv n p z = 0 → z ∈ Z) :
    ∀ s ∈ Z, analyticOrderAt (phaseDeriv n p) s = 1 := by
  classical
  let S := Z.filter fun z => analyticOrderAt (phaseDeriv n p) z = 1
  let T := Z.filter fun z => analyticOrderAt (phaseDeriv n p) z = 2
  let a (i : ↥S) : ℂ := i
  let B : Set ℂ := Set.range (fun i => site (p.1 i)) ∪ (T : Set ℂ)
  let D (z : ℂ) := I*(initialY n p z + initialR n p z)
  have hS (i : ↥S) : ‖a i‖ = 1 ∧ (∀ j, site (p.1 j) ≠ a i) ∧
      analyticOrderAt (phaseDeriv n p) (a i) = 1 := by
    have h := Finset.mem_filter.mp i.property
    exact ⟨(hZ _ h.1).1,(hZ _ h.1).2.1,h.2⟩
  have hBB : B.Finite := (Set.finite_range _).union T.finite_toSet
  have hBfixed (z : ℂ) (hz : z ∈ B) : reflect z = z := by
    rcases hz with ⟨i,hi⟩ | ht
    · subst z; exact unit_reflection (norm_site _)
    · exact unit_reflection (hZ z (Finset.mem_filter.mp ht).1).1
  choose m K H hm hmk hH hPole using fun i : ↥S =>
    positive_dual_pole_at_simple_phase n hn p hMax hMass hSite (hS i).1
      (unit_reflection (hS i).1) (hS i).2.1 (hS i).2.2
  have hAux (z : ℂ) (hz : z ∈ B) :
      ∃ U : ℂ → ℂ, AnalyticAt ℂ U z ∧ D =ᶠ[𝓝[≠] z] U := by
    have hRz : ∃ R : ℂ → ℂ, AnalyticAt ℂ R z ∧ initialR n p =ᶠ[𝓝[≠] z] R := by
      rcases hz with ⟨i,hi⟩ | hT
      · subst z; exact initialR_extension_at_atom n hn p hMass hSite i
      · have h := Finset.mem_filter.mp hT
        exact initialR_regular_at_double_phase n hn p hMax hMass hSite
          (hZ z h.1).1 (unit_reflection (hZ z h.1).1) (hZ z h.1).2.1 h.2
    have hz0 : z ≠ 0 := by
      rcases hz with ⟨i,hi⟩ | hT
      · subst z; exact Complex.exp_ne_zero _
      · have hnorm := (hZ z (Finset.mem_filter.mp hT).1).1
        intro e; simp [e] at hnorm
    obtain ⟨R,hR,hRe⟩ := hRz
    exact ⟨fun w => I*(initialY n p w + R w),
      analyticAt_const.mul ((analyticAt_initialY n p hz0).add hR),
      hRe.mono fun _ e => by simp [D,e]⟩
  have hAtom (z : ℂ) (hz : z ∉ B) (i : ι) : site (p.1 i) ≠ z :=
    fun e => hz (Or.inl ⟨i,e⟩)
  have hDNonzero (z : ℂ) (hz : z ∉ B) (hza : ∀ i, a i ≠ z) : phaseDeriv n p z ≠ 0 := by
    intro hzero
    have hzZ := hZero z (hAtom z hz) hzero
    rcases (hZ z hzZ).2.2 with h | h
    · exact hza ⟨z,Finset.mem_filter.mpr ⟨hzZ,h⟩⟩ rfl
    · exact hz (Or.inr (Finset.mem_filter.mpr ⟨hzZ,h⟩))
  have hReg (z : ℂ) (hz0 : z ≠ 0) (hza : ∀ i,a i ≠ z) (hzB : z ∉ B) :
      AnalyticAt ℂ D z := by
    have hAng : AnalyticAt ℂ (fun w : ℂ => I*w/(n:ℂ)) z :=
      (analyticAt_const.mul analyticAt_id).div_const
    have hR : AnalyticAt ℂ (initialR n p) z :=
      (hAng.mul (StationaryPhaseFlow.analyticAt_variation n p hz0).deriv).div
        (MixedContourPhaseZeros.analyticAt_phaseDeriv_off_atoms n p (hAtom z hzB))
        (hDNonzero z hzB hza)
    exact analyticAt_const.mul ((analyticAt_initialY n p hz0).add hR)
  have hRfl (z : ℂ) (hz0 : z ≠ 0) (_ : ∀ i,a i ≠ z) (hzB : z ∉ B) :
      conj (D (reflect z)) = -D z := by
    simp only [D,map_mul,conj_I,map_add,initialY_reflected,
      initialR_reflected n hn p hz0 (hAtom z hzB),neg_mul]
  obtain ⟨U,hU,hU0,hUe⟩ := dual_origin_extension n hn p hMax hMass
  obtain ⟨hRepresent,hValue⟩ := representation_of_finite_anti_reflected_poles
    a (fun i => (hS i).1) Subtype.val_injective m K hmk B hBB hBfixed D hAux hReg hRfl
    ⟨U,hU,by rw [hU0,Complex.conj_ofReal],hUe⟩ (fun i => ⟨H i,hH i,hPole i⟩)
  have hmPos : ∃ i, 0 < m i := by
    have hV := congrArg Complex.re (hValue U hU hUe)
    rw [hU0,Complex.ofReal_re,Complex.re_sum] at hV
    simp only [Complex.ofReal_re] at hV
    by_contra! he
    exact (not_lt_of_ge (Finset.sum_nonpos fun i _ => he i)) (hV ▸ hCoeff)
  intro s hsZ
  have ⟨hsNorm,hsAtom,hsOrder⟩ := hZ s hsZ
  rcases hsOrder with h | h
  · exact h
  exfalso
  have hs0 : s ≠ 0 := by intro e; simp [e] at hsNorm
  have hsa (i : ↥S) : a i ≠ s := by
    intro e
    have he := (hS i).2.2
    rw [e,h] at he
    norm_num at he
  obtain ⟨R,hR,hRe⟩ := initialR_regular_at_double_phase n hn p hMax hMass hSite
    hsNorm (unit_reflection hsNorm) hsAtom h
  have hFlat := extension_deriv_eq_zero_at_double_phase n hn p hMax hMass hSite
    hsNorm (unit_reflection hsNorm) hsAtom h R hR hRe
  let F (z : ℂ) := initialY n p z + R z
  let G (z : ℂ) := ∑ i, (-I)*((m i:ℂ)*RealDualSign.kernel (a i) z)
  have hF : AnalyticAt ℂ F s := (analyticAt_initialY n p hs0).add hR
  have hG : AnalyticAt ℂ G s := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact analyticAt_const.mul (analyticAt_const.mul
      ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id)
        (sub_ne_zero.mpr (hsa i))))
  have hBDiff : (B \ {s}).Finite := hBB.sdiff
  have hBOpen : IsOpen ((B \ {s})ᶜ) := hBDiff.isClosed.isOpen_compl
  have hBFull : (B \ {s})ᶜ ∈ 𝓝 s := hBOpen.mem_nhds (by simp)
  have hBNear : ∀ᶠ z in 𝓝[≠] s, z ∈ (B \ {s})ᶜ := mem_nhdsWithin_of_mem_nhds hBFull
  have hN : ∀ᶠ z in 𝓝[≠] s, z ∉ B := by
    filter_upwards [hBNear,self_mem_nhdsWithin (s := ({s} : Set ℂ)ᶜ) (a := s)]
      with z hz hzs h
    exact hz ⟨h,hzs⟩
  have hNotPole : ∀ᶠ z in 𝓝[≠] s, ∀ i, a i ≠ z := by
    apply eventually_all.mpr
    intro i
    exact ((eventually_ne_nhds (hsa i).symm).mono fun _ e => e.symm).filter_mono nhdsWithin_le_nhds
  have hP : F =ᶠ[𝓝[≠] s] G := by
    filter_upwards [hN,hNotPole,hRe,(eventually_ne_nhds hs0).filter_mono nhdsWithin_le_nhds]
      with z hzB hza hRz hz0
    have he := hRepresent z hz0 hza hzB
    have hIG : G z = (-I)*(∑ i, (m i:ℂ)*RealDualSign.kernel (a i) z) := by
      unfold G
      rw [Finset.mul_sum]
    rw [hIG,← he]
    dsimp [D,F]
    rw [hRz,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  have hNear := eventualEq_of_punctured hF.continuousAt hG.continuousAt hP
  have hNeg := angular_sum_neg (F := F) a m hn hsNorm (fun i => (hS i).1) hsa hm hmPos hNear
  have hSt : (I*s/(n:ℂ)) * deriv (initialY n p) s =
      phaseDeriv n p s * StationaryPhasePolynomial.variation n p s :=
    (StationarySpatialDefect.angular_deriv_Y hn p hs0).trans
      (stationary_slice n hn p hMax hMass hs0 hsAtom)
  have hNo := not_crossing_of_regular_dual (F := F) (d := phaseDeriv n p) (V := StationaryPhasePolynomial.variation n p)
    (Filter.EventuallyEq.refl ..) (analyticAt_initialY n p hs0).differentiableAt hR.differentiableAt hSt hFlat hNeg
  have hOrderNonzero : analyticOrderAt (phaseDeriv n p) s ≠ 0 := by rw [h]; norm_num
  exact hNo ((analyticOrderAt_ne_zero.mp hOrderNonzero).2)
theorem all_simple_of_off_circle_exclusion {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    (hCoeff : 0 < (coeff n (diskFunction p)).re)
    (hCircle : ∀ z : ℂ, (∀ i, site (p.1 i) ≠ z) → phaseDeriv n p z = 0 → ‖z‖ = 1)
    {s : ℂ} (hs : ∀ i, site (p.1 i) ≠ s) (hz : phaseDeriv n p s = 0) :
    analyticOrderAt (phaseDeriv n p) s = 1 := by
  classical
  let H := RealPhaseZeroSet.phase_zeros_finite n p
  let Z := H.toFinset
  have hZN (w : ℂ) : w ∈ Z ↔ (∀ i, site (p.1 i) ≠ w) ∧ phaseDeriv n p w = 0 :=
    Set.Finite.mem_toFinset H
  have hClass (w : ℂ) (hw : w ∈ Z) : ‖w‖ = 1 ∧ (∀ i, site (p.1 i) ≠ w) ∧
      (analyticOrderAt (phaseDeriv n p) w = 1 ∨ analyticOrderAt (phaseDeriv n p) w = 2) := by
    obtain ⟨ha,hd⟩ := (hZN w).mp hw
    exact ⟨hCircle w ha hd,ha,RealPhaseCurvature.analyticOrder_eq_one_or_two n hn p hMass
      (hCircle w ha hd) ha hd⟩
  exact all_simple_of_real_phase_classification n hn p hMax hMass hSite hCoeff Z hClass
    (fun w ha hd => (hZN w).mpr ⟨ha,hd⟩) s ((hZN s).mpr ⟨hs,hz⟩)
end Krzyz.Proofs.RealPhaseCrossings
end Replay_RealPhaseCrossings
