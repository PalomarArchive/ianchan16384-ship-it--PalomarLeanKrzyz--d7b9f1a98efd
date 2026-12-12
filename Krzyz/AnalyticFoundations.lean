module

public import Mathlib

/-! # The unit disk, atomic motion, contour calculus and the sharp model -/

@[expose] public section

set_option maxHeartbeats 1600000

-- Source file: Krzyz/Statement.lean
section Source_Krzyz_Statement

noncomputable section
namespace Krzyz
def disk : Set ℂ := Metric.ball 0 1
def Admissible (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f disk ∧ ∀ z ∈ disk, f z ≠ 0 ∧ ‖f z‖ < 1
def coeff (n : ℕ) (f : ℂ → ℂ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)
def bound : ℝ := 2 / Real.exp 1
def model (n : ℕ) (η ξ z : ℂ) : ℂ :=
  η * Complex.exp (-((1 - ξ * z ^ n) / (1 + ξ * z ^ n)))
def IsCanonical (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ η ξ : ℂ, ‖η‖ = 1 ∧ ‖ξ‖ = 1 ∧ Set.EqOn f (model n η ξ) disk
def Conjecture : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (f : ℂ → ℂ), Admissible f →
    ‖coeff n f‖ ≤ bound ∧ (‖coeff n f‖ = bound ↔ IsCanonical n f)
@[simp] theorem mem_disk {z : ℂ} : z ∈ disk ↔ ‖z‖ < 1 := by
  simp [disk, Metric.mem_ball]
@[simp] theorem zero_mem_disk : (0 : ℂ) ∈ disk := by simp
theorem coeff_eq_of_eqOn {f g : ℂ → ℂ} (h : Set.EqOn f g disk) (n : ℕ) :
    coeff n f = coeff n g := by
  exact congrArg (fun c : ℂ => c / (n.factorial : ℂ))
    ((h.iteratedDeriv_of_isOpen Metric.isOpen_ball n) zero_mem_disk)
theorem taylor_eq {f : ℂ → ℂ} (hf : Admissible f) {z : ℂ} (hz : z ∈ disk) :
    ∑' n : ℕ, coeff n f * z ^ n = f z := by
  simpa only [coeff, sub_zero, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    using Complex.taylorSeries_eq_on_ball' (c := 0) (r := 1) (hz := hz) hf.1
end Krzyz

end
end Source_Krzyz_Statement

-- Source file: Krzyz/AtomMotion.lean
section Source_Krzyz_AtomMotion

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Krzyz.AtomMotion
abbrev Shape (ι : Type*) := (ι → ℝ) × (ι → ℝ)
def site (angle : ℝ) : ℂ := Complex.exp ((angle : ℂ) * Complex.I)
@[simp] theorem norm_site (angle : ℝ) : ‖site angle‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I angle
def kernel (angle : ℝ) (z : ℂ) : ℂ :=
  (site angle + z) / (site angle - z)
def exponent {ι : Type*} [Fintype ι] (p : Shape ι) (z : ℂ) : ℂ :=
  ∑ i, (p.2 i : ℂ) * kernel (p.1 i) z
def diskFunction {ι : Type*} [Fintype ι] (p : Shape ι) (z : ℂ) : ℂ :=
  Complex.exp (-exponent p z)
theorem site_sub_ne_zero (angle : ℝ) {z : ℂ} (hz : z ∈ disk) :
    site angle - z ≠ 0 := by
  intro h
  have he : site angle = z := sub_eq_zero.mp h
  have hn := mem_disk.mp hz
  rw [← he, norm_site] at hn
  exact (lt_irrefl _) hn
theorem kernel_re_pos (angle : ℝ) {z : ℂ} (hz : z ∈ disk) :
    0 < (kernel angle z).re := by
  have hden : 0 < Complex.normSq (site angle - z) :=
    Complex.normSq_pos.mpr (site_sub_ne_zero angle hz)
  have hs : Complex.normSq (site angle) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_site, one_pow]
  have hzsq : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [mem_disk.mp hz, norm_nonneg z]
  have hformula : (kernel angle z).re =
      (Complex.normSq (site angle) - Complex.normSq z) / Complex.normSq (site angle - z) := by
    rw [kernel, Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.normSq_apply]
    ring
  rw [hformula, hs]
  exact div_pos (sub_pos.mpr hzsq) hden
theorem admissible_diskFunction {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : Shape ι} (hp : ∀ i, 0 < p.2 i) : Admissible (diskFunction p) := by
  constructor
  · intro z hz
    have hterm (i : ι) : DifferentiableAt ℂ (fun w ↦ (p.2 i : ℂ) * kernel (p.1 i) w) z := by
      unfold kernel
      exact (differentiableAt_const _).mul
        (((differentiableAt_const _).add differentiableAt_id).div
          ((differentiableAt_const _).sub differentiableAt_id) (site_sub_ne_zero _ hz))
    have hsum : DifferentiableAt ℂ (exponent p) z := by
      unfold exponent
      exact DifferentiableAt.fun_sum fun i _ ↦ hterm i
    exact ((Complex.differentiableAt_exp.comp z hsum.neg)).differentiableWithinAt
  · intro z hz
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    have hpos : 0 < (exponent p z).re := by
      simp only [exponent, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact Finset.sum_pos (fun i _ ↦ mul_pos (hp i) (kernel_re_pos _ hz)) Finset.univ_nonempty
    rw [diskFunction, Complex.norm_exp, Complex.neg_re, ← Real.exp_zero, Real.exp_lt_exp]
    exact neg_lt_zero.mpr hpos
def velocity {ι : Type*} (v : Shape ι → ι → ℝ)
    (v' : Shape ι → ι → ℝ) (p : Shape ι) : Shape ι :=
  (v p, fun i ↦ p.2 i * v' p i)
def exponentVelocity {ι : Type*} [Fintype ι] (p dp : Shape ι) (z : ℂ) : ℂ :=
  ∑ i, ((dp.2 i : ℂ) * kernel (p.1 i) z -
    (p.2 i : ℂ) * (2 * z * site (p.1 i) * Complex.I * (dp.1 i : ℂ) /
      (site (p.1 i) - z) ^ 2))
theorem hasDerivAt_exponent_off_sites {ι : Type*} [Fintype ι] {α : ℝ → Shape ι}
    {dp : Shape ι} {t : ℝ} (hα : HasDerivAt α dp t) {z : ℂ}
    (hsite : ∀ i, site ((α t).1 i) ≠ z) :
    HasDerivAt (fun s ↦ exponent (α s) z) (exponentVelocity (α t) dp z) t := by
  have hangle : HasDerivAt (fun s ↦ (α s).1) dp.1 t := by
    simpa using hα.hasFDerivAt.fst.hasDerivAt
  have hmass : HasDerivAt (fun s ↦ (α s).2) dp.2 t := by
    simpa using hα.hasFDerivAt.snd.hasDerivAt
  unfold exponent exponentVelocity
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have ha := (hasDerivAt_pi.mp hangle i).ofReal_comp
  have hb := (hasDerivAt_pi.mp hmass i).ofReal_comp
  have hs := (ha.mul_const Complex.I).cexp
  have hne := sub_ne_zero.mpr (hsite i)
  have hk : HasDerivAt (fun s ↦ kernel ((α s).1 i) z)
      (-(2 * z * site ((α t).1 i) * Complex.I * (dp.1 i : ℂ) /
        (site ((α t).1 i) - z) ^ 2)) t := by
    change HasDerivAt (fun s ↦ (site ((α s).1 i) + z) / (site ((α s).1 i) - z)) _ t
    change HasDerivAt (fun s ↦ site ((α s).1 i))
      (site ((α t).1 i) * ((dp.1 i : ℂ) * Complex.I)) t at hs
    have hd := (hs.add_const z).fun_div (hs.sub_const z) hne
    convert hd using 1 <;> first | rfl | (field_simp [hne]; ring)
  convert hb.fun_mul hk using 1 <;> first | rfl | ring
theorem hasDerivAt_exponent {ι : Type*} [Fintype ι] {α : ℝ → Shape ι}
    {dp : Shape ι} {t : ℝ} (hα : HasDerivAt α dp t) {z : ℂ} (hz : z ∈ disk) :
    HasDerivAt (fun s ↦ exponent (α s) z) (exponentVelocity (α t) dp z) t :=
  hasDerivAt_exponent_off_sites hα (fun i ↦ sub_ne_zero.mp (site_sub_ne_zero ((α t).1 i) hz))
theorem hasDerivAt_diskFunction {ι : Type*} [Fintype ι] {α : ℝ → Shape ι}
    {dp : Shape ι} {t : ℝ} (hα : HasDerivAt α dp t) {z : ℂ} (hz : z ∈ disk) :
    HasDerivAt (fun s ↦ diskFunction (α s) z)
      (diskFunction (α t) z * (-exponentVelocity (α t) dp z)) t :=
  ((hasDerivAt_exponent hα hz).neg).cexp
theorem exists_admissible_motion {ι : Type*} [Fintype ι] [Nonempty ι]
    {v v' : Shape ι → ι → ℝ} {p : Shape ι} {u : Set (Shape ι)}
    (hu : IsOpen u) (hpu : p ∈ u)
    (hv : ContDiffOn ℝ ∞ (velocity v v') u)
    (hp : ∀ i, 0 < p.2 i) (hsite : Function.Injective fun i ↦ site (p.1 i)) :
    ∃ α : ℝ → Shape ι, α 0 = p ∧ ∃ ε > (0 : ℝ),
      ContDiffOn ℝ ∞ α (Ioo (-ε) ε) ∧
      ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt α (velocity v v' (α t)) t ∧
        (∀ i, 0 < (α t).2 i) ∧
        Function.Injective (fun i ↦ site ((α t).1 i)) ∧
        Admissible (diskFunction (α t)) := by
  have hv₁ : ContDiffAt ℝ 1 (velocity v v') p :=
    (hv.of_le (by simp)).contDiffAt (hu.mem_nhds hpu)
  obtain ⟨α, hα0, e, he, hα⟩ :=
    hv₁.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at hα
  have hnear : Ioo (-e) e ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr he) he
  have hcont : ContinuousAt α 0 := (hα 0 (mem_of_mem_nhds hnear)).continuousAt
  have hpositive : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < (α t).2 i := by
    apply eventually_all.mpr
    intro i
    exact (continuousAt_const (y := (0 : ℝ))).eventually_lt
      ((continuous_apply i).continuousAt.comp hcont.snd)
      (by simpa only [hα0] using hp i)
  have hdist : ∀ᶠ t in 𝓝 (0 : ℝ), Function.Injective (fun i ↦ site ((α t).1 i)) := by
    have hs (i : ι) : ContinuousAt (fun t ↦ site ((α t).1 i)) 0 := by
      have hsiteCont : Continuous site := by unfold site; fun_prop
      exact hsiteCont.continuousAt.comp ((continuous_apply i).continuousAt.comp hcont.fst)
    change ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, site ((α t).1 i) = site ((α t).1 j) → i = j
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ ↦ hij
    · have hne : site ((α 0).1 i) ≠ site ((α 0).1 j) := by
        rw [hα0]
        exact fun ht ↦ hij (hsite ht)
      exact ((hs i).sub (hs j)).eventually_ne (sub_ne_zero.mpr hne) |>.mono
        fun _ ht heq ↦ (ht (sub_eq_zero.mpr heq)).elim
  have hinU : ∀ᶠ t in 𝓝 (0 : ℝ), α t ∈ u :=
    hcont (hu.mem_nhds (hα0.symm ▸ hpu))
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ),
      t ∈ Ioo (-e) e ∧ α t ∈ u ∧ (∀ i, 0 < (α t).2 i) ∧
        Function.Injective (fun i ↦ site ((α t).1 i)) :=
    (show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-e) e from hnear).and
      (hinU.and (hpositive.and hdist))
  obtain ⟨ε, hε, hs⟩ := Metric.eventually_nhds_iff_ball.mp hall
  have hgood (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :=
    hs t (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact abs_lt.mpr ht)
  have hder (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :=
    hα t (hgood t ht).1
  have hdiff : DifferentiableOn ℝ α (Ioo (-ε) ε) :=
    fun t ht ↦ (hder t ht).differentiableAt.differentiableWithinAt
  have hmaps : MapsTo α (Ioo (-ε) ε) u := fun t ht ↦ (hgood t ht).2.1
  have hsmooth (q : ℕ) : ContDiffOn ℝ q α (Ioo (-ε) ε) := by
    induction q with
    | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using hdiff.continuousOn
    | succ q ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨hdiff, by simp, ?_⟩
      exact (((contDiffOn_infty.mp hv) q).comp ih hmaps).congr fun t ht ↦ (hder t ht).deriv
  refine ⟨α, hα0, ε, hε, contDiffOn_infty.mpr hsmooth, ?_⟩
  intro t ht
  obtain ⟨_, _, hw, hsites⟩ := hgood t ht
  exact ⟨hder t ht, hw, hsites, admissible_diskFunction hw⟩
end Krzyz.AtomMotion

end
end Source_Krzyz_AtomMotion

-- Source file: Krzyz/ContourAtomMotion.lean
section Source_Krzyz_ContourAtomMotion

noncomputable section
open Set Complex MeasureTheory Filter
open scoped Real ContDiff Topology
namespace Krzyz.ContourAtomMotion
open AtomMotion
set_option maxHeartbeats 800000 in
structure Contour where
  center : ℂ
  radius : ℝ
  nonneg : 0 ≤ radius
set_option maxHeartbeats 800000 in
abbrev OnContour (c : Contour) := C(Metric.sphere c.center c.radius, ℂ)
set_option maxHeartbeats 800000 in
def extend (c : Contour) (F : OnContour c) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ Metric.sphere c.center c.radius then F ⟨z, hz⟩ else 0
set_option maxHeartbeats 800000 in
theorem extend_apply (c : Contour) (F : OnContour c) {z : ℂ}
    (hz : z ∈ Metric.sphere c.center c.radius) : extend c F z = F ⟨z, hz⟩ := by
  simp only [extend, dif_pos hz]
set_option maxHeartbeats 800000 in
theorem extend_integrable (c : Contour) (F : OnContour c) :
    CircleIntegrable (extend c F) c.center c.radius := by
  refine Continuous.intervalIntegrable ?_ _ _
  let path : ℝ → Metric.sphere c.center c.radius :=
    fun t ↦ ⟨circleMap c.center c.radius t, circleMap_mem_sphere _ c.nonneg _⟩
  have hpath : Continuous path := (continuous_circleMap _ _).subtype_mk _
  have heq : (fun t ↦ extend c F (circleMap c.center c.radius t)) = F ∘ path := by
    funext t
    exact extend_apply c F (circleMap_mem_sphere _ c.nonneg _)
  rw [heq]
  exact F.continuous.comp hpath
set_option maxHeartbeats 800000 in
def integrate (c : Contour) : OnContour c →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ ∮ z in C(c.center, c.radius), extend c F z
      map_add' := fun F G ↦ by
        rw [← circleIntegral.integral_add (extend_integrable c F) (extend_integrable c G)]
        exact circleIntegral.integral_congr c.nonneg (fun _ hz ↦ by
          simp only [extend_apply _ _ hz, ContinuousMap.add_apply])
      map_smul' := fun a F ↦ by
        change (∮ z in C(c.center, c.radius), extend c (a • F) z) =
          a • (∮ z in C(c.center, c.radius), extend c F z)
        rw [← circleIntegral.integral_smul]
        exact circleIntegral.integral_congr c.nonneg (fun _ hz ↦ by
          simp only [extend_apply _ _ hz, ContinuousMap.smul_apply]) }
    (2 * Real.pi * c.radius) (fun F ↦ by
      have hb (z : ℂ) (hz : z ∈ Metric.sphere c.center c.radius) :
          ‖extend c F z‖ ≤ ‖F‖ := by
        simpa only [extend_apply _ _ hz] using F.norm_coe_le_norm ⟨z, hz⟩
      exact circleIntegral.norm_integral_le_of_norm_le_const c.nonneg hb)
set_option maxHeartbeats 800000 in
theorem integrate_eq_circleIntegral (c : Contour) (F : OnContour c) :
    integrate c F = ∮ z in C(c.center, c.radius), extend c F z := rfl
set_option maxHeartbeats 800000 in
def constants (c : Contour) : ℂ →L[ℝ] OnContour c :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const _
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl } 1
    (fun z ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg z)).2 fun _ ↦ le_rfl)
set_option maxHeartbeats 800000 in
def coordinate (c : Contour) : OnContour c := ⟨Subtype.val, continuous_subtype_val⟩
set_option maxHeartbeats 800000 in
theorem contDiffAt_ringInverse_of_isUnit {c : Contour} {f : OnContour c}
    (hf : IsUnit f) : ContDiffAt ℝ ∞ Ring.inverse f := by
  obtain ⟨e, rfl⟩ := hf
  exact contDiffAt_ringInverse ℝ e
set_option maxHeartbeats 800000 in
theorem inv_apply {c : Contour} {f : OnContour c}
    (hf : IsUnit f) (z : Metric.sphere c.center c.radius) :
    Ring.inverse f z = (f z)⁻¹ := by
  obtain ⟨e, rfl⟩ := hf
  rw [Ring.inverse_unit]
  have hh := congrArg (fun F : OnContour c ↦ F z) e.inv_mul
  have he : (↑(e⁻¹) : OnContour c) z = 1 / (e : OnContour c) z :=
    (eq_div_iff ((ContinuousMap.isUnit_iff_forall_ne_zero _).mp e.isUnit z)).2 hh
  exact he.trans (one_div _)
set_option maxHeartbeats 800000 in
def phaseDeriv {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) (z : ℂ) : ℂ :=
  1 + (z / (n : ℂ)) * ∑ i, 2 * (p.2 i : ℂ) * site (p.1 i) / (site (p.1 i) - z) ^ 2
set_option maxHeartbeats 800000 in
def distances {ι : Type*} (c : Contour) (p : Shape ι) (i : ι) : OnContour c :=
  constants c (site (p.1 i)) - coordinate c
set_option maxHeartbeats 800000 in
def phaseMap {ι : Type*} [Fintype ι] (c : Contour) (n : ℕ)
    (p : Shape ι) : OnContour c :=
  1 + (coordinate c * constants c ((n : ℂ)⁻¹)) *
    ∑ i, constants c (2 * (p.2 i : ℂ) * site (p.1 i)) * (Ring.inverse (distances c p i)) ^ 2
set_option maxHeartbeats 800000 in
theorem phaseMap_apply {ι : Type*} [Fintype ι] (c : Contour) (n : ℕ)
    (p : Shape ι) (h : ∀ i, IsUnit (distances c p i)) (z : Metric.sphere c.center c.radius) :
    phaseMap c n p z = phaseDeriv n p z := by
  simp only [phaseMap, phaseDeriv, ContinuousMap.add_apply, ContinuousMap.mul_apply,
    ContinuousMap.one_apply, ContinuousMap.sum_apply, ContinuousMap.pow_apply,
    inv_apply (h _), div_eq_mul_inv, inv_pow]
  rfl
set_option maxHeartbeats 800000 in
theorem site_smooth {ι : Type*} [Fintype ι] (i : ι) :
    ContDiff ℝ ∞ (fun p : Shape ι ↦ site (p.1 i)) := by
  change ContDiff ℝ ∞ (fun p : Shape ι ↦ exp (Complex.ofRealCLM (p.1 i) * I))
  fun_prop
set_option maxHeartbeats 800000 in
theorem distance_smooth {ι : Type*} [Fintype ι] (c : Contour) (i : ι) :
    ContDiff ℝ ∞ (fun p : Shape ι ↦ distances c p i) := by
  exact ((constants c).contDiff.comp (site_smooth i)).sub contDiff_const
set_option maxHeartbeats 800000 in
theorem inverse_distance_smooth {ι : Type*} [Fintype ι] (c : Contour)
    (p : Shape ι) (i : ι) (h : IsUnit (distances c p i)) :
    ContDiffAt ℝ ∞ (fun q : Shape ι ↦ Ring.inverse (distances c q i)) p := by
  have hInv : ContDiffAt ℝ ∞ (Ring.inverse : OnContour c → OnContour c) (distances c p i) :=
    contDiffAt_ringInverse_of_isUnit h
  exact hInv.comp p (distance_smooth c i).contDiffAt
set_option maxHeartbeats 800000 in
theorem phaseMap_smooth {ι : Type*} [Fintype ι] (c : Contour) (n : ℕ)
    (p : Shape ι) (h : ∀ i, IsUnit (distances c p i)) :
    ContDiffAt ℝ ∞ (phaseMap c n) p := by
  unfold phaseMap
  apply ContDiffAt.add contDiffAt_const
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.mul
  · apply (constants c).contDiff.contDiffAt.comp p
    change ContDiffAt ℝ ∞ (fun q : Shape ι ↦
      2 * Complex.ofRealCLM (q.2 i) * site (q.1 i)) p
    have hi := site_smooth i
    fun_prop
  · exact (inverse_distance_smooth c p i (h i)).pow 2
set_option maxHeartbeats 800000 in
def kernelMap (c : Contour) (w : ℂ) : OnContour c :=
  Ring.inverse (constants c w - coordinate c) + Ring.inverse (constants c 2 * coordinate c)
set_option maxHeartbeats 800000 in
def kernelDerivativeMap (c : Contour) (w : ℂ) : OnContour c :=
  -(Ring.inverse (constants c w - coordinate c)) ^ 2
set_option maxHeartbeats 800000 in
def kernel (w u : ℂ) : ℂ := 1 / (w - u) + 1 / (2 * u)
set_option maxHeartbeats 800000 in
def kernelDerivative (w u : ℂ) : ℂ := -(w - u)⁻¹ ^ 2
set_option maxHeartbeats 800000 in
theorem one_atom_variation {s w u : ℂ} (hu : u ≠ 0)
    (hsu : s - u ≠ 0) (hsw : s - w ≠ 0) (hwu : w - u ≠ 0) :
    kernelDerivative s u * ((s + w) / (s - w)) -
      2 * w * kernel s u / (s - w) ^ 2 =
    kernel w u * (2 * u / (s - u) ^ 2 - 2 * w / (s - w) ^ 2) := by
  unfold kernel kernelDerivative
  field_simp [hu, hsu, hsw, hwu]
  ring
set_option maxHeartbeats 800000 in
def contourVelocity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : κ → Contour) (G : ∀ j, OnContour (C j)) (n : ℕ) (p : Shape ι) (w : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ *
    ∑ j, integrate (C j) (kernelMap (C j) w * G j * Ring.inverse (phaseMap (C j) n p))
set_option maxHeartbeats 800000 in
def spatialVelocity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : κ → Contour) (G : ∀ j, OnContour (C j)) (n : ℕ) (p : Shape ι) (w : ℂ) : ℂ :=
  (I * w / (n : ℂ)) * ((2 * (Real.pi : ℂ) * I)⁻¹ *
    ∑ j, integrate (C j) (kernelDerivativeMap (C j) w * G j *
      Ring.inverse (phaseMap (C j) n p)))
set_option maxHeartbeats 800000 in
def Safe {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : κ → Contour) (n : ℕ) (p : Shape ι) : Prop :=
  ∀ j (z : Metric.sphere (C j).center (C j).radius),
    (z : ℂ) ≠ 0 ∧ (∀ i, site (p.1 i) ≠ (z : ℂ)) ∧ phaseDeriv n p z ≠ 0
set_option maxHeartbeats 800000 in
theorem distance_units {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} {n : ℕ} {p : Shape ι} (h : Safe C n p) (j : κ) (i : ι) :
    IsUnit (distances (C j) p i) :=
  (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun z ↦ sub_ne_zero.mpr ((h j z).2.1 i)
set_option maxHeartbeats 800000 in
theorem phase_units {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} {n : ℕ} {p : Shape ι} (h : Safe C n p) (j : κ) :
    IsUnit (phaseMap (C j) n p) :=
  (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun z ↦ by
    rw [phaseMap_apply _ _ _ (distance_units h j)]
    exact (h j z).2.2
set_option maxHeartbeats 800000 in
theorem phaseMap_isUnit_of_safe {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} {n : ℕ} {p : Shape ι} (h : Safe C n p) (j : κ) :
    IsUnit (phaseMap (C j) n p) :=
  phase_units h j
set_option maxHeartbeats 800000 in
theorem phaseMap_smooth_of_safe {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} {n : ℕ} {p : Shape ι} (h : Safe C n p) (j : κ) :
    ContDiffAt ℝ ∞ (phaseMap (C j) n) p :=
  phaseMap_smooth (C j) n p (distance_units h j)
set_option maxHeartbeats 800000 in
theorem zero_units {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} {n : ℕ} {p : Shape ι} (h : Safe C n p) (j : κ) :
    IsUnit (constants (C j) 2 * coordinate (C j)) :=
  (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun z ↦
    mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) (h j z).1
set_option maxHeartbeats 800000 in
@[simp] theorem phaseMap_apply_of_safe {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} {n : ℕ} {p : Shape ι} (h : Safe C n p)
    (j : κ) (z : Metric.sphere (C j).center (C j).radius) :
    phaseMap (C j) n p z = phaseDeriv n p z :=
  phaseMap_apply _ _ _ (distance_units h j) z
set_option maxHeartbeats 800000 in
@[simp] theorem phaseMap_inverse_apply_of_safe {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} {n : ℕ} {p : Shape ι} (h : Safe C n p)
    (j : κ) (z : Metric.sphere (C j).center (C j).radius) :
    Ring.inverse (phaseMap (C j) n p) z = (phaseDeriv n p z)⁻¹ := by
  rw [inv_apply (phase_units h j), phaseMap_apply_of_safe h]
set_option maxHeartbeats 800000 in
@[simp] theorem kernelMap_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} {n : ℕ} {p : Shape ι} (h : Safe C n p)
    (j : κ) {w : ℂ} (haway : ∀ z : Metric.sphere (C j).center (C j).radius, w ≠ (z : ℂ))
    (z : Metric.sphere (C j).center (C j).radius) :
    kernelMap (C j) w z = kernel w z := by
  have hunit : IsUnit (constants (C j) w - coordinate (C j)) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun x ↦ sub_ne_zero.mpr (haway x)
  simp only [kernelMap, ContinuousMap.add_apply, inv_apply hunit, inv_apply (zero_units h j),
    kernel, one_div]
  rfl
set_option maxHeartbeats 800000 in
@[simp] theorem kernelDerivativeMap_apply (c : Contour) {w : ℂ}
    (haway : ∀ z : Metric.sphere c.center c.radius, w ≠ (z : ℂ))
    (z : Metric.sphere c.center c.radius) :
    kernelDerivativeMap c w z = kernelDerivative w z := by
  have hunit : IsUnit (constants c w - coordinate c) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun x ↦ sub_ne_zero.mpr (haway x)
  simp only [kernelDerivativeMap, ContinuousMap.neg_apply, ContinuousMap.pow_apply,
    inv_apply hunit, kernelDerivative]
  rfl
set_option maxHeartbeats 800000 in
theorem contourVelocity_eq_integral_of_away {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} (G : ∀ j, OnContour (C j)) {n : ℕ} {p : Shape ι}
    (h : Safe C n p) {w : ℂ}
    (haway : ∀ j (z : Metric.sphere (C j).center (C j).radius), w ≠ (z : ℂ)) :
    contourVelocity C G n p w =
      (2 * (Real.pi : ℂ) * I)⁻¹ * ∑ j, ∮ z in C((C j).center, (C j).radius),
        kernel w z * extend (C j) (G j) z / phaseDeriv n p z := by
  unfold contourVelocity
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (∮ z in C((C j).center, (C j).radius), extend (C j) _ z) = _
  apply circleIntegral.integral_congr (C j).nonneg
  intro z hz
  simp only [extend_apply _ _ hz, ContinuousMap.mul_apply,
    kernelMap_apply h j (haway j), phaseMap_inverse_apply_of_safe h j, div_eq_mul_inv]
set_option maxHeartbeats 800000 in
theorem isOpen_safe {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : κ → Contour) (n : ℕ) : IsOpen {p : Shape ι | Safe C n p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hdist : ∀ᶠ q in 𝓝 p, ∀ j i, IsUnit (distances (C j) q i) := by
    apply Filter.eventually_all.mpr
    intro j
    apply Filter.eventually_all.mpr
    intro i
    exact (distance_smooth (C j) i).continuous.continuousAt
      (Units.isOpen.mem_nhds (distance_units hp j i))
  have hphase : ∀ᶠ q in 𝓝 p, ∀ j, IsUnit (phaseMap (C j) n q) := by
    apply Filter.eventually_all.mpr
    intro j
    exact (phaseMap_smooth (C j) n p (distance_units hp j)).continuousAt
      (Units.isOpen.mem_nhds (phase_units hp j))
  filter_upwards [hdist, hphase] with q hqd hqp
  intro j z
  refine ⟨(hp j z).1, fun i ↦ sub_ne_zero.mp
    ((ContinuousMap.isUnit_iff_forall_ne_zero _).mp (hqd j i) z), ?_⟩
  rw [← phaseMap_apply _ _ _ (hqd j)]
  exact (ContinuousMap.isUnit_iff_forall_ne_zero _).mp (hqp j) z
set_option maxHeartbeats 800000 in
theorem contourVelocity_smooth {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} (G : ∀ j, OnContour (C j)) {n : ℕ} {p : Shape ι}
    (h : Safe C n p) (i : ι) :
    ContDiffAt ℝ ∞ (fun q ↦ contourVelocity C G n q (site (q.1 i))) p := by
  unfold contourVelocity
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro j _
  apply (integrate (C j)).contDiff.contDiffAt.comp p
  apply ContDiffAt.mul
  · apply ContDiffAt.mul _ contDiffAt_const
    exact (inverse_distance_smooth (C j) p i (distance_units h j i)).add contDiffAt_const
  · exact (contDiffAt_ringInverse_of_isUnit (phase_units h j)).comp p
      (phaseMap_smooth (C j) n p (distance_units h j))
set_option maxHeartbeats 800000 in
theorem spatialVelocity_smooth {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} (G : ∀ j, OnContour (C j)) {n : ℕ} {p : Shape ι}
    (h : Safe C n p) (i : ι) :
    ContDiffAt ℝ ∞ (fun q ↦ spatialVelocity C G n q (site (q.1 i))) p := by
  unfold spatialVelocity
  apply ContDiffAt.mul
  · exact (contDiffAt_const.mul (site_smooth i).contDiffAt).div_const _
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro j _
  apply (integrate (C j)).contDiff.contDiffAt.comp p
  apply ContDiffAt.mul
  · apply ContDiffAt.mul _ contDiffAt_const
    change ContDiffAt ℝ ∞ (fun q : Shape ι ↦ -(Ring.inverse (distances (C j) q i)) ^ 2) p
    exact ((inverse_distance_smooth (C j) p i (distance_units h j i)).pow 2).neg
  · exact (contDiffAt_ringInverse_of_isUnit (phase_units h j)).comp p
      (phaseMap_smooth (C j) n p (distance_units h j))
set_option maxHeartbeats 800000 in
def atomVelocity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : κ → Contour) (G : ∀ j, OnContour (C j)) (n : ℕ) (p : Shape ι) : Shape ι :=
  velocity (fun q i ↦ (contourVelocity C G n q (site (q.1 i))).re / (n : ℝ))
    (fun q i ↦ (spatialVelocity C G n q (site (q.1 i))).re) p
set_option maxHeartbeats 800000 in
theorem contDiffOn_atomVelocity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : κ → Contour) (G : ∀ j, OnContour (C j)) (n : ℕ) :
    ContDiffOn ℝ ∞ (atomVelocity C G n) {p : Shape ι | Safe C n p} := by
  unfold atomVelocity velocity
  apply ContDiffOn.prodMk
  · apply contDiffOn_pi.mpr
    intro i p hp
    exact ((Complex.reCLM.contDiff.contDiffAt.comp p
      (contourVelocity_smooth G hp i)).div_const _).contDiffWithinAt
  · apply contDiffOn_pi.mpr
    intro i p hp
    have hm : ContDiffAt ℝ ∞ (fun q : Shape ι ↦ q.2 i) p := by fun_prop
    exact (hm.mul (Complex.reCLM.contDiff.contDiffAt.comp p
      (spatialVelocity_smooth G hp i))).contDiffWithinAt
end Krzyz.ContourAtomMotion

end
end Source_Krzyz_ContourAtomMotion

-- Source file: Krzyz/ContourReflection.lean
section Source_Krzyz_ContourReflection

noncomputable section
open Set Complex
open scoped ComplexConjugate ContDiff
namespace Krzyz.ContourReflection
open AtomMotion ContourAtomMotion
set_option maxHeartbeats 800000 in
def constantTrace (c : Contour) : ℂ →L[ℝ] OnContour c :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const _
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl } 1
    (fun z ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg z)).2 fun _ ↦ le_rfl)
set_option maxHeartbeats 800000 in
def coordinateTrace (c : Contour) : OnContour c := ⟨Subtype.val, continuous_subtype_val⟩
set_option maxHeartbeats 800000 in
def denominator (c : Contour) (w : ℂ) : OnContour c :=
  constantTrace c w - coordinateTrace c
set_option maxHeartbeats 800000 in
def reflect (w : ℂ) : ℂ := (conj w)⁻¹
set_option maxHeartbeats 800000 in
theorem reflect_eq_self {w : ℂ} (hw : ‖w‖ = 1) : reflect w = w := by
  have hsq : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
  have hm : conj w * w = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, hsq, Complex.ofReal_one]
  have hn : conj w ≠ 0 := left_ne_zero_of_mul (hm.trans_ne one_ne_zero)
  have hdiv : w = 1 / conj w := (eq_div_iff hn).2 (by rw [mul_comm, hm])
  exact (one_div _).symm.trans hdiv.symm
set_option maxHeartbeats 800000 in
@[simp] theorem reflect_site (a : ℝ) : reflect (site a) = site a :=
  reflect_eq_self (norm_site a)
set_option maxHeartbeats 800000 in
def paired (q : ℂ → ℂ) (w : ℂ) : ℂ := q w + conj (q (reflect w))
set_option maxHeartbeats 800000 in
@[simp] theorem paired_site (q : ℂ → ℂ) (a : ℝ) :
    paired q (site a) = ((2 * (q (site a)).re : ℝ) : ℂ) := by
  rw [paired, reflect_site]
  apply Complex.ext
  · simp
    ring
  · simp
set_option maxHeartbeats 800000 in
@[simp] theorem paired_im_site (q : ℂ → ℂ) (a : ℝ) :
    (paired q (site a)).im = 0 := by rw [paired_site, Complex.ofReal_im]
set_option maxHeartbeats 800000 in
def pairedVelocity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : κ → Contour) (G : ∀ j, OnContour (c j)) (n : ℕ) (p : Shape ι) : ℂ → ℂ :=
  paired (contourVelocity c G n p)
set_option maxHeartbeats 800000 in
def pairedSlope {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : κ → Contour) (G : ∀ j, OnContour (c j)) (n : ℕ) (p : Shape ι) : ℂ → ℂ :=
  paired (spatialVelocity c G n p)
set_option maxHeartbeats 800000 in
theorem occupied_site_reality {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : κ → Contour) (G : ∀ j, OnContour (c j)) (n : ℕ) (p : Shape ι) (i : ι) :
    (pairedVelocity c G n p (site (p.1 i))).im = 0 ∧
    (pairedSlope c G n p (site (p.1 i))).im = 0 :=
  ⟨paired_im_site _ _, paired_im_site _ _⟩
set_option maxHeartbeats 800000 in
def pairedAtomVelocity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : κ → Contour) (G : ∀ j, OnContour (c j)) (n : ℕ) (p : Shape ι) : Shape ι :=
  velocity (fun q i ↦ (pairedVelocity c G n q (site (q.1 i))).re / (n : ℝ))
    (fun q i ↦ (pairedSlope c G n q (site (q.1 i))).re) p
set_option maxHeartbeats 800000 in
theorem pairedAtomVelocity_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : κ → Contour) (G : ∀ j, OnContour (c j)) (n : ℕ) (p : Shape ι) :
    pairedAtomVelocity c G n p = (2 : ℝ) • atomVelocity c G n p := by
  apply Prod.ext
  · funext i
    simp only [pairedAtomVelocity, atomVelocity, velocity, pairedVelocity, paired_site,
      Complex.ofReal_re, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  · funext i
    simp only [pairedAtomVelocity, atomVelocity, velocity, pairedSlope, paired_site,
      Complex.ofReal_re, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    ring
set_option maxHeartbeats 800000 in
theorem exists_paired_motion {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {c : κ → Contour} (G : ∀ j, OnContour (c j)) {n : ℕ} {p : Shape ι}
    (h : Safe c n p) (hp : ∀ i, 0 < p.2 i)
    (hsite : Function.Injective fun i ↦ site (p.1 i)) :
    ∃ α : ℝ → Shape ι, α 0 = p ∧ ∃ ε > (0 : ℝ),
      ContDiffOn ℝ ∞ α (Ioo (-ε) ε) ∧ ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt α (pairedAtomVelocity c G n (α t)) t ∧
        (∀ i, 0 < (α t).2 i) ∧
        Function.Injective (fun i ↦ site ((α t).1 i)) ∧
        Admissible (diskFunction (α t)) := by
  have hsmooth : ContDiffOn ℝ ∞ (pairedAtomVelocity c G n) {q : Shape ι | Safe c n q} := by
    have hV : ContDiffOn ℝ ∞ (fun q : Shape ι ↦ (2 : ℝ) • atomVelocity c G n q)
        {q : Shape ι | Safe c n q} :=
      (show ContDiffOn ℝ ∞ (fun _ : Shape ι ↦ (2 : ℝ)) {q | Safe c n q} from
        contDiffOn_const).smul (contDiffOn_atomVelocity c G n)
    exact hV.congr (fun q _ ↦ pairedAtomVelocity_eq c G n q)
  exact exists_admissible_motion (isOpen_safe c n) h hsmooth hp hsite
end Krzyz.ContourReflection

end
end Source_Krzyz_ContourReflection

-- Source file: Krzyz/ContourProjector.lean
section Source_Krzyz_ContourProjector

noncomputable section
namespace Krzyz.ContourProjector
open Complex Filter MeasureTheory Metric Set
open scoped Real Topology
def kernel (κ w u : ℂ) : ℂ := κ * (w + u) / (w - u)
end Krzyz.ContourProjector

end
end Source_Krzyz_ContourProjector

-- Source file: Krzyz/FourierProjection.lean
section Source_Krzyz_FourierProjection

noncomputable section
namespace Krzyz.FourierProjection
open Polynomial ContourProjector
def negativeMonomial (κ u : ℂ) : ℕ → Polynomial ℂ
  | 0 => C κ
  | j + 1 => X * (negativeMonomial κ u j - C (2 * κ * u⁻¹ ^ j))
def negativePolynomial (κ u : ℂ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ j ∈ P.support, C (P.coeff j) * negativeMonomial κ u j
def remainder (κ u : ℂ) (P : Polynomial ℂ) (w : ℂ) : ℂ :=
  (kernel κ w u - κ) * P.eval u⁻¹
theorem inverse_kernel_identity {κ u w : ℂ} (hu : u ≠ 0)
    (hw : w ≠ 0) (hwu : w ≠ u) :
    kernel κ w u * (w⁻¹ - u⁻¹) = -κ * u⁻¹ - κ * w⁻¹ := by
  unfold kernel
  field_simp [sub_ne_zero.mpr hwu]
  ring
theorem negativeMonomial_eval {κ u w : ℂ} (hu : u ≠ 0)
    (hw : w ≠ 0) (hwu : w ≠ u) (j : ℕ) :
    (negativeMonomial κ u j).eval w⁻¹ =
      kernel κ w u * (w⁻¹ ^ j - u⁻¹ ^ j) + κ * u⁻¹ ^ j := by
  induction j with
  | zero => simp [negativeMonomial]
  | succ j ih =>
    simp only [negativeMonomial, eval_mul, eval_sub, eval_X, eval_C, ih, pow_succ]
    calc
      _ = kernel κ w u * (w⁻¹ ^ j * w⁻¹ - u⁻¹ ^ j * u⁻¹) +
          κ * (u⁻¹ ^ j * u⁻¹) -
          u⁻¹ ^ j * (kernel κ w u * (w⁻¹ - u⁻¹) + κ * u⁻¹ + κ * w⁻¹) := by ring
      _ = _ := by rw [inverse_kernel_identity hu hw hwu]; ring
theorem negativePolynomial_eval_zero {κ u : ℂ} {P : Polynomial ℂ} (hP : P.eval 0 = 0) :
    (negativePolynomial κ u P).eval 0 = 0 := by
  simp only [negativePolynomial, eval_finsetSum, eval_mul, eval_C]
  apply Finset.sum_eq_zero
  intro j _
  cases j with
  | zero => simp [coeff_zero_eq_eval_zero, hP]
  | succ j => simp [negativeMonomial]
theorem negativePolynomial_eval {κ u w : ℂ} (hu : u ≠ 0)
    (hw : w ≠ 0) (hwu : w ≠ u) (P : Polynomial ℂ) :
    (negativePolynomial κ u P).eval w⁻¹ =
      kernel κ w u * (P.eval w⁻¹ - P.eval u⁻¹) + κ * P.eval u⁻¹ := by
  rw [negativePolynomial, eval_finsetSum]
  simp only [eval_mul, eval_C, negativeMonomial_eval hu hw hwu]
  simp only [eval_eq_sum, Polynomial.sum]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem product_split {κ u w : ℂ} (hu : u ≠ 0) (hw : w ≠ 0) (hwu : w ≠ u)
    (P : Polynomial ℂ) :
    kernel κ w u * P.eval w⁻¹ =
      (negativePolynomial κ u P).eval w⁻¹ + remainder κ u P w := by
  rw [negativePolynomial_eval hu hw hwu]
  unfold remainder
  ring
theorem polynomial_eval_analytic_comp (P : Polynomial ℂ) {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) : AnalyticAt ℂ (fun w => P.eval (g w)) z := by
  simp only [eval_eq_sum, Polynomial.sum]
  apply Finset.analyticAt_fun_sum
  intro j _
  fun_prop
theorem negative_analyticAwayZero (κ u : ℂ) (P : Polynomial ℂ) {w : ℂ} (hw : w ≠ 0) :
    AnalyticAt ℂ (fun z => (negativePolynomial κ u P).eval z⁻¹) w :=
  polynomial_eval_analytic_comp _ (analyticAt_id.inv hw)
theorem coeff_zero_remainder {κ u : ℂ} (hu : u ≠ 0) (P : Polynomial ℂ) :
    Krzyz.coeff 0 (remainder κ u P) = -2 * κ * P.eval u⁻¹ := by
  have hk : kernel κ 0 u = -κ := by
    unfold kernel
    field_simp
    ring
  simp only [Krzyz.coeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, remainder, hk]
  ring
end Krzyz.FourierProjection

end
end Source_Krzyz_FourierProjection

-- Source file: Krzyz/CoefficientProjectionFlow.lean
section Source_Krzyz_CoefficientProjectionFlow

noncomputable section
namespace Krzyz.CoefficientProjectionFlow
open Complex Filter MeasureTheory Metric Set
open scoped Real Topology
def extract (r : ℝ) (j : ℕ) (F : ℂ → ℂ) : ℂ :=
  (2 * (π : ℂ) * I)⁻¹ * (∮ z in C(0, r), (1 / z ^ (j + 1)) * F z)
theorem extract_eq_coeff {r : ℝ} (hr : 0 < r) (j : ℕ) {F : ℂ → ℂ}
    (hF : DiffContOnCl ℂ F (ball 0 r)) : extract r j F = coeff j F := by
  have h := hF.circleIntegral_one_div_sub_center_pow_smul hr j
  simp only [sub_zero, smul_eq_mul] at h
  rw [extract, h, coeff]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [Complex.I_ne_zero]
set_option maxHeartbeats 1200000 in
theorem hasDerivAt_compact_setIntegral {ε t₀ a b : ℝ} (hε : 0 < ε)
    {f d : ℝ → ℝ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (closedBall t₀ ε ×ˢ Icc a b))
    (hd : ContinuousOn (Function.uncurry d) (closedBall t₀ ε ×ˢ Icc a b))
    (hdiff : ∀ t ∈ closedBall t₀ ε, ∀ θ ∈ Icc a b,
      HasDerivAt (fun s => f s θ) (d t θ) t) :
    HasDerivAt (fun t => ∫ θ in Icc a b, f t θ) (∫ θ in Icc a b, d t₀ θ) t₀ := by
  let μ := volume.restrict (Icc a b)
  have ht₀ : t₀ ∈ closedBall t₀ ε := mem_closedBall_self hε.le
  have hnhds := closedBall_mem_nhds t₀ hε
  have hslice (t : ℝ) (ht : t ∈ closedBall t₀ ε) : ContinuousOn (f t) (Icc a b) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ => ⟨ht, hθ⟩)
  have hsliceD : ContinuousOn (d t₀) (Icc a b) :=
    hd.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ => ⟨ht₀, hθ⟩)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ ε).prod isCompact_Icc).exists_bound_of_continuousOn hd
  have hae : ∀ᵐ θ ∂μ, θ ∈ Icc a b := ae_restrict_mem measurableSet_Icc
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := f) (F' := d) (bound := fun _ => C) hnhds
    (mem_of_superset hnhds fun t ht => (hslice t ht).aestronglyMeasurable measurableSet_Icc)
    ((hslice t₀ ht₀).integrableOn_compact isCompact_Icc)
    (hsliceD.aestronglyMeasurable measurableSet_Icc)
    (hae.mono fun θ hθ t ht => hC (t, θ) ⟨ht, hθ⟩)
    (continuousOn_const.integrableOn_compact isCompact_Icc)
    (hae.mono fun θ hθ t ht => hdiff t ht θ hθ)).2
set_option maxHeartbeats 1600000 in
theorem hasDerivAt_extract {r ε t₀ : ℝ} (hr : 0 < r) (hε : 0 < ε) (j : ℕ)
    {F D : ℝ → ℂ → ℂ}
    (hF : ContinuousOn (Function.uncurry F) (closedBall t₀ ε ×ˢ sphere 0 r))
    (hD : ContinuousOn (Function.uncurry D) (closedBall t₀ ε ×ˢ sphere 0 r))
    (hdiff : ∀ t ∈ closedBall t₀ ε, ∀ z ∈ sphere 0 r,
      HasDerivAt (fun s => F s z) (D t z) t) :
    HasDerivAt (fun t => extract r j (F t)) (extract r j (D t₀)) t₀ := by
  let z : ℝ → ℂ := circleMap 0 r
  let W (θ : ℝ) := (z θ * I) * (1 / (z θ) ^ (j + 1))
  let f (t θ : ℝ) := W θ * F t (z θ)
  let d (t θ : ℝ) := W θ * D t (z θ)
  let K := closedBall t₀ ε ×ˢ Icc 0 (2 * π)
  have hz (θ : ℝ) : z θ ∈ sphere (0 : ℂ) r := circleMap_mem_sphere _ hr.le _
  have hz0 (θ : ℝ) : z θ ≠ 0 := by
    intro h
    have hmem := hz θ
    rw [h, mem_sphere, dist_self] at hmem
    exact hr.ne' hmem.symm
  have hzc : Continuous z := continuous_circleMap _ _
  have hW : Continuous W := by
    unfold W
    exact (hzc.mul continuous_const).mul
      (continuous_const.div (hzc.pow _) (fun θ => pow_ne_zero _ (hz0 θ)))
  let Q (p : ℝ × ℝ) : ℝ × ℂ := (p.1, z p.2)
  have hQ : Continuous Q := continuous_fst.prodMk (hzc.comp continuous_snd)
  have hmaps : MapsTo Q K (closedBall t₀ ε ×ˢ sphere (0 : ℂ) r) :=
    fun p hp => ⟨hp.1, hz p.2⟩
  have hf : ContinuousOn (Function.uncurry f) K :=
    (hW.comp continuous_snd).continuousOn.mul (hF.comp hQ.continuousOn hmaps)
  have hd : ContinuousOn (Function.uncurry d) K :=
    (hW.comp continuous_snd).continuousOn.mul (hD.comp hQ.continuousOn hmaps)
  have hfd : ∀ t ∈ closedBall t₀ ε, ∀ θ ∈ Icc 0 (2 * π),
      HasDerivAt (fun s => f s θ) (d t θ) t := by
    intro t ht θ _
    exact (hdiff t ht (z θ) (hz θ)).const_mul (W θ)
  have h := hasDerivAt_compact_setIntegral hε hf hd hfd
  have h' := h.const_mul (2 * (π : ℂ) * I)⁻¹
  simpa only [extract, circleIntegral_def_Icc, deriv_circleMap, smul_eq_mul,
    f, d, W, z, mul_assoc] using h'
theorem hasDerivAt_coeff_from_circle {r ε t₀ : ℝ} (hr : 0 < r) (hε : 0 < ε) (j : ℕ)
    {F D : ℝ → ℂ → ℂ}
    (hF : ContinuousOn (Function.uncurry F) (closedBall t₀ ε ×ˢ sphere 0 r))
    (hD : ContinuousOn (Function.uncurry D) (closedBall t₀ ε ×ˢ sphere 0 r))
    (hdiff : ∀ t ∈ closedBall t₀ ε, ∀ z ∈ sphere 0 r,
      HasDerivAt (fun s => F s z) (D t z) t)
    (hhol : ∀ᶠ t in 𝓝 t₀, DiffContOnCl ℂ (F t) (ball 0 r)) :
    HasDerivAt (fun t => coeff j (F t)) (extract r j (D t₀)) t₀ := by
  apply (hasDerivAt_extract hr hε j hF hD hdiff).congr_of_eventuallyEq
  filter_upwards [hhol] with t ht
  exact (extract_eq_coeff hr j ht).symm
set_option maxHeartbeats 1200000 in
theorem extract_setIntegral {r a b : ℝ} (hr : 0 < r) (j : ℕ) {H : ℝ → ℂ → ℂ}
    (hH : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ sphere 0 r)) :
    extract r j (fun z => ∫ u in Icc a b, H u z) =
      ∫ u in Icc a b, extract r j (H u) := by
  let z := circleMap (0 : ℂ) r
  let W (θ : ℝ) := (z θ * I) * (1 / (z θ) ^ (j + 1))
  let K : ℝ → ℝ → ℂ := fun u θ => W θ * H u (z θ)
  have hz (θ : ℝ) : z θ ∈ sphere (0 : ℂ) r := circleMap_mem_sphere _ hr.le _
  have hz0 (θ : ℝ) : z θ ≠ 0 := by
    intro h
    have hmem := hz θ
    rw [h, mem_sphere, dist_self] at hmem
    exact hr.ne' hmem.symm
  have hzc : Continuous z := continuous_circleMap _ _
  have hW : Continuous W := (hzc.mul continuous_const).mul
    (continuous_const.div (hzc.pow _) (fun θ => pow_ne_zero _ (hz0 θ)))
  let Q (p : ℝ × ℝ) : ℝ × ℂ := (p.1, z p.2)
  have hQ : Continuous Q := continuous_fst.prodMk (hzc.comp continuous_snd)
  have hmaps : MapsTo Q (Icc a b ×ˢ Icc 0 (2 * π)) (Icc a b ×ˢ sphere (0 : ℂ) r) :=
    fun p hp => ⟨hp.1, hz p.2⟩
  have hk : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc 0 (2 * π)) :=
    (hW.comp continuous_snd).continuousOn.mul (hH.comp hQ.continuousOn hmaps)
  have hInt : Integrable (Function.uncurry K)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc 0 (2 * π)))) := by
    rw [Measure.prod_restrict]
    exact hk.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  let c : ℂ := (2 * (π : ℂ) * I)⁻¹
  calc
    _ = c * (∫ θ in Icc 0 (2 * π), ∫ u in Icc a b, K u θ) := by
      unfold extract
      rw [circleIntegral_def_Icc]
      apply congrArg (fun x : ℂ => c * x)
      apply setIntegral_congr_fun measurableSet_Icc
      intro θ _
      simp only [K, W, z, deriv_circleMap, smul_eq_mul, integral_const_mul, mul_assoc]
    _ = c * (∫ u in Icc a b, ∫ θ in Icc 0 (2 * π), K u θ) :=
      congrArg (fun x : ℂ => c * x) (integral_integral_swap hInt).symm
    _ = _ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro u _
      simp only [c, K, W, z, extract, circleIntegral_def_Icc, deriv_circleMap, smul_eq_mul, mul_assoc]
theorem sphere_ne_zero {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ sphere 0 r) :
    z ≠ 0 := by
  intro h
  rw [h, mem_sphere, dist_self] at hz
  exact hr.ne' hz.symm
theorem extract_congr {r : ℝ} (hr : 0 < r) (j : ℕ) {F G : ℂ → ℂ}
    (h : EqOn F G (sphere 0 r)) : extract r j F = extract r j G := by
  unfold extract
  apply congrArg (fun x : ℂ => (2 * (π : ℂ) * I)⁻¹ * x)
  exact circleIntegral.integral_congr hr.le (fun z hz => by rw [h hz])
theorem continuousOn_extractWeight {r : ℝ} (hr : 0 < r) (j : ℕ) :
    ContinuousOn (fun z : ℂ => 1 / z ^ (j + 1)) (sphere 0 r) :=
  continuousOn_const.div (continuousOn_id.pow _) (fun _ hz => pow_ne_zero _ (sphere_ne_zero hr hz))
theorem extract_add {r : ℝ} (hr : 0 < r) (j : ℕ) {F G : ℂ → ℂ}
    (hF : ContinuousOn F (sphere 0 r)) (hG : ContinuousOn G (sphere 0 r)) :
    extract r j (fun z => F z + G z) = extract r j F + extract r j G := by
  simp only [extract, mul_add]
  have h1 : CircleIntegrable (fun z => (1 / z ^ (j + 1)) * F z) 0 r :=
    ((continuousOn_extractWeight hr j).mul hF).circleIntegrable hr.le
  have h2 : CircleIntegrable (fun z => (1 / z ^ (j + 1)) * G z) 0 r :=
    ((continuousOn_extractWeight hr j).mul hG).circleIntegrable hr.le
  rw [circleIntegral.integral_add h1 h2, mul_add]
theorem extract_const_mul (r : ℝ) (j : ℕ) (a : ℂ) (F : ℂ → ℂ) :
    extract r j (fun z => a * F z) = a * extract r j F := by
  unfold extract
  simp only [mul_left_comm _ a, circleIntegral.integral_const_mul]
theorem extract_shift_eq_zero {r : ℝ} (hr : 0 < r) {j n : ℕ} (hjn : j < n)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (closedBall 0 r)) :
    extract r j (fun z => z ^ n * g z) = 0 := by
  have hpow : DifferentiableOn ℂ (fun z : ℂ => z ^ (n - (j + 1)) * g z) (closedBall 0 r) :=
    (differentiableOn_id.pow _).mul hg
  have hvan := (hpow.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le
  unfold extract
  rw [circleIntegral.integral_congr hr.le (f := fun z => (1 / z ^ (j + 1)) * (z ^ n * g z))
    (g := fun z => z ^ (n - (j + 1)) * g z) ?_, hvan, mul_zero]
  intro z hz
  have hne := pow_ne_zero (j + 1) (sphere_ne_zero hr hz)
  have hn : n = n - (j + 1) + (j + 1) := by omega
  change (1 / z ^ (j + 1)) * (z ^ n * g z) = z ^ (n - (j + 1)) * g z
  conv_lhs => rw [show z ^ n = z ^ (n - (j + 1)) * z ^ (j + 1) by rw [← pow_add, ← hn]]
  field_simp
theorem extract_shift_center {r : ℝ} (hr : 0 < r) (n : ℕ) {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 r)) :
    extract r n (fun z => z ^ n * g z) = g 0 := by
  have h : extract r n (fun z => z ^ n * g z) = extract r 0 g := by
    unfold extract
    rw [circleIntegral.integral_congr hr.le (f := fun z => (1 / z ^ (n + 1)) * (z ^ n * g z))
      (g := fun z => (1 / z ^ (0 + 1)) * g z) ?_]
    intro z hz
    have hne := sphere_ne_zero hr hz
    simp only [pow_succ, zero_add]
    field_simp
  rw [h, extract_eq_coeff hr 0 hg]
  simp [coeff]
theorem extract_shift_inversePolynomial_zero {r : ℝ} (hr : 0 < r) (n : ℕ)
    (P : Polynomial ℂ) (hP : P.eval 0 = 0) :
    extract r n (fun z => z ^ n * P.eval z⁻¹) = 0 := by
  let f (j : ℕ) (z : ℂ) := P.coeff j * z ^ (-((j + 1 : ℕ) : ℤ))
  have hc (j : ℕ) : CircleIntegrable (f j) 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    have hi : ContinuousOn (fun z : ℂ => z⁻¹) (sphere 0 r) :=
      continuousOn_id.inv₀ (fun _ hz => sphere_ne_zero hr hz)
    have ht : ContinuousOn (fun z : ℂ => P.coeff j * z⁻¹ ^ (j + 1)) (sphere 0 r) :=
      continuousOn_const.mul (hi.pow (j + 1))
    simpa only [f, zpow_neg, zpow_natCast, inv_pow] using ht
  have heq : EqOn (fun z : ℂ => (1 / z ^ (n + 1)) * (z ^ n * P.eval z⁻¹))
      (fun z => ∑ j ∈ P.support, f j z) (sphere 0 r) := by
    intro z hz
    have hne := sphere_ne_zero hr hz
    change (1 / z ^ (n + 1)) * (z ^ n * P.eval z⁻¹) = _
    rw [show (1 / z ^ (n + 1)) * (z ^ n * P.eval z⁻¹) = z⁻¹ * P.eval z⁻¹ by
      rw [pow_succ]; field_simp]
    simp only [f, Polynomial.eval_eq_sum, Polynomial.sum, Finset.mul_sum,
      zpow_neg, zpow_natCast, inv_pow, pow_succ]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold extract
  rw [circleIntegral.integral_congr hr.le heq, circleIntegral.integral_fun_sum (fun j _ => hc j)]
  have hvan : ∀ j ∈ P.support, (∮ z in C(0, r), f j z) = 0 := by
    intro j hj
    have hj0 : j ≠ 0 := by
      intro he
      subst j
      exact (Polynomial.mem_support_iff.mp hj) (P.coeff_zero_eq_eval_zero.trans hP)
    have hm : -((j + 1 : ℕ) : ℤ) ≠ -1 := by omega
    have hi := circleIntegral.integral_sub_zpow_of_ne hm (0 : ℂ) 0 r
    simp only [sub_zero] at hi
    simp only [f, circleIntegral.integral_const_mul, hi, mul_zero]
  rw [Finset.sum_eq_zero hvan, mul_zero]
open FourierProjection ContourProjector in
theorem extract_kernel_split {r : ℝ} (hr : 0 < r) {u κ : ℂ} (hu : r < ‖u‖)
    (n j : ℕ) (hj : j ≤ n) (P : Polynomial ℂ) (hP : P.eval 0 = 0)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (closedBall 0 r)) (hg0 : g 0 = 0) :
    extract r j (fun z => z ^ n * (kernel κ z u * (P.eval z⁻¹ + g z))) =
      if j = n then -2 * κ * P.eval u⁻¹
      else extract r j (fun z => z ^ n * (negativePolynomial κ u P).eval z⁻¹) := by
  have hu0 : u ≠ 0 := by
    intro he
    subst u
    simpa using (hr.trans hu)
  have hne (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : z ≠ u := by
    intro he
    subst z
    have : ‖u‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hz
    exact (not_le_of_gt hu) this
  have hkernel : DifferentiableOn ℂ (fun z => kernel κ z u) (closedBall 0 r) := by
    unfold kernel
    apply DifferentiableOn.div
    · fun_prop
    · fun_prop
    · intro z hz
      exact sub_ne_zero.mpr (hne z hz)
  let G (z : ℂ) := remainder κ u P z + kernel κ z u * g z
  have hG : DifferentiableOn ℂ G (closedBall 0 r) :=
    ((hkernel.sub (differentiableOn_const κ)).mul (differentiableOn_const _)).add (hkernel.mul hg)
  have hneg : ContinuousOn (fun z : ℂ => (negativePolynomial κ u P).eval z⁻¹) (sphere 0 r) :=
    fun z hz => (negative_analyticAwayZero κ u P (sphere_ne_zero hr hz)).continuousAt.continuousWithinAt
  have hreg : ContinuousOn G (sphere 0 r) := hG.continuousOn.mono sphere_subset_closedBall
  have hidentity : extract r j (fun z => z ^ n * (kernel κ z u * (P.eval z⁻¹ + g z))) =
      extract r j (fun z => z ^ n * (negativePolynomial κ u P).eval z⁻¹) +
        extract r j (fun z => z ^ n * G z) := by
    have h1 : ContinuousOn (fun z : ℂ => z ^ n * (negativePolynomial κ u P).eval z⁻¹)
        (sphere 0 r) := (continuousOn_id.pow n).mul hneg
    have h2 : ContinuousOn (fun z : ℂ => z ^ n * G z) (sphere 0 r) :=
      (continuousOn_id.pow n).mul hreg
    rw [← extract_add hr j h1 h2]
    apply extract_congr hr
    intro z hz
    have he := product_split (κ := κ) hu0 (sphere_ne_zero hr hz) (hne z (sphere_subset_closedBall hz)) P
    dsimp only [G]
    rw [mul_add (kernel κ z u), he]
    ring
  rw [hidentity]
  by_cases he : j = n
  · subst j
    rw [if_pos rfl, extract_shift_inversePolynomial_zero hr n _
      (negativePolynomial_eval_zero hP), zero_add,
      extract_shift_center hr n (hG.mono closure_ball_subset_closedBall).diffContOnCl]
    have hR := coeff_zero_remainder (κ := κ) hu0 P
    simpa [coeff, G, hg0] using hR
  · rw [if_neg he, extract_shift_eq_zero hr (lt_of_le_of_ne hj he) hG, add_zero]
theorem hasDerivAt_realPart {t₀ : ℝ} {F : ℝ → ℂ} {d : ℂ} (h : HasDerivAt F d t₀) :
    HasDerivAt (fun t => (F t).re) d.re t₀ := by
  have hd := (Complex.reCLM.hasFDerivAt.comp t₀ h.hasFDerivAt).hasDerivAt
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, Function.comp_def, Complex.reCLM_apply] using hd
end Krzyz.CoefficientProjectionFlow

end
end Source_Krzyz_CoefficientProjectionFlow

-- Source file: Krzyz/AtomicCoefficientSmooth.lean
section Source_Krzyz_AtomicCoefficientSmooth

noncomputable section
open Complex Set
open scoped ContDiff Real
namespace Krzyz.AtomicCoefficientSmooth
open AtomMotion ContourAtomMotion
def source : Contour := ⟨0, 1 / 2, by norm_num⟩
def constantTrace : ℂ →L[ℝ] OnContour source :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const _
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl } 1
    (fun z ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg z)).2 fun _ ↦ le_rfl)
def coordinate : OnContour source := ⟨Subtype.val, continuous_subtype_val⟩
theorem norm_source (z : Metric.sphere source.center source.radius) :
    ‖(z : ℂ)‖ = 1 / 2 := by
  simpa [source, Metric.mem_sphere, dist_zero_right] using z.property
theorem source_ne_zero (z : Metric.sphere source.center source.radius) :
    (z : ℂ) ≠ 0 := by
  intro hz
  have h := norm_source z
  rw [hz, norm_zero] at h
  norm_num at h
def siteTrace {ι : Type*} (p : Shape ι) (i : ι) : OnContour source :=
  constantTrace (site (p.1 i))
theorem siteTrace_smooth {ι : Type*} [Fintype ι] (i : ι) :
    ContDiff ℝ ∞ (fun p : Shape ι ↦ siteTrace p i) := by
  have h : ContDiff ℝ ∞ (fun p : Shape ι ↦ site (p.1 i)) := by
    change ContDiff ℝ ∞ (fun p : Shape ι ↦ exp (Complex.ofRealCLM (p.1 i) * I))
    fun_prop
  exact constantTrace.contDiff.comp h
theorem distance_units {ι : Type*} (p : Shape ι) (i : ι) :
    IsUnit (siteTrace p i - coordinate) := by
  apply (ContinuousMap.isUnit_iff_forall_ne_zero _).2
  intro z
  change site (p.1 i) - (z : ℂ) ≠ 0
  intro he
  have hn := congrArg norm (sub_eq_zero.mp he)
  rw [norm_site, norm_source z] at hn
  norm_num at hn
theorem inverse_value {F : OnContour source} (hF : IsUnit F)
    (z : Metric.sphere source.center source.radius) :
    Ring.inverse F z = (F z)⁻¹ := by
  obtain ⟨u, rfl⟩ := hF
  rw [Ring.inverse_unit]
  have h := congrArg (fun G : OnContour source ↦ G z) u.inv_mul
  have hdiv : (↑(u⁻¹) : OnContour source) z = 1 / (u : OnContour source) z :=
    (eq_div_iff ((ContinuousMap.isUnit_iff_forall_ne_zero _).mp u.isUnit z)).2 h
  exact hdiv.trans (one_div _)
def exponentTrace {ι : Type*} [Fintype ι] (p : Shape ι) : OnContour source :=
  ∑ i, constantTrace (p.2 i : ℂ) * (siteTrace p i + coordinate) *
    Ring.inverse (siteTrace p i - coordinate)
theorem exponentTrace_apply {ι : Type*} [Fintype ι] (p : Shape ι)
    (z : Metric.sphere source.center source.radius) : exponentTrace p z = exponent p z := by
  simp only [exponentTrace, exponent, AtomMotion.kernel, ContinuousMap.sum_apply,
    ContinuousMap.mul_apply, ContinuousMap.add_apply, inverse_value (distance_units p _),
    div_eq_mul_inv, mul_assoc]
  rfl
theorem exponentTrace_smooth {ι : Type*} [Fintype ι] :
    ContDiff ℝ ∞ (exponentTrace : Shape ι → OnContour source) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  unfold exponentTrace
  apply ContDiffAt.sum
  intro i _
  have hdist : ContDiffAt ℝ ∞ (fun q : Shape ι ↦ siteTrace q i - coordinate) p :=
    (siteTrace_smooth i).contDiffAt.sub contDiffAt_const
  have hInv : ContDiffAt ℝ ∞ (Ring.inverse : OnContour source → OnContour source)
      (siteTrace p i - coordinate) := by
    obtain ⟨u, hu⟩ := distance_units p i
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have hm : ContDiff ℝ ∞ (fun q : Shape ι ↦ Complex.ofRealCLM (q.2 i)) := by fun_prop
  have hi : ContDiffAt ℝ ∞ (fun q : Shape ι ↦ Ring.inverse (siteTrace q i - coordinate)) p :=
    ContDiffAt.comp (g := (Ring.inverse : OnContour source → OnContour source)) p hInv hdist
  exact ((constantTrace.contDiff.comp hm).contDiffAt.mul
    ((siteTrace_smooth i).contDiffAt.add contDiffAt_const)).mul hi
def functionTrace {ι : Type*} [Fintype ι] (p : Shape ι) : OnContour source :=
  NormedSpace.exp (-exponentTrace p)
theorem functionTrace_apply {ι : Type*} [Fintype ι] (p : Shape ι)
    (z : Metric.sphere source.center source.radius) : functionTrace p z = diskFunction p z := by
  have heval : Continuous (ContinuousMap.evalAlgHom ℂ ℂ z : OnContour source → ℂ) :=
    (ContinuousMap.evalCLM ℂ z).continuous
  change ContinuousMap.evalAlgHom ℂ ℂ z (NormedSpace.exp (-exponentTrace p)) = _
  rw [NormedSpace.map_exp _ heval, diskFunction, Complex.exp_eq_exp_ℂ]
  congr 1
  exact (ContinuousMap.neg_apply _ _).trans (congrArg Neg.neg (exponentTrace_apply p z))
theorem functionTrace_smooth {ι : Type*} [Fintype ι] :
    ContDiff ℝ ∞ (functionTrace : Shape ι → OnContour source) := by
  have he : ContDiff ℝ ∞ (NormedSpace.exp : OnContour source → OnContour source) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact he.comp exponentTrace_smooth.neg
def weightTrace (n : ℕ) : OnContour source :=
  ⟨fun z ↦ 1 / (z : ℂ) ^ (n + 1),
    continuous_const.div (continuous_subtype_val.pow _) (fun z ↦ pow_ne_zero _ (source_ne_zero z))⟩
theorem diskFunction_holomorphic {ι : Type*} [Fintype ι] (p : Shape ι) :
    DiffContOnCl ℂ (diskFunction p) (Metric.ball 0 (1 / 2)) := by
  apply DifferentiableOn.diffContOnCl
  apply DifferentiableOn.mono _ Metric.closure_ball_subset_closedBall
  intro z hz
  have hn : ‖z‖ < 1 := by
    have h := hz
    rw [Metric.mem_closedBall, dist_zero_right] at h
    linarith
  have hden (i : ι) : site (p.1 i) - z ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, norm_site] at hn
    exact (lt_irrefl 1) hn
  have hterm (i : ι) : DifferentiableAt ℂ
      (fun w ↦ (p.2 i : ℂ) * AtomMotion.kernel (p.1 i) w) z := by
    unfold AtomMotion.kernel
    exact (differentiableAt_const _).mul
      (((differentiableAt_const _).add differentiableAt_id).div
        ((differentiableAt_const _).sub differentiableAt_id) (hden i))
  have hsum : DifferentiableAt ℂ (exponent p) z := by
    unfold exponent
    exact DifferentiableAt.fun_sum fun i _ ↦ hterm i
  exact (Complex.differentiableAt_exp.comp z hsum.neg).differentiableWithinAt
theorem integral_eq_coeff {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) :
    (2 * (π : ℂ) * I)⁻¹ * integrate source (weightTrace n * functionTrace p) =
      coeff n (diskFunction p) := by
  rw [← CoefficientProjectionFlow.extract_eq_coeff (by norm_num : 0 < (1 / 2 : ℝ))
    n (diskFunction_holomorphic p), CoefficientProjectionFlow.extract, integrate_eq_circleIntegral]
  congr 1
  apply circleIntegral.integral_congr source.nonneg
  intro z hz
  rw [extend_apply _ _ hz, ContinuousMap.mul_apply, functionTrace_apply]
  rfl
theorem contDiff_coeff_diskFunction {ι : Type*} [Fintype ι] (n : ℕ) :
    ContDiff ℝ ∞ (fun p : Shape ι ↦ coeff n (diskFunction p)) := by
  have htrace : ContDiff ℝ ∞ (fun p : Shape ι ↦ weightTrace n * functionTrace p) :=
    contDiff_const.mul functionTrace_smooth
  have hint : ContDiff ℝ ∞ (fun p : Shape ι ↦
      (2 * (π : ℂ) * I)⁻¹ * integrate source (weightTrace n * functionTrace p)) :=
    contDiff_const.mul ((integrate source).contDiff.comp htrace)
  have he : (fun p : Shape ι ↦ coeff n (diskFunction p)) =
      (fun p : Shape ι ↦ (2 * (π : ℂ) * I)⁻¹ * integrate source (weightTrace n * functionTrace p)) :=
    funext fun p ↦ (integral_eq_coeff n p).symm
  rw [he]
  exact hint
theorem contDiff_objective {ι : Type*} [Fintype ι] (n : ℕ) :
    ContDiff ℝ ∞ (fun p : Shape ι ↦ (coeff n (diskFunction p)).re) :=
  Complex.reCLM.contDiff.comp (contDiff_coeff_diskFunction n)
theorem contDiffOn_objective_along {ι : Type*} [Fintype ι] (n : ℕ)
    {α : ℝ → Shape ι} {s : Set ℝ} (hα : ContDiffOn ℝ ∞ α s) :
    ContDiffOn ℝ ∞ (fun t ↦ (coeff n (diskFunction (α t))).re) s :=
  (contDiff_objective n).comp_contDiffOn hα
end Krzyz.AtomicCoefficientSmooth

end
end Source_Krzyz_AtomicCoefficientSmooth

-- Source file: Krzyz/AtomicLieJets.lean
section Source_Krzyz_AtomicLieJets

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Krzyz.AtomicLieJets
open AtomMotion ContourAtomMotion ContourReflection
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def along (v : E → E) (f : E → F) : ℕ → E → F
  | 0 => f
  | j+1 => fun p => fderiv ℝ (along v f j) p (v p)
theorem smooth_along {v : E → E} {f : E → F} {s : Set E} (hs : IsOpen s)
    (hv : ContDiffOn ℝ ∞ v s) (hf : ContDiffOn ℝ ∞ f s) (j : ℕ) :
    ContDiffOn ℝ ∞ (along v f j) s := by
  induction j with
  | zero => exact hf
  | succ j ih => exact (ih.fderiv_of_isOpen hs (by simp)).clm_apply hv
theorem iteratedDeriv_eq_along {v : E → E} {f : E → F} {s : Set E} (hs : IsOpen s)
    (hv : ContDiffOn ℝ ∞ v s) (hf : ContDiffOn ℝ ∞ f s) {α : ℝ → E} {T : Set ℝ}
    (hT : IsOpen T) (hsafe : MapsTo α T s)
    (hODE : ∀ t ∈ T, HasDerivAt α (v (α t)) t) (j : ℕ) :
    ∀ t ∈ T, iteratedDeriv j (fun u => f (α u)) t = along v f j (α t) := by
  induction j with
  | zero => simp [along]
  | succ j ih =>
    intro t ht
    have he : iteratedDeriv j (fun u => f (α u)) =ᶠ[𝓝 t]
        fun u => along v f j (α u) := by
      filter_upwards [hT.mem_nhds ht] with u hu
      exact ih u hu
    have hd := ((smooth_along hs hv hf j).contDiffAt (hs.mem_nhds (hsafe ht))).differentiableAt
      (by simp)
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (hd.hasFDerivAt.comp_hasDerivAt t (hODE t ht)).deriv
theorem smooth_paired {ι σ : Type*} [Fintype ι] [Fintype σ]
    (C : σ → Contour) (G : ∀ i, OnContour (C i)) (n : ℕ) :
    ContDiffOn ℝ ∞ (pairedAtomVelocity (ι := ι) C G n) {p | Safe C n p} := by
  have h := (contDiffOn_const (c := (2 : ℝ))).smul (contDiffOn_atomVelocity (ι := ι) C G n)
  exact h.congr (fun p _ => pairedAtomVelocity_eq C G n p)
end Krzyz.AtomicLieJets

end
end Source_Krzyz_AtomicLieJets

-- Source file: Krzyz/MeromorphicProjector.lean
section Source_Krzyz_MeromorphicProjector

noncomputable section
namespace Krzyz.MeromorphicProjector
open Complex Metric Set
open scoped Real
def turn : ℂ := 2 * (Real.pi : ℂ) * I
theorem turn_ne_zero : turn ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
def differentialKernel (w u : ℂ) : ℂ := (w - u)⁻¹ + (2 * u)⁻¹
theorem differentialKernel_eq {κ w u : ℂ} (hκ : κ ≠ 0) (hu : u ≠ 0) (hw : w ≠ u) :
    ContourProjector.kernel κ w u / (2 * κ * u) = differentialKernel w u := by
  unfold ContourProjector.kernel differentialKernel
  field_simp [hκ, hu, sub_ne_zero.mpr hw]; ring
def project (c : ℂ) (r : ℝ) (Q : ℂ → ℂ) (w : ℂ) : ℂ :=
  (∮ u in C(c, r), differentialKernel w u * Q u) / turn
theorem continuousOn_reciprocal_sub {S : Set ℂ} {a : ℂ} (ha : a ∉ S) :
    ContinuousOn (fun u : ℂ => (u - a)⁻¹) S := by
  refine (continuousOn_id.sub continuousOn_const).inv₀ ?_
  intro u hu
  apply sub_ne_zero.mpr
  intro h
  change u = a at h
  exact ha (h ▸ hu)
theorem continuousOn_reverse_reciprocal {S : Set ℂ} {w : ℂ} (hw : w ∉ S) :
    ContinuousOn (fun u : ℂ => (w - u)⁻¹) S := by
  have he : (fun u : ℂ => (w - u)⁻¹) = fun u => -((u - w)⁻¹) := by
    funext u
    rw [← neg_sub u w, inv_neg]
  rw [he]
  exact (continuousOn_reciprocal_sub hw).neg
theorem continuousOn_half_reciprocal {S : Set ℂ} (h0 : (0 : ℂ) ∉ S) :
    ContinuousOn (fun u : ℂ => (2 * u)⁻¹) S := by
  simp only [mul_inv_rev]
  have h : ContinuousOn (fun u : ℂ => (u - 0)⁻¹ * (2 : ℂ)⁻¹) S :=
    (continuousOn_reciprocal_sub h0).mul continuousOn_const
  simpa only [sub_zero] using h
theorem power_integral {c a : ℂ} {r : ℝ} (ha : a ∈ ball c r) (m : ℕ) :
    (∮ u in C(c, r), ((u - a)⁻¹) ^ (m + 1)) = if m = 0 then turn else 0 := by
  by_cases hm : m = 0
  · subst m
    simpa [turn] using circleIntegral.integral_sub_inv_of_mem_ball ha
  rw [if_neg hm]
  have hi : -(↑(m + 1) : ℤ) ≠ -1 := by omega
  simpa only [zpow_neg, zpow_natCast, inv_pow] using
    circleIntegral.integral_sub_zpow_of_ne hi c a r
theorem cauchy_power_integral {c a w : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ ball c r) (hw : w ∉ sphere c r) (hwa : w ≠ a) (m : ℕ) :
    (∮ u in C(c, r), (w - u)⁻¹ * ((u - a)⁻¹) ^ (m + 1)) =
      ((w - a)⁻¹) ^ (m + 1) * (turn + ∮ u in C(c, r), (w - u)⁻¹) := by
  have ha' : a ∉ sphere c r := fun h => (ne_of_lt ha) h
  have hc := continuousOn_reverse_reciprocal hw
  have hp := continuousOn_reciprocal_sub ha'
  have hc' (u : ℂ) (hu : u ∈ sphere c r) : w - u ≠ 0 :=
    sub_ne_zero.mpr fun h => hw (h.symm ▸ hu)
  have hp' (u : ℂ) (hu : u ∈ sphere c r) : u - a ≠ 0 :=
    sub_ne_zero.mpr fun h => ha' (h ▸ hu)
  induction m with
  | zero =>
    have he : EqOn (fun u => (w-u)⁻¹ * ((u-a)⁻¹) ^ (0+1 : ℕ))
        (fun u => (w-a)⁻¹ * ((u-a)⁻¹ + (w-u)⁻¹)) (sphere c r) := by
      intro u hu
      dsimp
      field_simp [hc' u hu, hp' u hu, sub_ne_zero.mpr hwa]; ring
    rw [circleIntegral.integral_congr hr.le he, circleIntegral.integral_const_mul,
      circleIntegral.integral_add (hp.circleIntegrable hr.le) (hc.circleIntegrable hr.le),
      circleIntegral.integral_sub_inv_of_mem_ball ha, pow_one, turn]
  | succ m ih =>
    have he : EqOn (fun u => (w-u)⁻¹ * ((u-a)⁻¹) ^ (m+1+1))
        (fun u => (w-a)⁻¹ * ((u-a)⁻¹ ^ (m+1+1) + (w-u)⁻¹ * ((u-a)⁻¹) ^ (m+1)))
        (sphere c r) := by
      intro u hu
      dsimp
      rw [pow_succ ((u-a)⁻¹) (m+1)]
      field_simp [hc' u hu, hp' u hu, sub_ne_zero.mpr hwa]; ring
    have hpow : ContinuousOn (fun u => (u-a)⁻¹ ^ (m+1+1)) (sphere c r) := hp.pow _
    have hmul : ContinuousOn (fun u => (w-u)⁻¹ * (u-a)⁻¹ ^ (m+1)) (sphere c r) :=
      hc.mul (hp.pow _)
    rw [circleIntegral.integral_congr hr.le he, circleIntegral.integral_const_mul,
      circleIntegral.integral_add (hpow.circleIntegrable hr.le)
        (hmul.circleIntegrable hr.le), power_integral ha (m+1),
      if_neg (Nat.succ_ne_zero m), zero_add, ih, pow_succ ((w-a)⁻¹) (m+1)]
    ring
def constant (c : ℂ) (r : ℝ) (Q : ℂ → ℂ) : ℂ :=
  (∮ u in C(c, r), (2 * u)⁻¹ * Q u) / turn
def cauchy (c : ℂ) (r : ℝ) (Q : ℂ → ℂ) (w : ℂ) : ℂ :=
  (∮ u in C(c, r), (w - u)⁻¹ * Q u) / turn
theorem project_eq {c w : ℂ} {r : ℝ} {Q : ℂ → ℂ} (hr : 0 < r)
    (h0 : (0 : ℂ) ∉ sphere c r) (hw : w ∉ sphere c r)
    (hQ : ContinuousOn Q (sphere c r)) : project c r Q w = cauchy c r Q w + constant c r Q := by
  unfold project cauchy constant
  have h1 : ContinuousOn (fun u => (w-u)⁻¹ * Q u) (sphere c r) :=
    (continuousOn_reverse_reciprocal hw).mul hQ
  have h2 : ContinuousOn (fun u => (2*u)⁻¹ * Q u) (sphere c r) :=
    (continuousOn_half_reciprocal h0).mul hQ
  have h := circleIntegral.integral_add (h1.circleIntegrable hr.le) (h2.circleIntegrable hr.le)
  simp only [differentialKernel, add_mul, h, add_div]
theorem cauchy_regular {c w : ℂ} {r : ℝ} {H : ℂ → ℂ} (hr : 0 < r)
    (hH : DifferentiableOn ℂ H (closedBall c r)) :
    (w ∉ closedBall c r → cauchy c r H w = 0) ∧
    (w ∈ ball c r → cauchy c r H w = -H w) := by
  constructor
  · intro hw
    have hf : DifferentiableOn ℂ (fun u => (w - u)⁻¹ * H u) (closedBall c r) := by
      apply DifferentiableOn.mul _ hH
      refine ((differentiableOn_const w).sub differentiableOn_id).inv ?_
      intro u hu
      apply sub_ne_zero.mpr
      intro h
      change w = u at h
      exact hw (h.symm ▸ hu)
    rw [cauchy, (hf.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le,
      zero_div]
  · intro hw
    have h := (hH.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_sub_inv_smul hw
    have he : (fun u => (w - u)⁻¹ * H u) = fun u => -((u - w)⁻¹ * H u) := by
      funext u
      rw [← neg_sub u w, inv_neg, neg_mul]
    have hneg : (∮ u in C(c, r), -((u - w)⁻¹ * H u)) =
        -(∮ u in C(c, r), (u - w)⁻¹ * H u) := by
      simpa only [neg_one_mul] using
        circleIntegral.integral_const_mul (-1 : ℂ) (fun u => (u-w)⁻¹ * H u) c r
    rw [cauchy, he, hneg]
    change -(∮ u in C(c, r), (u - w)⁻¹ • H u) / turn = -H w
    rw [h, smul_eq_mul, neg_div]
    change -((turn * H w) / turn) = -H w
    rw [mul_comm turn, mul_div_cancel_right₀ _ turn_ne_zero]
theorem constant_regular {c : ℂ} {r : ℝ} {H : ℂ → ℂ} (hr : 0 < r)
    (h0 : (0 : ℂ) ∉ closedBall c r) (hH : DifferentiableOn ℂ H (closedBall c r)) :
    constant c r H = 0 := by
  have hf : DifferentiableOn ℂ (fun u : ℂ => (2 * u)⁻¹ * H u) (closedBall c r) := by
    apply DifferentiableOn.mul _ hH
    refine ((differentiableOn_const (2 : ℂ)).mul differentiableOn_id).inv ?_
    intro u hu
    exact mul_ne_zero (by norm_num) (fun e => h0 (e ▸ hu))
  rw [constant, (hf.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le,
    zero_div]
theorem constant_add_regular {c : ℂ} {r : ℝ} {F H : ℂ → ℂ} (hr : 0 < r)
    (h0 : (0 : ℂ) ∉ closedBall c r) (hF : ContinuousOn F (sphere c r))
    (hH : DifferentiableOn ℂ H (closedBall c r)) :
    constant c r (fun u => F u + H u) = constant c r F := by
  have hc := continuousOn_half_reciprocal (fun h => h0 (sphere_subset_closedBall h))
  have h1 : ContinuousOn (fun u => (2*u)⁻¹ * F u) (sphere c r) := hc.mul hF
  have h2 : ContinuousOn (fun u => (2*u)⁻¹ * H u) (sphere c r) :=
    hc.mul (hH.continuousOn.mono sphere_subset_closedBall)
  calc
    _ = constant c r F + constant c r H := by
      simp only [constant, mul_add, circleIntegral.integral_add (h1.circleIntegrable hr.le)
        (h2.circleIntegrable hr.le), add_div]
    _ = _ := by rw [constant_regular hr h0 hH, add_zero]
theorem project_regular {c w : ℂ} {r : ℝ} {H : ℂ → ℂ} (hr : 0 < r)
    (h0 : (0 : ℂ) ∉ closedBall c r) (hH : DifferentiableOn ℂ H (closedBall c r)) :
    (w ∉ closedBall c r → project c r H w = 0) ∧
    (w ∈ ball c r → project c r H w + H w = 0) := by
  have h := cauchy_regular (w := w) hr hH
  have hs : ContinuousOn H (sphere c r) := hH.continuousOn.mono sphere_subset_closedBall
  have he (hw : w ∉ sphere c r) : project c r H w = cauchy c r H w := by
    rw [project_eq hr (fun hz => h0 (sphere_subset_closedBall hz)) hw hs,
      constant_regular hr h0 hH, add_zero]
  exact ⟨fun hw => (he (fun hz => hw (sphere_subset_closedBall hz))).trans (h.1 hw),
    fun hw => by rw [he (fun hz => (ne_of_lt hw) hz), h.2 hw, neg_add_cancel]⟩
theorem cauchy_add {c w : ℂ} {r : ℝ} {F G : ℂ → ℂ} (hr : 0 < r)
    (hw : w ∉ sphere c r) (hF : ContinuousOn F (sphere c r))
    (hG : ContinuousOn G (sphere c r)) :
    cauchy c r (fun u => F u + G u) w = cauchy c r F w + cauchy c r G w := by
  have hc := continuousOn_reverse_reciprocal hw
  have h1 : ContinuousOn (fun u => (w-u)⁻¹ * F u) (sphere c r) := hc.mul hF
  have h2 : ContinuousOn (fun u => (w-u)⁻¹ * G u) (sphere c r) := hc.mul hG
  unfold cauchy
  simp only [mul_add, circleIntegral.integral_add (h1.circleIntegrable hr.le)
    (h2.circleIntegrable hr.le), add_div]
theorem cauchy_scale (c w : ℂ) (r : ℝ) (v : ℂ) (F : ℂ → ℂ) :
    cauchy c r (fun u => v * F u) w = v * cauchy c r F w := by
  unfold cauchy
  simp only [mul_left_comm _ v, circleIntegral.integral_const_mul, mul_div_assoc]
theorem cauchy_pole {c a w : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ ball c r) (hw : w ∉ sphere c r) (hwa : w ≠ a) (m : ℕ) :
    cauchy c r (fun u => ((u-a)⁻¹) ^ (m+1)) w =
      ((w-a)⁻¹) ^ (m+1) * (1 + cauchy c r (fun _ => 1) w) := by
  unfold cauchy
  simp only [mul_one, cauchy_power_integral hr ha hw hwa m, mul_div_assoc, add_div,
    div_self turn_ne_zero]
def principal {ι : Type*} (S : Finset ι) (a : ι → ℂ) (m : ι → ℕ) (v : ι → ℂ)
    (w : ℂ) : ℂ := ∑ i ∈ S, v i * ((w - a i)⁻¹) ^ (m i + 1)
theorem principal_continuousOn {ι : Type*} {S : Finset ι} {c : ℂ} {r : ℝ}
    {a : ι → ℂ} {m : ι → ℕ} {v : ι → ℂ} (ha : ∀ i ∈ S, a i ∈ ball c r) :
    ContinuousOn (principal S a m v) (sphere c r) := by
  classical
  unfold principal
  refine continuousOn_finsetSum _ fun i hi => continuousOn_const.mul ?_
  have hn : a i ∉ sphere c r := fun h => (ne_of_lt (ha i hi)) h
  exact (continuousOn_reciprocal_sub hn).pow _
theorem cauchy_principal {ι : Type*} {S : Finset ι} {c w : ℂ} {r : ℝ}
    {a : ι → ℂ} {m : ι → ℕ} {v : ι → ℂ} (hr : 0 < r)
    (ha : ∀ i ∈ S, a i ∈ ball c r) (hw : w ∉ sphere c r)
    (hw' : ∀ i ∈ S, w ≠ a i) :
    cauchy c r (principal S a m v) w =
      principal S a m v w * (1 + cauchy c r (fun _ => 1) w) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [principal, cauchy, circleIntegral]
  | insert i S hi ih =>
    have haS : ∀ j ∈ S, a j ∈ ball c r := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hwi : w ≠ a i := hw' i (Finset.mem_insert_self i S)
    have hai := ha i (Finset.mem_insert_self i S)
    have hai' : a i ∉ sphere c r := fun h => (ne_of_lt hai) h
    have hterm : ContinuousOn (fun u : ℂ => v i * ((u-a i)⁻¹) ^ (m i + 1)) (sphere c r) :=
      continuousOn_const.mul ((continuousOn_reciprocal_sub hai').pow _)
    have he : principal (insert i S) a m v =
        fun u => v i * ((u-a i)⁻¹) ^ (m i + 1) + principal S a m v u := by
      funext u
      simp [principal, Finset.sum_insert hi]
    rw [he, cauchy_add hr hw hterm (principal_continuousOn haS), cauchy_scale,
      cauchy_pole hr hai hw hwi, ih haS (fun j hj => hw' j (Finset.mem_insert_of_mem hj)),
      add_mul, mul_assoc]
theorem project_principal_add_regular {ι : Type*} {S : Finset ι} {c w : ℂ} {r : ℝ}
    {a : ι → ℂ} {m : ι → ℕ} {v : ι → ℂ} {H : ℂ → ℂ} (hr : 0 < r)
    (h0 : (0 : ℂ) ∉ closedBall c r) (ha : ∀ i ∈ S, a i ∈ ball c r)
    (hH : DifferentiableOn ℂ H (closedBall c r)) :
    let Q := fun u => principal S a m v u + H u
    (w ∉ closedBall c r → project c r Q w = principal S a m v w +
      constant c r (principal S a m v)) ∧
    (w ∈ ball c r → (∀ i ∈ S, w ≠ a i) →
      project c r Q w + Q w = principal S a m v w + constant c r (principal S a m v)) := by
  dsimp only
  have hP := principal_continuousOn (m := m) (v := v) ha
  have hHs := hH.continuousOn.mono sphere_subset_closedBall
  have hHc := cauchy_regular (w := w) hr hH
  have h1 := cauchy_regular (c := c) (w := w) hr (differentiableOn_const (1 : ℂ))
  have he (hw : w ∉ sphere c r) (hwp : ∀ i ∈ S, w ≠ a i) :
      project c r (fun u => principal S a m v u + H u) w =
        principal S a m v w * (1 + cauchy c r (fun _ => 1) w) + cauchy c r H w +
          constant c r (principal S a m v) := by
    have hsum : ContinuousOn (fun u => principal S a m v u + H u) (sphere c r) := hP.add hHs
    rw [project_eq hr (fun h => h0 (sphere_subset_closedBall h)) hw hsum,
      cauchy_add hr hw hP hHs, cauchy_principal hr ha hw hwp, constant_add_regular hr h0 hP hH]
  constructor
  · intro hw
    rw [he (fun h => hw (sphere_subset_closedBall h))
      (fun i hi h => hw (h.symm ▸ ball_subset_closedBall (ha i hi))), h1.1 hw, hHc.1 hw]
    ring
  · intro hw hwp
    rw [he (fun h => (ne_of_lt hw) h) hwp, h1.2 hw, hHc.2 hw]
    ring
end Krzyz.MeromorphicProjector

end
end Source_Krzyz_MeromorphicProjector

-- Source file: Krzyz/AtomicEvolution.lean
section Source_Krzyz_AtomicEvolution

noncomputable section
namespace Krzyz.AtomicEvolution
open Set Complex Metric ContourAtomMotion AtomMotion
set_option maxHeartbeats 1200000 in
theorem integrate_complex_smul (c : Contour) (a : ℂ) (f : OnContour c) :
    integrate c (a • f) = a * integrate c f := by
  simp only [integrate_eq_circleIntegral]
  rw [← circleIntegral.integral_const_mul]
  apply circleIntegral.integral_congr c.nonneg
  intro z hz
  simp only [extend_apply _ _ hz, ContinuousMap.smul_apply, smul_eq_mul]
set_option maxHeartbeats 1200000 in
def turns {κ : Type*} [Fintype κ] (C : κ → Contour) :
    (∀ j, OnContour (C j)) →ₗ[ℂ] ℂ where
  toFun f := (2 * (Real.pi : ℂ) * I)⁻¹ * ∑ j, integrate (C j) (f j)
  map_add' f g := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, mul_add]
  map_smul' a f := by
    simp only [Pi.smul_apply, integrate_complex_smul, ← Finset.mul_sum,
      RingHom.id_apply, smul_eq_mul]
    ring
set_option maxHeartbeats 1200000 in
def weighted {ι κ : Type*} [Fintype ι] (C : κ → Contour)
    (G : ∀ j, OnContour (C j)) (n : ℕ) (p : Shape ι) (w : ℂ) (j : κ) : OnContour (C j) :=
  kernelMap (C j) w * G j * Ring.inverse (phaseMap (C j) n p)
set_option maxHeartbeats 1200000 in
def slope {ι κ : Type*} [Fintype ι] (C : κ → Contour)
    (G : ∀ j, OnContour (C j)) (n : ℕ) (p : Shape ι) (w : ℂ) (j : κ) : OnContour (C j) :=
  kernelDerivativeMap (C j) w * G j * Ring.inverse (phaseMap (C j) n p)
set_option maxHeartbeats 1200000 in
def unweighted {κ : Type*} (C : κ → Contour) (G : ∀ j, OnContour (C j))
    (w : ℂ) (j : κ) : OnContour (C j) := kernelMap (C j) w * G j
set_option maxHeartbeats 1200000 in
theorem sum_at_point {ι : Type*} [Fintype ι] (p : Shape ι) (n : ℕ)
    (w u g : ℂ) (hu : u ≠ 0) (hwu : w ≠ u)
    (hsu : ∀ i, site (p.1 i) ≠ u) (hsw : ∀ i, site (p.1 i) ≠ w)
    (hd : phaseDeriv n p u ≠ 0) :
    ∑ i, (((p.2 i : ℂ)*I*site (p.1 i)/n * AtomMotion.kernel (p.1 i) w) *
        (kernelDerivative (site (p.1 i)) u * g * (phaseDeriv n p u)⁻¹) -
      (2*(p.2 i : ℂ)*w*site (p.1 i)*I/n / (site (p.1 i)-w)^2) *
        (ContourAtomMotion.kernel (site (p.1 i)) u * g * (phaseDeriv n p u)⁻¹)) =
      I * (ContourAtomMotion.kernel w u * g) - (I * phaseDeriv n p w) *
        (ContourAtomMotion.kernel w u * g * (phaseDeriv n p u)⁻¹) := by
  let a (i : ι) (z : ℂ) := 2*(p.2 i : ℂ)*site (p.1 i)/(site (p.1 i)-z)^2
  let c := I / (n:ℂ) * ContourAtomMotion.kernel w u * g * (phaseDeriv n p u)⁻¹
  calc
    _ = ∑ i, c * (u * a i u - w * a i w) := by
      apply Finset.sum_congr rfl
      intro i _
      have hv := congrArg (fun t : ℂ => ((p.2 i : ℂ)*I*site (p.1 i)/(n:ℂ)) *
          g * (phaseDeriv n p u)⁻¹ * t)
        (one_atom_variation hu (sub_ne_zero.mpr (hsu i)) (sub_ne_zero.mpr (hsw i))
          (sub_ne_zero.mpr hwu))
      dsimp only [a, c, AtomMotion.kernel]
      convert hv using 1 <;> ring
    _ = c * (u * (∑ i, a i u) - w * (∑ i, a i w)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (ContourAtomMotion.kernel w u * g * (phaseDeriv n p u)⁻¹) *
        (I * phaseDeriv n p u - I * phaseDeriv n p w) := by
      unfold c a phaseDeriv
      ring
    _ = _ := by field_simp [hd]
set_option maxHeartbeats 1200000 in
def complexResponse {ι : Type*} [Fintype ι] (p : Shape ι) (n : ℕ)
    (q q' : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∑ i, ((p.2 i : ℂ) * q' (site (p.1 i)) * AtomMotion.kernel (p.1 i) w -
    (p.2 i : ℂ) * (2 * w * site (p.1 i) * I * (q (site (p.1 i)) / n) /
      (site (p.1 i) - w) ^ 2))
set_option maxHeartbeats 1200000 in
theorem complexContourResponse_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} (G : ∀ j, OnContour (C j)) {n : ℕ} {p : Shape ι}
    (hs : Safe C n p) (w : ℂ) (hw : ∀ j (u : sphere (C j).center (C j).radius), w ≠ (u:ℂ))
    (hsite : ∀ i, site (p.1 i) ≠ w) :
    complexResponse p n (contourVelocity C G n p) (spatialVelocity C G n p) w =
      I * turns C (unweighted C G w) - (I * phaseDeriv n p w) * contourVelocity C G n p w := by
  let s (i : ι) := site (p.1 i)
  let a (i : ι) := (p.2 i : ℂ)*I*s i/n * AtomMotion.kernel (p.1 i) w
  let b (i : ι) := 2*(p.2 i : ℂ)*w*s i*I/n / (s i-w)^2
  let F := weighted C G n p
  let D := slope C G n p
  have hsum : (∑ i, (a i • D (s i) - b i • F (s i))) =
      I • unweighted C G w - (I * phaseDeriv n p w) • F w := by
    funext j
    apply ContinuousMap.ext
    intro u
    have hev (i : ι) := kernelMap_apply hs j (fun x => (hs j x).2.1 i) u
    have hes (i : ι) := kernelDerivativeMap_apply (C j) (fun x => (hs j x).2.1 i) u
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, ContinuousMap.sum_apply,
      ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, D, F, slope, weighted,
      unweighted, ContinuousMap.mul_apply, s, a, b, hev, hes, kernelMap_apply hs j (hw j) u,
      phaseMap_inverse_apply_of_safe hs j u]
    exact sum_at_point p n w u (G j u) (hs j u).1 (hw j u) (hs j u).2.1 hsite (hs j u).2.2
  have hout := congrArg (turns C) hsum
  simp only [map_sum, map_sub, map_smul, smul_eq_mul] at hout
  trans ∑ i, (a i * turns C (D (s i)) - b i * turns C (F (s i)))
  · unfold complexResponse
    apply Finset.sum_congr rfl
    intro i _
    change (p.2 i : ℂ) * (I * s i / n * turns C (D (s i))) * AtomMotion.kernel (p.1 i) w -
      (p.2 i : ℂ) * (2*w*s i*I*(turns C (F (s i))/n)/(s i-w)^2) = _
    dsimp only [a, b]
    ring
  · exact hout
set_option maxHeartbeats 1200000 in
theorem turns_unweighted_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} (G : ∀ j, OnContour (C j)) {n : ℕ} {p : Shape ι}
    (hs : Safe C n p) (w : ℂ) (F : κ → ℂ → ℂ)
    (htrace : ∀ j (u : sphere (C j).center (C j).radius), F j u = G j u)
    (hF : ∀ j, DifferentiableOn ℂ (F j) (closedBall (C j).center (C j).radius))
    (hr : ∀ j, 0 < (C j).radius)
    (h0 : ∀ j, (0:ℂ) ∉ closedBall (C j).center (C j).radius)
    (hw : ∀ j, w ∉ closedBall (C j).center (C j).radius) :
    turns C (unweighted C G w) = 0 := by
  have hz (j : κ) : integrate (C j) (unweighted C G w j) = 0 := by
    have h := (MeromorphicProjector.project_regular (w := w) (hr j) (h0 j) (hF j)).1 (hw j)
    unfold MeromorphicProjector.project at h
    have hturn : (2 * (Real.pi:ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
    have hi : (∮ u in C((C j).center, (C j).radius),
        MeromorphicProjector.differentialKernel w u * F j u) = 0 :=
      (div_eq_zero_iff.mp h).resolve_right hturn
    rw [integrate_eq_circleIntegral, ← hi]
    apply circleIntegral.integral_congr (C j).nonneg
    intro u hu
    have ha (z : sphere (C j).center (C j).radius) : w ≠ (z:ℂ) :=
      fun e => hw j (e ▸ sphere_subset_closedBall z.2)
    simp only [extend_apply _ _ hu, unweighted, ContinuousMap.mul_apply,
      kernelMap_apply hs j ha ⟨u,hu⟩, ← htrace j ⟨u,hu⟩, ContourAtomMotion.kernel,
      MeromorphicProjector.differentialKernel, one_div]
  change _ * ∑ j, integrate (C j) (unweighted C G w j) = 0
  simp only [hz, Finset.sum_const_zero, mul_zero]
set_option maxHeartbeats 1200000 in
theorem complexContourResponse_exterior {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} (G : ∀ j, OnContour (C j)) {n : ℕ} {p : Shape ι}
    (hs : Safe C n p) (w : ℂ) (hsite : ∀ i, site (p.1 i) ≠ w)
    (F : κ → ℂ → ℂ) (htrace : ∀ j (u : sphere (C j).center (C j).radius), F j u = G j u)
    (hF : ∀ j, DifferentiableOn ℂ (F j) (closedBall (C j).center (C j).radius))
    (hr : ∀ j, 0 < (C j).radius)
    (h0 : ∀ j, (0 : ℂ) ∉ closedBall (C j).center (C j).radius)
    (hw : ∀ j, w ∉ closedBall (C j).center (C j).radius) :
    complexResponse p n (contourVelocity C G n p) (spatialVelocity C G n p) w =
      -((I * phaseDeriv n p w) * contourVelocity C G n p w) := by
  have hout (j : κ) (z : sphere (C j).center (C j).radius) : w ≠ (z : ℂ) :=
    fun e ↦ hw j (e ▸ sphere_subset_closedBall z.2)
  rw [complexContourResponse_eq G hs w hout hsite,
    turns_unweighted_eq_zero G hs w F htrace hF hr h0 hw, mul_zero, zero_sub]
end Krzyz.AtomicEvolution

end
end Source_Krzyz_AtomicEvolution

-- Source file: Krzyz/AtomicReflectedEvolution.lean
section Source_Krzyz_AtomicReflectedEvolution

noncomputable section
open Set Complex
open scoped ComplexConjugate
namespace Krzyz.AtomicReflectedEvolution
open AtomMotion ContourAtomMotion ContourReflection AtomicEvolution
@[simp] theorem reflect_reflect (w : ℂ) : reflect (reflect w) = w := by
  simp [reflect]
theorem conj_site (a : ℝ) : conj (site a) = (site a)⁻¹ := by
  simpa only [reflect, inv_inv] using congrArg Inv.inv (reflect_site a)
theorem site_ne (a : ℝ) : site a ≠ 0 := Complex.exp_ne_zero _
theorem site_ne_reflect {a : ℝ} {w : ℂ} (h : site a ≠ w) :
    site a ≠ reflect w := by
  intro he
  exact h (by simpa only [reflect_site, reflect_reflect] using congrArg reflect he)
theorem conj_ne {w : ℂ} (hw : w ≠ 0) : conj w ≠ 0 := by
  intro he
  exact hw (by simpa using congrArg (starRingEnd ℂ) he)
theorem atom_kernel_reflect {a : ℝ} {w : ℂ}
    (hw : w ≠ 0) (ha : site a ≠ w) :
    AtomMotion.kernel a (reflect w) = -conj (AtomMotion.kernel a w) := by
  have hs := site_ne a
  have hcw := conj_ne hw
  have hsa := sub_ne_zero.mpr (site_ne_reflect ha)
  have hsub : (site a)⁻¹ - conj w ≠ 0 := by
    rw [← conj_site, ← map_sub]
    exact conj_ne (sub_ne_zero.mpr ha)
  simp only [AtomMotion.kernel, reflect, map_div₀, map_add, map_sub, conj_site] at *
  field_simp [hs, hcw, hsa, hsub]
  rw [show site a * conj w - 1 = -(1 - site a * conj w) by ring, div_neg,
    add_comm (site a * conj w) 1]
theorem atom_reciprocal_reflect {a : ℝ} {w : ℂ}
    (hw : w ≠ 0) (ha : site a ≠ w) :
    reflect w * site a / (site a - reflect w) ^ 2 =
      conj (w * site a / (site a - w) ^ 2) := by
  have hs := site_ne a
  have hcw := conj_ne hw
  have hsa := sub_ne_zero.mpr (site_ne_reflect ha)
  have hsub : (site a)⁻¹ - conj w ≠ 0 := by
    rw [← conj_site, ← map_sub]
    exact conj_ne (sub_ne_zero.mpr ha)
  simp only [reflect, map_div₀, map_mul, map_pow, map_sub, conj_site] at *
  field_simp [hs, hcw, hsa, hsub]
  ring
theorem phaseDeriv_reflect {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι)
    {w : ℂ} (hw : w ≠ 0) (hsite : ∀ i, site (p.1 i) ≠ w) :
    phaseDeriv n p (reflect w) = conj (phaseDeriv n p w) := by
  simp only [phaseDeriv, map_add, map_one, map_mul, map_div₀, map_natCast, map_sum]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he := congrArg (fun z : ℂ ↦ 2 * (p.2 i : ℂ) / n * z)
    (atom_reciprocal_reflect hw (hsite i))
  simp only [map_div₀, map_mul, map_pow, map_sub, Complex.conj_ofReal, map_ofNat] at he ⊢
  convert he using 1 <;> ring
def angleMultiplier (n : ℕ) (a : ℝ) (w : ℂ) : ℂ :=
  (2 * I / n) * (w * site a / (site a - w) ^ 2)
theorem angleMultiplier_reflect (n : ℕ) {a : ℝ} {w : ℂ}
    (hw : w ≠ 0) (ha : site a ≠ w) :
    angleMultiplier n a (reflect w) = -conj (angleMultiplier n a w) := by
  unfold angleMultiplier
  rw [atom_reciprocal_reflect hw ha]
  simp only [map_mul, map_div₀, map_natCast, map_ofNat, Complex.conj_I]
  ring
theorem complexResponse_formula {ι : Type*} [Fintype ι] (p : Shape ι)
    (n : ℕ) (q q' : ℂ → ℂ) (w : ℂ) :
    complexResponse p n q q' w = ∑ i, (p.2 i : ℂ) *
      (q' (site (p.1 i)) * AtomMotion.kernel (p.1 i) w -
      q (site (p.1 i)) * angleMultiplier n (p.1 i) w) := by
  unfold complexResponse
  apply Finset.sum_congr rfl
  intro i _
  unfold angleMultiplier
  ring
theorem paired_response {ι : Type*} [Fintype ι] (p : Shape ι) (n : ℕ)
    (q q' : ℂ → ℂ) {w : ℂ} (hw : w ≠ 0) (hsite : ∀ i, site (p.1 i) ≠ w) :
    complexResponse p n (paired q) (paired q') w =
      complexResponse p n q q' w - conj (complexResponse p n q q' (reflect w)) := by
  simp only [complexResponse_formula, map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [paired, reflect_site, map_mul, map_sub, conj_ofReal,
    atom_kernel_reflect hw (hsite i), angleMultiplier_reflect n hw (hsite i),
    map_neg, Complex.conj_conj]
  ring
theorem paired_exponentVelocity_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} (G : ∀ j, OnContour (C j)) {n : ℕ} {p : Shape ι}
    (hs : Safe C n p) {w : ℂ} (hw0 : w ≠ 0) (hsite : ∀ i, site (p.1 i) ≠ w)
    (F : κ → ℂ → ℂ)
    (htrace : ∀ j (u : Metric.sphere (C j).center (C j).radius), F j u = G j u)
    (hF : ∀ j, DifferentiableOn ℂ (F j) (Metric.closedBall (C j).center (C j).radius))
    (hr : ∀ j, 0 < (C j).radius)
    (h0 : ∀ j, (0 : ℂ) ∉ Metric.closedBall (C j).center (C j).radius)
    (hw : ∀ j, w ∉ Metric.closedBall (C j).center (C j).radius)
    (hwr : ∀ j, reflect w ∉ Metric.closedBall (C j).center (C j).radius) :
    exponentVelocity p (pairedAtomVelocity C G n p) w =
      -((I * phaseDeriv n p w) * pairedVelocity C G n p w) := by
  have hreal (i : ι) :
      ((pairedVelocity C G n p (site (p.1 i))).re : ℂ) =
        pairedVelocity C G n p (site (p.1 i)) := by
    apply Complex.ext
    · simp
    · simp [(occupied_site_reality C G n p i).1]
  have hreal' (i : ι) :
      ((pairedSlope C G n p (site (p.1 i))).re : ℂ) =
        pairedSlope C G n p (site (p.1 i)) := by
    apply Complex.ext
    · simp
    · simp [(occupied_site_reality C G n p i).2]
  have hresponse : exponentVelocity p (pairedAtomVelocity C G n p) w =
      complexResponse p n (pairedVelocity C G n p) (pairedSlope C G n p) w := by
    unfold exponentVelocity complexResponse pairedAtomVelocity velocity
    apply Finset.sum_congr rfl
    intro i _
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, hreal i, hreal' i]
  rw [hresponse]
  unfold pairedVelocity pairedSlope
  rw [paired_response p n _ _ hw0 hsite, complexContourResponse_exterior G hs w hsite
    F htrace hF hr h0 hw, complexContourResponse_exterior G hs (reflect w)
    (fun i ↦ site_ne_reflect (hsite i)) F htrace hF hr h0 hwr,
    phaseDeriv_reflect n p hw0 hsite]
  simp only [paired, map_neg, map_mul, Complex.conj_I, Complex.conj_conj]
  ring
theorem diskFunction_reflected_flow {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} (G : ∀ j, OnContour (C j)) {n : ℕ}
    {α : ℝ → Shape ι} {t : ℝ} (hα : HasDerivAt α (pairedAtomVelocity C G n (α t)) t)
    (hs : Safe C n (α t)) {w : ℂ} (hwd : w ∈ disk) (hw0 : w ≠ 0)
    (F : κ → ℂ → ℂ)
    (htrace : ∀ j (u : Metric.sphere (C j).center (C j).radius), F j u = G j u)
    (hF : ∀ j, DifferentiableOn ℂ (F j) (Metric.closedBall (C j).center (C j).radius))
    (hr : ∀ j, 0 < (C j).radius)
    (h0 : ∀ j, (0 : ℂ) ∉ Metric.closedBall (C j).center (C j).radius)
    (hw : ∀ j, w ∉ Metric.closedBall (C j).center (C j).radius)
    (hwr : ∀ j, reflect w ∉ Metric.closedBall (C j).center (C j).radius) :
    HasDerivAt (fun x ↦ diskFunction (α x) w)
      (I * phaseDeriv n (α t) w * pairedVelocity C G n (α t) w *
        diskFunction (α t) w) t := by
  have hsite (i : ι) : site ((α t).1 i) ≠ w := by
    intro he
    have hn := mem_disk.mp hwd
    rw [← he, AtomMotion.norm_site] at hn
    exact (lt_irrefl 1) hn
  have hh := hasDerivAt_diskFunction hα hwd
  rw [paired_exponentVelocity_eq G hs hw0 hsite F htrace hF hr h0 hw hwr, neg_neg, mul_comm]
    at hh
  exact hh
end Krzyz.AtomicReflectedEvolution

end
end Source_Krzyz_AtomicReflectedEvolution

-- Source file: Krzyz/SpatialCoefficientSplit.lean
section Source_Krzyz_SpatialCoefficientSplit

noncomputable section
namespace Krzyz.SpatialCoefficientSplit
open Filter Metric Set Polynomial
open scoped Topology
def state (n : ℕ) (f : ℂ → ℂ) (w : ℂ) : ℂ := f w / w ^ n
def spatialDeriv (κ : ℂ) (n : ℕ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  2 * κ * w * deriv (state n f) w
def euler (κ : ℂ) (n : ℕ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  2 * κ * (w * deriv f w - (n : ℂ) * f w)
theorem spatialDeriv_eq_div {κ : ℂ} {n : ℕ} {f : ℂ → ℂ} {w : ℂ}
    (hw : w ≠ 0) (hf : DifferentiableAt ℂ f w) :
    spatialDeriv κ n f w = euler κ n f w / w ^ n := by
  have hder := (hf.hasDerivAt.fun_div (hasDerivAt_pow n w) (pow_ne_zero n hw)).deriv
  unfold spatialDeriv euler state
  rw [hder]
  cases n with
  | zero => simp; ring
  | succ n =>
    rw [pow_succ w n]
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    field_simp
theorem iteratedDeriv_mul_id {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (j : ℕ) :
    iteratedDeriv j (fun w => w * deriv f w) 0 = (j : ℂ) * iteratedDeriv j f 0 := by
  cases j with
  | zero => simp
  | succ j =>
    have hId : ContDiffAt ℂ (↑(j + 1) : WithTop ℕ∞) (fun w : ℂ => w) 0 := by fun_prop
    rw [iteratedDeriv_fun_mul hId hf.deriv.contDiffAt, Finset.sum_eq_single 1]
    · rw [iteratedDeriv_fun_id_zero, if_pos rfl, Nat.choose_one_right, Nat.add_sub_cancel,
        iteratedDeriv_succ']
      simp
    · intro i _ hi
      simp [iteratedDeriv_fun_id_zero, hi]
    · simp
theorem coeff_euler {κ : ℂ} {n : ℕ} {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (j : ℕ) :
    coeff j (euler κ n f) = (2 * κ * ((j : ℂ) - n)) * coeff j f := by
  have h₁ : AnalyticAt ℂ (fun w => w * deriv f w) 0 := analyticAt_id.mul hf.deriv
  have h₂ : AnalyticAt ℂ (fun w => (n : ℂ) * f w) 0 := analyticAt_const.mul hf
  unfold coeff euler
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub h₁.contDiffAt h₂.contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_mul_id hf]
  ring
def negativeSpatial (κ : ℂ) (n : ℕ) (f : ℂ → ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range n, monomial (n - j) ((2 * κ * ((j : ℂ) - n)) * coeff j f)
theorem negativeSpatial_eval_zero (κ : ℂ) (n : ℕ) (f : ℂ → ℂ) :
    (negativeSpatial κ n f).eval 0 = 0 := by
  rw [negativeSpatial, eval_finsetSum]
  apply Finset.sum_eq_zero
  intro j hj
  have h : n - j ≠ 0 := by
    have hi := Finset.mem_range.mp hj
    omega
  simp [eval_monomial, zero_pow h]
theorem spatial_split {κ : ℂ} {n : ℕ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g disk ∧ g 0 = 0 ∧
      ∀ w ∈ disk, w ≠ 0 →
        spatialDeriv κ n f w = (negativeSpatial κ n f).eval w⁻¹ + g w := by
  have hfA : AnalyticOnNhd ℂ f disk := hf.analyticOnNhd isOpen_ball
  have hB : AnalyticOnNhd ℂ (euler κ n f) disk := by
    intro w hw
    have ha := hfA w hw
    unfold euler
    exact analyticAt_const.mul ((analyticAt_id.mul ha.deriv).sub (analyticAt_const.mul ha))
  obtain ⟨Q, hQ0, hq⟩ := (hB 0 zero_mem_disk).exists_eq_sum_add_pow_mul (n + 1)
  let T (w : ℂ) := ∑ j ∈ Finset.range (n + 1), coeff j (euler κ n f) * w ^ j
  have he (w : ℂ) : euler κ n f w = T w + w ^ (n + 1) * Q w := by
    simpa only [T, coeff, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hq w
  have hqAway (w : ℂ) (hw : w ≠ 0) :
      Q w = (euler κ n f w - T w) / w ^ (n + 1) := by
    rw [he w, add_sub_cancel_left, mul_comm (w ^ (n + 1)),
      mul_div_cancel_right₀ _ (pow_ne_zero _ hw)]
  have hQ : AnalyticOnNhd ℂ Q disk := by
    intro w hw
    by_cases hw0 : w = 0
    · rwa [hw0]
    have hT : AnalyticAt ℂ T w := by
      unfold T
      apply Finset.analyticAt_fun_sum
      intro j _
      fun_prop
    have hpow : AnalyticAt ℂ (fun z : ℂ => z ^ (n + 1)) w := by fun_prop
    apply ((hB w hw).sub hT |>.div hpow (pow_ne_zero _ hw0)).congr
    filter_upwards [eventually_ne_nhds hw0] with z hz
    exact (hqAway z hz).symm
  refine ⟨fun w => w * Q w, fun w hw => analyticAt_id.mul (hQ w hw), zero_mul _, ?_⟩
  intro w hw hw0
  have hwf : DifferentiableAt ℂ f w := (hfA w hw).differentiableAt
  have hzero : coeff n (euler κ n f) = 0 := by rw [coeff_euler (hfA 0 zero_mem_disk)]; simp
  have hT : T w = ∑ j ∈ Finset.range n, coeff j (euler κ n f) * w ^ j := by
    simp only [T, Finset.sum_range_succ, hzero, zero_mul, add_zero]
  have hn (j : ℕ) (hj : j ≤ n) : w ^ j / w ^ n = w⁻¹ ^ (n - j) := by
    conv_lhs => rw [show n = j + (n - j) by omega, pow_add]
    rw [div_mul_eq_div_div, div_self (pow_ne_zero _ hw0), one_div, inv_pow]
  have hP : T w / w ^ n = (negativeSpatial κ n f).eval w⁻¹ := by
    rw [hT, Finset.sum_div, negativeSpatial, eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [eval_monomial, mul_div_assoc, hn j (Finset.mem_range.mp hj).le,
      coeff_euler (hfA 0 zero_mem_disk)]
  rw [spatialDeriv_eq_div hw0 hwf, he w, add_div, hP, pow_succ]
  congr 1
  field_simp
theorem negativeSpatial_natDegree (κ : ℂ) (n : ℕ) (f : ℂ → ℂ) :
    (negativeSpatial κ n f).natDegree ≤ n := by
  unfold negativeSpatial
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (Nat.sub_le _ _)
theorem negativeMonomial_natDegree (κ u : ℂ) (j : ℕ) :
    (FourierProjection.negativeMonomial κ u j).natDegree ≤ j := by
  induction j with
  | zero => simp [FourierProjection.negativeMonomial]
  | succ j ih =>
    unfold FourierProjection.negativeMonomial
    have hs : (FourierProjection.negativeMonomial κ u j - C (2 * κ * u⁻¹ ^ j)).natDegree ≤ j :=
      (natDegree_sub_le _ _).trans (max_le ih (by rw [natDegree_C]; exact Nat.zero_le _))
    exact (natDegree_mul_le_of_le (show (X : Polynomial ℂ).natDegree ≤ 1 by simp) hs).trans (by omega)
theorem negativePolynomial_natDegree (κ u : ℂ) (P : Polynomial ℂ) :
    (FourierProjection.negativePolynomial κ u P).natDegree ≤ P.natDegree := by
  unfold FourierProjection.negativePolynomial
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply (natDegree_C_mul_le _ _).trans
  exact (negativeMonomial_natDegree _ _ _).trans (le_natDegree_of_mem_supp i hi)
open CoefficientProjectionFlow in
theorem extract_cleared_inversePolynomial {r : ℝ} (hr : 0 < r) {n j : ℕ}
    (hj : j ≤ n) (P : Polynomial ℂ) (hP : P.natDegree ≤ n) :
    extract r j (fun w => w ^ n * P.eval w⁻¹) = P.coeff (n - j) := by
  let T (w : ℂ) := ∑ i ∈ Finset.range (n + 1), P.coeff i * w ^ (n - i)
  have hT (w : ℂ) : AnalyticAt ℂ T w := by
    unfold T
    apply Finset.analyticAt_fun_sum
    intro i _
    fun_prop
  have hE : extract r j (fun w => w ^ n * P.eval w⁻¹) = extract r j T := by
    apply extract_congr hr
    intro w hw
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, mem_sphere, dist_self] at hw
      exact hr.ne' hw.symm
    change w ^ n * P.eval w⁻¹ = T w
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hin := Finset.mem_range_succ_iff.mp hi
    have hw' : w ^ n * w⁻¹ ^ i = w ^ (n - i) := by
      conv_lhs => rw [show w ^ n = w ^ (n - i) * w ^ i by rw [← pow_add, Nat.sub_add_cancel hin]]
      rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero i hw0), mul_one]
    rw [mul_left_comm, hw']
  have hDiff : DifferentiableOn ℂ T (closedBall 0 r) :=
    fun w _ => (hT w).differentiableAt.differentiableWithinAt
  rw [hE, extract_eq_coeff hr j (hDiff.mono closure_ball_subset_closedBall).diffContOnCl]
  unfold coeff T
  rw [iteratedDeriv_fun_sum (fun i _ => (show AnalyticAt ℂ (fun w : ℂ => P.coeff i * w ^ (n-i)) 0
    by fun_prop).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single (n - j)]
  · have he : n - (n - j) = j := by omega
    rw [he, if_pos rfl, mul_div_assoc, div_self (Nat.cast_ne_zero.mpr j.factorial_ne_zero), mul_one]
  · intro i hi hne
    have hin := Finset.mem_range_succ_iff.mp hi
    have hji : j ≠ n - i := by omega
    simp [hji]
  · exact fun hmem => (hmem (Finset.mem_range_succ_iff.mpr (Nat.sub_le _ _))).elim
def lowerPart (n : ℕ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, coeff j f * w⁻¹ ^ (n - j)
theorem inversePolynomial_eval_as_modes {n : ℕ} (P : Polynomial ℂ)
    (hdegree : P.natDegree ≤ n) (hzero : P.eval 0 = 0) (x : ℂ) :
    P.eval x = ∑ j ∈ Finset.range n, P.coeff (n - j) * x ^ (n - j) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdegree), Finset.sum_range_succ']
  have h0 : P.coeff 0 = 0 := P.coeff_zero_eq_eval_zero.trans hzero
  simp only [h0, zero_mul, add_zero]
  rw [← Finset.sum_range_reflect (fun i => P.coeff (i + 1) * x ^ (i + 1)) n]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn := Finset.mem_range.mp hj
  rw [show n - 1 - j + 1 = n - j by omega]
theorem continuousOn_negativeMonomial_coeff {a b : ℝ} {src : ℝ → ℂ}
    (hsrc : ContinuousOn src (Icc a b)) (h0 : ∀ t ∈ Icc a b, src t ≠ 0)
    (κ : ℂ) (m j : ℕ) :
    ContinuousOn (fun t => (FourierProjection.negativeMonomial κ (src t) m).coeff j) (Icc a b) := by
  induction m generalizing j with
  | zero =>
    simpa only [FourierProjection.negativeMonomial] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (C κ).coeff j) (Icc a b))
  | succ m ih =>
    cases j with
    | zero => simp [FourierProjection.negativeMonomial, continuousOn_const]
    | succ j =>
      simp only [FourierProjection.negativeMonomial, coeff_X_mul, coeff_sub]
      apply (ih j).sub
      rw [show (fun t => (C (2 * κ * (src t)⁻¹ ^ m) : Polynomial ℂ).coeff j) =
        fun t => if j = 0 then 2 * κ * (src t)⁻¹ ^ m else 0 by ext; simp [coeff_C]]
      split
      · exact continuousOn_const.mul ((hsrc.inv₀ h0).pow _)
      · exact continuousOn_const
theorem continuousOn_negativePolynomial_coeff {a b : ℝ} {src : ℝ → ℂ}
    (hsrc : ContinuousOn src (Icc a b)) (h0 : ∀ t ∈ Icc a b, src t ≠ 0)
    (κ : ℂ) (P : Polynomial ℂ) (j : ℕ) :
    ContinuousOn (fun t => (FourierProjection.negativePolynomial κ (src t) P).coeff j) (Icc a b) := by
  simp only [FourierProjection.negativePolynomial, finsetSum_coeff, coeff_C_mul]
  apply continuousOn_finsetSum
  intro m _
  exact continuousOn_const.mul (continuousOn_negativeMonomial_coeff hsrc h0 κ m j)
end Krzyz.SpatialCoefficientSplit

end
end Source_Krzyz_SpatialCoefficientSplit

-- Source file: Krzyz/ActualCoefficientVariation.lean
section Source_Krzyz_ActualCoefficientVariation

noncomputable section
namespace Krzyz.ActualCoefficientVariation
open Complex Filter Metric Set AtomMotion ContourAtomMotion ContourReflection
open CoefficientProjectionFlow AtomicReflectedEvolution
open scoped Topology ContDiff
theorem site_sub_ne_zero {w : ℂ} (a : ℝ) (hw : w ∈ disk) : site a - w ≠ 0 := by
  intro he
  have h := mem_disk.mp hw
  rw [← sub_eq_zero.mp he, norm_site] at h
  exact (lt_irrefl 1) h
theorem continuous_site : Continuous site := by
  unfold site
  fun_prop
theorem diskFunction_differentiableOn {ι : Type*} [Fintype ι] (p : Shape ι) :
    DifferentiableOn ℂ (diskFunction p) disk := by
  intro w hw
  have hterm (i : ι) : DifferentiableAt ℂ (fun z => (p.2 i : ℂ) * AtomMotion.kernel (p.1 i) z) w := by
    unfold AtomMotion.kernel
    exact (differentiableAt_const _).mul
      (((differentiableAt_const _).add differentiableAt_id).div
        ((differentiableAt_const _).sub differentiableAt_id) (site_sub_ne_zero _ hw))
  have hsum : DifferentiableAt ℂ (exponent p) w := by
    unfold exponent
    exact DifferentiableAt.fun_sum fun i _ => hterm i
  exact ((Complex.differentiableAt_exp.comp w hsum.neg)).differentiableWithinAt
section ParameterContinuity
variable {ι : Type*} {T : Set ℝ} {α β : ℝ → Shape ι}
theorem continuousOn_atomSite (hα : ContinuousOn α T) (i : ι) :
    ContinuousOn (fun q : ℝ × ℂ => site ((α q.1).1 i)) (T ×ˢ disk) := by
  have hq : ContinuousOn (fun q : ℝ × ℂ => α q.1) (T ×ˢ disk) :=
    hα.comp continuous_fst.continuousOn fun _ h => h.1
  exact continuous_site.comp_continuousOn ((continuous_apply i).comp_continuousOn hq.fst)
theorem continuousOn_angle (hα : ContinuousOn α T) (i : ι) :
    ContinuousOn (fun q : ℝ × ℂ => (((α q.1).1 i : ℝ) : ℂ)) (T ×ˢ disk) := by
  have hq : ContinuousOn (fun q : ℝ × ℂ => α q.1) (T ×ˢ disk) :=
    hα.comp continuous_fst.continuousOn fun _ h => h.1
  exact Complex.continuous_ofReal.comp_continuousOn ((continuous_apply i).comp_continuousOn hq.fst)
theorem continuousOn_mass (hα : ContinuousOn α T) (i : ι) :
    ContinuousOn (fun q : ℝ × ℂ => (((α q.1).2 i : ℝ) : ℂ)) (T ×ˢ disk) := by
  have hq : ContinuousOn (fun q : ℝ × ℂ => α q.1) (T ×ˢ disk) :=
    hα.comp continuous_fst.continuousOn fun _ h => h.1
  exact Complex.continuous_ofReal.comp_continuousOn ((continuous_apply i).comp_continuousOn hq.snd)
theorem continuousOn_kernel (hα : ContinuousOn α T) (i : ι) :
    ContinuousOn (fun q : ℝ × ℂ => AtomMotion.kernel ((α q.1).1 i) q.2) (T ×ˢ disk) := by
  have h := continuousOn_atomSite hα i
  unfold AtomMotion.kernel
  exact (h.add continuous_snd.continuousOn).div (h.sub continuous_snd.continuousOn)
    (fun q hq => site_sub_ne_zero _ hq.2)
variable [Fintype ι]
theorem continuousOn_diskFunction (hα : ContinuousOn α T) :
    ContinuousOn (fun q : ℝ × ℂ => diskFunction (α q.1) q.2) (T ×ˢ disk) := by
  have h : ContinuousOn (fun q : ℝ × ℂ => exponent (α q.1) q.2) (T ×ˢ disk) := by
    unfold exponent
    exact continuousOn_finsetSum _ fun i _ =>
      (continuousOn_mass hα i).mul (continuousOn_kernel hα i)
  exact Complex.continuous_exp.comp_continuousOn h.neg
theorem continuousOn_exponentVelocity (hα : ContinuousOn α T) (hβ : ContinuousOn β T) :
    ContinuousOn (fun q : ℝ × ℂ => exponentVelocity (α q.1) (β q.1) q.2) (T ×ˢ disk) := by
  unfold exponentVelocity
  apply continuousOn_finsetSum
  intro i _
  have hz : ContinuousOn (fun q : ℝ × ℂ => q.2) (T ×ˢ disk) := continuous_snd.continuousOn
  have hsite := continuousOn_atomSite hα i
  have hden : ContinuousOn (fun q : ℝ × ℂ => (site ((α q.1).1 i) - q.2) ^ 2) (T ×ˢ disk) :=
    (hsite.sub hz).pow _
  have hnum : ContinuousOn (fun q : ℝ × ℂ =>
      2 * q.2 * site ((α q.1).1 i) * I * ((β q.1).1 i : ℂ)) (T ×ˢ disk) :=
    (((continuousOn_const.mul hz).mul hsite).mul continuousOn_const).mul (continuousOn_angle hβ i)
  exact ((continuousOn_mass hβ i).mul (continuousOn_kernel hα i)).sub
    ((continuousOn_mass hα i).mul (hnum.div hden fun q hq => pow_ne_zero _ (site_sub_ne_zero _ hq.2)))
end ParameterContinuity
set_option maxHeartbeats 2200000 in
theorem hasDerivAt_coeff_paired_motion {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} (G : ∀ k, OnContour (C k)) {n j : ℕ}
    {α : ℝ → Shape ι} {t₀ r : ℝ} {T : Set ℝ}
    (hT : IsOpen T) (ht₀ : t₀ ∈ T) (hα : ContDiffOn ℝ 1 α T)
    (hODE : ∀ t ∈ T, HasDerivAt α (pairedAtomVelocity C G n (α t)) t)
    (hs : Safe C n (α t₀)) (hr : 0 < r) (hr₁ : r < 1)
    (F : κ → ℂ → ℂ)
    (htrace : ∀ k (u : sphere (C k).center (C k).radius), F k u = G k u)
    (hF : ∀ k, DifferentiableOn ℂ (F k) (closedBall (C k).center (C k).radius))
    (hrC : ∀ k, 0 < (C k).radius)
    (h0C : ∀ k, (0 : ℂ) ∉ closedBall (C k).center (C k).radius)
    (hw : ∀ w ∈ sphere (0 : ℂ) r, ∀ k, w ∉ closedBall (C k).center (C k).radius)
    (hwr : ∀ w ∈ sphere (0 : ℂ) r, ∀ k, reflect w ∉ closedBall (C k).center (C k).radius) :
    HasDerivAt (fun t => coeff j (diskFunction (α t)))
      (extract r j (fun w => I * phaseDeriv n (α t₀) w * pairedVelocity C G n (α t₀) w *
        diskFunction (α t₀) w)) t₀ := by
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds ht₀)
  let e := ε / 2
  have he : 0 < e := half_pos hε
  have hclosed : closedBall t₀ e ⊆ T :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεT
  have hdisk : closedBall (0 : ℂ) r ⊆ disk := by
    intro w h
    have hn : ‖w‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using h
    exact mem_disk.mpr (hn.trans_lt hr₁)
  have hsph : sphere (0 : ℂ) r ⊆ disk := sphere_subset_closedBall.trans hdisk
  let f (t : ℝ) := diskFunction (α t)
  let d (t : ℝ) (w : ℂ) := diskFunction (α t) w *
    (-exponentVelocity (α t) (deriv α t) w)
  have hfc : ContinuousOn (Function.uncurry f) (closedBall t₀ e ×ˢ sphere (0 : ℂ) r) :=
    (continuousOn_diskFunction hα.continuousOn).mono (Set.prod_mono hclosed hsph)
  have hdc : ContinuousOn (Function.uncurry d) (closedBall t₀ e ×ˢ sphere (0 : ℂ) r) := by
    have h := (continuousOn_exponentVelocity hα.continuousOn
      (hα.continuousOn_deriv_of_isOpen hT le_rfl)).mono (Set.prod_mono hclosed hsph)
    exact hfc.mul h.neg
  have hdiff (t : ℝ) (ht : t ∈ closedBall t₀ e) (w : ℂ) (hw' : w ∈ sphere 0 r) :
      HasDerivAt (fun s => f s w) (d t w) t := by
    have h := hODE t (hclosed ht)
    simpa only [f, d, h.deriv] using hasDerivAt_diskFunction h (hsph hw')
  have hhol : ∀ᶠ t in 𝓝 t₀, DiffContOnCl ℂ (f t) (ball 0 r) :=
    Filter.Eventually.of_forall fun t =>
      ((diskFunction_differentiableOn (α t)).mono
        (closure_ball_subset_closedBall.trans hdisk)).diffContOnCl
  have hmain := hasDerivAt_coeff_from_circle hr he j hfc hdc hdiff hhol
  have hrel : EqOn (d t₀)
      (fun w => I * phaseDeriv n (α t₀) w * pairedVelocity C G n (α t₀) w *
        diskFunction (α t₀) w) (sphere 0 r) := by
    intro w hw'
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, mem_sphere, dist_self] at hw'
      exact hr.ne' hw'.symm
    exact (hdiff t₀ (mem_closedBall_self he.le) w hw').unique
      (diskFunction_reflected_flow G (hODE t₀ ht₀) hs (hsph hw') hw0 F htrace hF hrC h0C
        (hw w hw') (hwr w hw'))
  rw [extract_congr hr j hrel] at hmain
  exact hmain
theorem hasDerivAt_diskFunction_spatial {ι : Type*} [Fintype ι] (p : Shape ι)
    {w : ℂ} (hw : w ∈ disk) :
    HasDerivAt (diskFunction p)
      (diskFunction p w * -(∑ i, 2 * (p.2 i : ℂ) * site (p.1 i) / (site (p.1 i) - w) ^ 2)) w := by
  have h (i : ι) : HasDerivAt (fun z => (p.2 i : ℂ) * AtomMotion.kernel (p.1 i) z)
      (2 * (p.2 i : ℂ) * site (p.1 i) / (site (p.1 i) - w) ^ 2) w := by
    let a := site (p.1 i)
    have hn : a - w ≠ 0 := site_sub_ne_zero _ hw
    have hk := ((hasDerivAt_id w).const_add a).fun_div ((hasDerivAt_id w).const_sub a) hn
    have h' := hk.const_mul (p.2 i : ℂ)
    convert h' using 1 <;> first | rfl | (dsimp [a, id]; field_simp [hn]; ring)
  exact ((HasDerivAt.fun_sum fun i _ => h i).neg).cexp
theorem phase_response_eq_angular {ι : Type*} [Fintype ι] (p : Shape ι) {n : ℕ}
    (hn : n ≠ 0) {w : ℂ} (hw : w ∈ disk) (hw0 : w ≠ 0) :
    I * phaseDeriv n p w * diskFunction p w =
      -(w ^ n) * SpatialCoefficientSplit.spatialDeriv (I / (2 * (n : ℂ))) n (diskFunction p) w := by
  have hcast : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hsp := hasDerivAt_diskFunction_spatial p hw
  rw [SpatialCoefficientSplit.spatialDeriv_eq_div hw0 hsp.differentiableAt,
    SpatialCoefficientSplit.euler, hsp.deriv, phaseDeriv]
  have hp := pow_ne_zero n hw0
  field_simp [hcast]
  ring
theorem extract_phase_response_eq_angular {ι : Type*} [Fintype ι] (p : Shape ι) {n j : ℕ}
    (hn : n ≠ 0) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (v : ℂ → ℂ) :
    extract r j (fun w => I * phaseDeriv n p w * v w * diskFunction p w) =
      extract r j (fun w => -(w ^ n) * v w *
        SpatialCoefficientSplit.spatialDeriv (I / (2 * (n : ℂ))) n (diskFunction p) w) := by
  apply extract_congr hr
  intro w hw
  have hnw : ‖w‖ = r := by simpa [mem_sphere, dist_zero_right] using hw
  have hw0 : w ≠ 0 := fun h => hr.ne' (by simpa [h] using hnw.symm)
  have hd : w ∈ disk := mem_disk.mpr (hnw.trans_lt hr₁)
  calc
    _ = (I * phaseDeriv n p w * diskFunction p w) * v w := by ring
    _ = _ := by rw [phase_response_eq_angular p hn hd hw0]; ring
def sourcePoint (C : Contour) (θ : ℝ) : sphere C.center C.radius :=
  ⟨circleMap C.center C.radius θ, circleMap_mem_sphere _ C.nonneg _⟩
def sourceWeight {ι : Type*} [Fintype ι] (C : Contour) (G : OnContour C) (n : ℕ) (p : Shape ι)
    (k : ℂ) (θ : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ * (circleMap 0 C.radius θ * I) *
    (G (sourcePoint C θ) / phaseDeriv n p (sourcePoint C θ)) /
      (2 * k * (sourcePoint C θ : ℂ))
open MeasureTheory MeromorphicProjector in
theorem contourVelocity_eq_density {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} (G : ∀ l, OnContour (C l)) {n : ℕ} {p : Shape ι}
    (hs : Safe C n p) {k w : ℂ} (hk : k ≠ 0)
    (hw : ∀ l (z : sphere (C l).center (C l).radius), w ≠ (z : ℂ)) :
    contourVelocity C G n p w =
      ∑ l, ∫ θ in Icc 0 (2 * Real.pi),
        sourceWeight (C l) (G l) n p k θ * ContourProjector.kernel k w (sourcePoint (C l) θ) := by
  rw [contourVelocity_eq_integral_of_away G hs hw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [circleIntegral_def_Icc, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ _
  let u := sourcePoint (C l) θ
  have hu := (hs l u).1
  have he : ContourAtomMotion.kernel w u = ContourProjector.kernel k w u / (2 * k * (u : ℂ)) := by
    rw [differentialKernel_eq hk hu (hw l u)]
    simp only [ContourAtomMotion.kernel, differentialKernel, one_div]
  change (2 * (Real.pi : ℂ) * I)⁻¹ *
      (deriv (circleMap (C l).center (C l).radius) θ •
        (ContourAtomMotion.kernel w u * extend (C l) (G l) u / phaseDeriv n p u)) =
    sourceWeight (C l) (G l) n p k θ * ContourProjector.kernel k w u
  rw [deriv_circleMap, smul_eq_mul, he, extend_apply _ _ u.prop]
  unfold sourceWeight
  change _ = (2 * (Real.pi : ℂ) * I)⁻¹ * (circleMap 0 (C l).radius θ * I) *
    (G l u / phaseDeriv n p u) / (2 * k * (u : ℂ)) * ContourProjector.kernel k w u
  ring
open scoped ComplexConjugate in
theorem conj_cotangent_reflect {w u k : ℂ} (hw : w ≠ 0) (hu : u ≠ 0)
    (hne : reflect w ≠ u) (hk : conj k = -k) :
    conj (ContourProjector.kernel k (reflect w) u) =
      ContourProjector.kernel k w (reflect u) := by
  have hu' : conj u ≠ 0 := by simpa using hu
  have hwu : w * conj u - 1 ≠ 0 := by
    intro h
    apply hne
    have he : w * conj u = 1 := sub_eq_zero.mp h
    have he' : conj w * u = 1 := by
      simpa only [map_mul, Complex.conj_conj, map_one] using congrArg (conj : ℂ → ℂ) he
    exact inv_eq_of_mul_eq_one_right he'
  have h1 : w⁻¹ + conj u = (1 + w * conj u) / w := by field_simp
  have h2 : w⁻¹ - conj u = -(w * conj u - 1) / w := by field_simp; ring
  have h3 : w + (conj u)⁻¹ = (w * conj u + 1) / conj u := by field_simp
  have h4 : w - (conj u)⁻¹ = (w * conj u - 1) / conj u := by field_simp
  simp only [ContourProjector.kernel, reflect, map_div₀, map_mul, map_add, map_sub, map_inv₀,
    Complex.conj_conj, hk, h1, h2, h3, h4]
  field_simp [hwu]
  ring
open MeasureTheory in
open scoped ComplexConjugate in
theorem pairedVelocity_eq_density {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} (G : ∀ l, OnContour (C l)) {n : ℕ} {p : Shape ι}
    (hs : Safe C n p) {k w : ℂ} (hk : k ≠ 0) (hkc : conj k = -k) (hw0 : w ≠ 0)
    (hw : ∀ l (z : sphere (C l).center (C l).radius), w ≠ (z : ℂ))
    (hwr : ∀ l (z : sphere (C l).center (C l).radius), reflect w ≠ (z : ℂ)) :
    pairedVelocity C G n p w =
      ∑ l, ((∫ θ in Icc 0 (2 * Real.pi),
        sourceWeight (C l) (G l) n p k θ * ContourProjector.kernel k w (sourcePoint (C l) θ)) +
        ∫ θ in Icc 0 (2 * Real.pi), conj (sourceWeight (C l) (G l) n p k θ) *
          ContourProjector.kernel k w (reflect (sourcePoint (C l) θ))) := by
  unfold pairedVelocity paired
  rw [contourVelocity_eq_density G hs hk hw, contourVelocity_eq_density G hs hk hwr, map_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [add_right_inj, ← integral_conj]
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ _
  change conj (sourceWeight (C l) (G l) n p k θ *
    ContourProjector.kernel k (reflect w) (sourcePoint (C l) θ)) = _
  rw [map_mul, conj_cotangent_reflect hw0 (hs l (sourcePoint (C l) θ)).1
    (hwr l (sourcePoint (C l) θ)) hkc]
theorem continuous_sourcePoint (C : Contour) : Continuous (sourcePoint C) :=
  (continuous_circleMap _ _).subtype_mk _
theorem continuous_sourceWeight {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} (G : ∀ l, OnContour (C l)) {n : ℕ} {p : Shape ι}
    (hs : Safe C n p) {k : ℂ} (hk : k ≠ 0) (l : σ) :
    Continuous (sourceWeight (C l) (G l) n p k) := by
  have hU : Continuous (fun θ : ℝ => (sourcePoint (C l) θ : ℂ)) := continuous_circleMap _ _
  have hG : Continuous (fun θ => G l (sourcePoint (C l) θ)) :=
    (G l).continuous.comp (continuous_sourcePoint _)
  have hd : Continuous (fun θ => phaseDeriv n p (sourcePoint (C l) θ)) := by
    unfold phaseDeriv
    apply continuous_const.add
    apply (hU.div_const _).mul
    apply continuous_finsetSum
    intro i _
    exact continuous_const.div ((continuous_const.sub hU).pow 2) fun θ =>
      pow_ne_zero _ (sub_ne_zero.mpr ((hs l (sourcePoint (C l) θ)).2.1 i))
  have hT : Continuous (fun θ => circleMap (0 : ℂ) (C l).radius θ * I) :=
    (continuous_circleMap _ _).mul continuous_const
  unfold sourceWeight
  exact ((continuous_const.mul hT).mul (hG.div hd (fun θ => (hs l (sourcePoint (C l) θ)).2.2))).div
    (continuous_const.mul hU) (fun θ => mul_ne_zero (mul_ne_zero (by norm_num) hk)
      ((hs l (sourcePoint (C l) θ)).1))
open MeasureTheory in
theorem extract_finsetSum {σ : Type*} (S : Finset σ) {r : ℝ} (hr : 0 < r) (j : ℕ)
    (F : σ → ℂ → ℂ) (hF : ∀ i ∈ S, ContinuousOn (F i) (sphere 0 r)) :
    extract r j (fun w => ∑ i ∈ S, F i w) = ∑ i ∈ S, extract r j (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [extract, circleIntegral]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hhead := hF i (Finset.mem_insert_self i S)
    have htail : ∀ k ∈ S, ContinuousOn (F k) (sphere 0 r) :=
      fun k hk => hF k (Finset.mem_insert_of_mem hk)
    rw [extract_add hr j hhead (continuousOn_finsetSum _ htail), ih htail]
open MeasureTheory FourierProjection in
theorem extract_finite_density_center {σ : Type*} (S : Finset σ) {r a b : ℝ}
    (hr : 0 < r) (n : ℕ) (k : ℂ) (src ρ : σ → ℝ → ℂ)
    (hsrc : ∀ l ∈ S, ContinuousOn (src l) (Icc a b))
    (hρ : ∀ l ∈ S, ContinuousOn (ρ l) (Icc a b))
    (hout : ∀ l ∈ S, ∀ θ ∈ Icc a b, r < ‖src l θ‖)
    (P : Polynomial ℂ) (hP : P.eval 0 = 0) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (closedBall 0 r)) (hg0 : g 0 = 0) :
    extract r n (fun z => -(z ^ n) *
        (∑ l ∈ S, ∫ θ in Icc a b, ρ l θ * ContourProjector.kernel k z (src l θ)) *
          (P.eval z⁻¹ + g z)) =
      (2 * k) * ∑ l ∈ S, ∫ θ in Icc a b, ρ l θ * P.eval (src l θ)⁻¹ := by
  let K := Icc a b ×ˢ sphere (0 : ℂ) r
  let H (l : σ) (θ : ℝ) (z : ℂ) := -ρ l θ *
    (z ^ n * (ContourProjector.kernel k z (src l θ) * (P.eval z⁻¹ + g z)))
  have hz0 (z : ℂ) (hz : z ∈ sphere 0 r) : z ≠ 0 := by
    intro he
    rw [he, mem_sphere, dist_self] at hz
    exact hr.ne' hz.symm
  have hH (l : σ) (hl : l ∈ S) : ContinuousOn (Function.uncurry (H l)) K := by
    have hZ : ContinuousOn (fun p : ℝ × ℂ => p.2) K := continuous_snd.continuousOn
    have hR : ContinuousOn (fun p : ℝ × ℂ => ρ l p.1) K :=
      (hρ l hl).comp continuous_fst.continuousOn fun _ hp => hp.1
    have hU : ContinuousOn (fun p : ℝ × ℂ => src l p.1) K :=
      (hsrc l hl).comp continuous_fst.continuousOn fun _ hp => hp.1
    have hG : ContinuousOn (fun p : ℝ × ℂ => g p.2) K :=
      hg.continuousOn.comp hZ fun _ hp => sphere_subset_closedBall hp.2
    have hP' : ContinuousOn (fun p : ℝ × ℂ => P.eval p.2⁻¹) K :=
      P.continuous.comp_continuousOn (hZ.inv₀ fun p hp => hz0 p.2 hp.2)
    have hker : ContinuousOn (fun p : ℝ × ℂ =>
        ContourProjector.kernel k p.2 (src l p.1)) K := by
      unfold ContourProjector.kernel
      refine (continuousOn_const.mul (hZ.add hU)).div (hZ.sub hU) ?_
      intro p hp
      apply sub_ne_zero.mpr
      intro he
      have hh : ‖p.2‖ = r := by simpa [mem_sphere, dist_zero_right] using hp.2
      have hu := hout l hl p.1 hp.1
      rw [← he, hh] at hu
      exact (lt_irrefl _) hu
    exact hR.neg.mul ((hZ.pow n).mul (hker.mul (hP'.add hG)))
  have hEq : EqOn (fun z => -(z ^ n) *
        (∑ l ∈ S, ∫ θ in Icc a b, ρ l θ * ContourProjector.kernel k z (src l θ)) *
          (P.eval z⁻¹ + g z))
      (fun z => ∫ θ in Icc a b, ∑ l ∈ S, H l θ z) (sphere 0 r) := by
    intro z hz
    have hI (l : σ) (hl : l ∈ S) : IntegrableOn (fun θ => H l θ z) (Icc a b) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      exact (hH l hl).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hθ => ⟨hθ, hz⟩)
    change -(z ^ n) * (∑ l ∈ S, ∫ θ in Icc a b,
      ρ l θ * ContourProjector.kernel k z (src l θ)) * (P.eval z⁻¹ + g z) =
      ∫ θ in Icc a b, ∑ l ∈ S, H l θ z
    rw [integral_finsetSum S hI, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    have he (θ : ℝ) : H l θ z = -(z ^ n) *
        (ρ l θ * ContourProjector.kernel k z (src l θ)) * (P.eval z⁻¹ + g z) := by
      dsimp [H]
      ring
    simp only [he, integral_mul_const, integral_const_mul]
  have hsum : ContinuousOn (Function.uncurry (fun θ z => ∑ l ∈ S, H l θ z)) K :=
    continuousOn_finsetSum _ hH
  rw [extract_congr hr n hEq, extract_setIntegral hr n hsum]
  have houtInt (l : σ) (hl : l ∈ S) : IntegrableOn (fun θ => ρ l θ * P.eval (src l θ)⁻¹) (Icc a b) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact (hρ l hl).mul (P.continuous.comp_continuousOn ((hsrc l hl).inv₀ fun θ hθ =>
      norm_pos_iff.mp (hr.trans (hout l hl θ hθ))))
  rw [← integral_finsetSum S houtInt, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ hθ
  have hθC (l : σ) (hl : l ∈ S) : ContinuousOn (H l θ) (sphere 0 r) :=
    (hH l hl).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨hθ, hz⟩)
  change extract r n (fun z => ∑ l ∈ S, H l θ z) =
    (2 * k) * ∑ l ∈ S, ρ l θ * P.eval (src l θ)⁻¹
  rw [extract_finsetSum S hr n (fun l z => H l θ z) hθC, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  change extract r n (fun z => -ρ l θ *
      (z ^ n * (ContourProjector.kernel k z (src l θ) * (P.eval z⁻¹ + g z)))) = _
  rw [extract_const_mul, extract_kernel_split hr (hout l hl θ hθ) n n le_rfl P hP hg hg0, if_pos rfl]
  ring
open MeasureTheory SpatialCoefficientSplit in
open scoped ComplexConjugate in
theorem extract_paired_center_eq_sources {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} (G : ∀ l, OnContour (C l)) {n : ℕ} (hn : n ≠ 0) {p : Shape ι}
    (hs : Safe C n p) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hwa : ∀ w ∈ sphere (0 : ℂ) r, ∀ l (z : sphere (C l).center (C l).radius), w ≠ (z : ℂ))
    (hwr : ∀ w ∈ sphere (0 : ℂ) r, ∀ l (z : sphere (C l).center (C l).radius),
      reflect w ≠ (z : ℂ))
    (hout : ∀ l θ, θ ∈ Icc 0 (2 * Real.pi) →
      r < ‖(sourcePoint (C l) θ : ℂ)‖ ∧ r < ‖reflect (sourcePoint (C l) θ)‖) :
    let k := I / (2 * (n : ℂ))
    let P := negativeSpatial k n (diskFunction p)
    extract r n (fun w => I * phaseDeriv n p w * pairedVelocity C G n p w * diskFunction p w) =
      (2 * k) * ∑ l,
        ((∫ θ in Icc 0 (2 * Real.pi),
          sourceWeight (C l) (G l) n p k θ * P.eval (sourcePoint (C l) θ : ℂ)⁻¹) +
        ∫ θ in Icc 0 (2 * Real.pi), conj (sourceWeight (C l) (G l) n p k θ) *
          P.eval (reflect (sourcePoint (C l) θ))⁻¹) := by
  let k := I / (2 * (n : ℂ))
  let P := negativeSpatial k n (diskFunction p)
  let src : σ ⊕ σ → ℝ → ℂ :=
    Sum.elim (fun l θ => (sourcePoint (C l) θ : ℂ))
      (fun l θ => reflect (sourcePoint (C l) θ))
  let ρ : σ ⊕ σ → ℝ → ℂ :=
    Sum.elim (fun l => sourceWeight (C l) (G l) n p k)
      (fun l θ => conj (sourceWeight (C l) (G l) n p k θ))
  have hk : k ≠ 0 := div_ne_zero I_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hn))
  have hkc : conj k = -k := by simp [k, map_div₀, map_ofNat, neg_div]
  obtain ⟨g, hg, hg0, hsplit⟩ := spatial_split (κ := k) (n := n) (diskFunction_differentiableOn p)
  have hsrc : ∀ l : σ ⊕ σ, ContinuousOn (src l) (Icc 0 (2 * Real.pi)) := by
    intro l
    cases l with
    | inl l => exact (continuous_circleMap _ _).continuousOn
    | inr l =>
      have hU : Continuous (fun θ => (sourcePoint (C l) θ : ℂ)) := continuous_circleMap _ _
      exact ((continuous_star.comp hU).inv₀
        (fun θ => by simpa using (hs l (sourcePoint (C l) θ)).1)).continuousOn
  have hρ : ∀ l : σ ⊕ σ, ContinuousOn (ρ l) (Icc 0 (2 * Real.pi)) := by
    intro l
    cases l with
    | inl l => exact (continuous_sourceWeight G hs hk l).continuousOn
    | inr l => exact (continuous_star.comp (continuous_sourceWeight G hs hk l)).continuousOn
  have hout' : ∀ l : σ ⊕ σ, ∀ θ ∈ Icc 0 (2 * Real.pi), r < ‖src l θ‖ := by
    intro l θ hθ
    cases l with
    | inl l => exact (hout l θ hθ).1
    | inr l => exact (hout l θ hθ).2
  have hdisk : closedBall (0 : ℂ) r ⊆ disk := by
    intro w hw
    have hh : ‖w‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hw
    exact mem_disk.mpr (hh.trans_lt hr₁)
  have heq : EqOn (fun w => -(w ^ n) * pairedVelocity C G n p w *
      spatialDeriv k n (diskFunction p) w)
      (fun w => -(w ^ n) *
        (∑ l, ∫ θ in Icc 0 (2 * Real.pi), ρ l θ * ContourProjector.kernel k w (src l θ)) *
          (P.eval w⁻¹ + g w)) (sphere 0 r) := by
    intro w hw
    have hwNorm : ‖w‖ = r := by simpa [mem_sphere, dist_zero_right] using hw
    have hw0 : w ≠ 0 := fun e => hr.ne' (by simpa [e] using hwNorm.symm)
    have haway (l : σ) (z : sphere (C l).center (C l).radius) : w ≠ (z : ℂ) := hwa w hw l z
    dsimp only
    rw [hsplit w (hdisk (sphere_subset_closedBall hw)) hw0,
      pairedVelocity_eq_density G hs hk hkc hw0 haway (hwr w hw)]
    simp only [Fintype.sum_sum_type, src, ρ, P, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  change extract r n _ = (2 * k) * _
  rw [extract_phase_response_eq_angular p hn hr hr₁, extract_congr hr n heq]
  have h := extract_finite_density_center Finset.univ hr n k src ρ
    (fun l _ => hsrc l) (fun l _ => hρ l) (fun l _ => hout' l) P
    (negativeSpatial_eval_zero _ _ _) (hg.differentiableOn.mono hdisk) hg0
  simpa only [Fintype.sum_sum_type, src, ρ, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib] using h
open MeasureTheory SpatialCoefficientSplit in
open scoped ComplexConjugate in
theorem hasDerivAt_objective_paired_motion {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} (G : ∀ k, OnContour (C k)) {n : ℕ} (hn : n ≠ 0)
    {α : ℝ → Shape ι} {t₀ r : ℝ} {T : Set ℝ}
    (hT : IsOpen T) (ht₀ : t₀ ∈ T) (hα : ContDiffOn ℝ 1 α T)
    (hODE : ∀ t ∈ T, HasDerivAt α (pairedAtomVelocity C G n (α t)) t)
    (hs : Safe C n (α t₀)) (hr : 0 < r) (hr₁ : r < 1)
    (F : σ → ℂ → ℂ)
    (htrace : ∀ k (u : sphere (C k).center (C k).radius), F k u = G k u)
    (hF : ∀ k, DifferentiableOn ℂ (F k) (closedBall (C k).center (C k).radius))
    (hrC : ∀ k, 0 < (C k).radius)
    (h0C : ∀ k, (0 : ℂ) ∉ closedBall (C k).center (C k).radius)
    (hw : ∀ w ∈ sphere (0 : ℂ) r, ∀ k, w ∉ closedBall (C k).center (C k).radius)
    (hwr : ∀ w ∈ sphere (0 : ℂ) r, ∀ k, reflect w ∉ closedBall (C k).center (C k).radius)
    (hout : ∀ l θ, θ ∈ Icc 0 (2 * Real.pi) →
      r < ‖(sourcePoint (C l) θ : ℂ)‖ ∧ r < ‖reflect (sourcePoint (C l) θ)‖) :
    let k := I / (2 * (n : ℂ))
    let P := negativeSpatial k n (diskFunction (α t₀))
    HasDerivAt (fun t => (coeff n (diskFunction (α t))).re)
      (((2 * k) * ∑ l,
        ((∫ θ in Icc 0 (2 * Real.pi),
          sourceWeight (C l) (G l) n (α t₀) k θ * P.eval (sourcePoint (C l) θ : ℂ)⁻¹) +
        ∫ θ in Icc 0 (2 * Real.pi), conj (sourceWeight (C l) (G l) n (α t₀) k θ) *
          P.eval (reflect (sourcePoint (C l) θ))⁻¹)).re) t₀ := by
  have h := hasDerivAt_coeff_paired_motion (j := n) G hT ht₀ hα hODE hs hr hr₁
    F htrace hF hrC h0C hw hwr
  have ha (w : ℂ) (hw' : w ∈ sphere 0 r) (l : σ) (z : sphere (C l).center (C l).radius) :
      w ≠ (z : ℂ) := fun he => hw w hw' l (he.symm ▸ sphere_subset_closedBall z.prop)
  have har (w : ℂ) (hw' : w ∈ sphere 0 r) (l : σ) (z : sphere (C l).center (C l).radius) :
      reflect w ≠ (z : ℂ) := fun he => hwr w hw' l (he.symm ▸ sphere_subset_closedBall z.prop)
  rw [extract_paired_center_eq_sources G hn hs hr hr₁ ha har hout] at h
  exact hasDerivAt_realPart h
end Krzyz.ActualCoefficientVariation

end
end Source_Krzyz_ActualCoefficientVariation

-- Source file: Krzyz/RamifiedJets.lean
section Source_Krzyz_RamifiedJets

noncomputable section
namespace Krzyz
namespace RamifiedJets
open scoped ComplexConjugate
def phaseDeriv (m : ℕ) (F : LaurentSeries ℂ) : LaurentSeries ℂ :=
  HahnSeries.single (-(m : ℤ)) 1 * LaurentSeries.derivative ℂ F
def residue (F : LaurentSeries ℂ) : ℂ := F.coeff (-1)
theorem coeff_phaseDeriv (m : ℕ) (F : LaurentSeries ℂ) (i : ℤ) :
    (phaseDeriv m F).coeff i =
      ((i + ((m : ℤ) + 1) : ℤ) : ℂ) * F.coeff (i + ((m : ℤ) + 1)) := by
  simp only [phaseDeriv, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add,
    LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul, add_assoc]
theorem iterated_coeff_zero_iff (m L : ℕ) (F : LaurentSeries ℂ) (i : ℤ)
    (hi : 0 < i + ((m : ℤ) + 1)) :
    ((phaseDeriv m)^[L] F).coeff i = 0 ↔
      F.coeff (i + (L : ℤ) * ((m : ℤ) + 1)) = 0 := by
  induction L generalizing i with
  | zero => simp
  | succ L ih =>
    rw [Function.iterate_succ_apply', coeff_phaseDeriv]
    have hne : ((i + ((m : ℤ) + 1) : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
    rw [mul_eq_zero, or_iff_right hne, ih _ (by omega)]
    rw [show i + ((m : ℤ) + 1) + (L : ℤ) * ((m : ℤ) + 1) =
        i + ((L + 1 : ℕ) : ℤ) * ((m : ℤ) + 1) by push_cast; ring]
theorem block_coeff_zero {m q r : ℕ} {F : LaurentSeries ℂ}
    (tests : ∀ j : ℕ, j < m →
      residue (HahnSeries.single (j : ℤ) 1 * (phaseDeriv m)^[q + 1] F) = 0)
    (hrpos : 0 < r) (hr : r ≤ m) : F.coeff ((q * (m + 1) + r : ℕ) : ℤ) = 0 := by
  have hj : (m - r : ℕ) < m := by omega
  have h := tests (m - r) hj
  simp only [residue, HahnSeries.coeff_single_mul, one_mul] at h
  have hx : 0 < (-1 : ℤ) - ((m - r : ℕ) : ℤ) + ((m : ℤ) + 1) := by omega
  have found := (iterated_coeff_zero_iff m (q + 1) F _ hx).mp h
  have he : (-1 : ℤ) - ((m - r : ℕ) : ℤ) + ((q + 1 : ℕ) : ℤ) * ((m : ℤ) + 1) =
      ((q * (m + 1) + r : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hr]
    ring
  rwa [he] at found
theorem local_rotation {m : ℕ} {F : LaurentSeries ℂ} {f : ℂ → ℂ} {r : ℝ}
    (expansion : ∀ z : ℂ, ‖z‖ < r → HasSum (fun k : ℕ => F.coeff k * z ^ k) (f z))
    (vanishing : ∀ k : ℕ, ¬ (m + 1) ∣ k → F.coeff (k : ℤ) = 0)
    {ω : ℂ} (hω : ω ^ (m + 1) = 1) (hunit : ‖ω‖ = 1) {z : ℂ} (hz : ‖z‖ < r) :
    f (ω * z) = f z := by
  have heq (k : ℕ) : F.coeff (k : ℤ) * (ω * z) ^ k = F.coeff (k : ℤ) * z ^ k := by
    by_cases hk : (m + 1) ∣ k
    · obtain ⟨b, rfl⟩ := hk
      rw [mul_pow, pow_mul ω, hω, one_pow, one_mul]
    · simp [vanishing k hk]
  have hrot := expansion (ω * z) (by simpa [norm_mul, hunit] using hz)
  simp_rw [heq] at hrot
  exact hrot.unique (expansion z hz)
end RamifiedJets
end Krzyz

end
end Source_Krzyz_RamifiedJets

-- Source file: Krzyz/FixedContour.lean
section Source_Krzyz_FixedContour

noncomputable section
namespace Krzyz
namespace FixedContour
open Complex Metric
open scoped Real
def formalTaylor (H : ℂ → ℂ) (c : ℂ) : LaurentSeries ℂ :=
  HahnSeries.ofPowerSeries ℤ ℂ
    (PowerSeries.mk fun k => iteratedDeriv k H c / (k.factorial : ℂ))
end FixedContour
end Krzyz

end
end Source_Krzyz_FixedContour

-- Source file: Krzyz/PhysicalObjectiveResidue.lean
section Source_Krzyz_PhysicalObjectiveResidue

noncomputable section
namespace Krzyz.PhysicalObjectiveResidue
open Complex Metric Set MeasureTheory AtomMotion ContourAtomMotion ContourReflection
open ActualCoefficientVariation SpatialCoefficientSplit
open scoped ComplexConjugate ContDiff
theorem source_integral_eq_circle {ι : Type*} [Fintype ι] (c : Contour)
    (G : OnContour c) (n : ℕ) (p : Shape ι) {k : ℂ} (hk : k ≠ 0)
    (F H : ℂ → ℂ) (hf : ∀ u : sphere c.center c.radius, F u = G u) :
    (2 * k) * (∫ θ in Icc 0 (2 * Real.pi), sourceWeight c G n p k θ *
      H (sourcePoint c θ)) =
    (2 * (Real.pi : ℂ) * I)⁻¹ *
      (∮ u in C(c.center, c.radius), (F u / phaseDeriv n p u) * H u / u) := by
  rw [← integral_const_mul, circleIntegral_def_Icc, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ _
  let u := sourcePoint c θ
  dsimp only
  rw [deriv_circleMap, smul_eq_mul]
  change (2 * k) * (((2 * (Real.pi : ℂ) * I)⁻¹ * (circleMap 0 c.radius θ * I) *
    (G u / phaseDeriv n p u) / (2 * k * (u : ℂ))) * H u) =
    (2 * (Real.pi : ℂ) * I)⁻¹ * ((circleMap 0 c.radius θ * I) *
      ((F u / phaseDeriv n p u) * H u / (u : ℂ)))
  rw [hf u]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp [hk]
def response (c : Contour) (F d H : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ *
    (∮ u in C(c.center, c.radius), (F u / d u) * H u / u)
theorem real_paired_source_eq_response {ι : Type*} [Fintype ι] (c : Contour)
    (G : OnContour c) (n : ℕ) (p : Shape ι) {k : ℂ} (hk : k ≠ 0)
    (hkc : conj k = -k) (F H : ℂ → ℂ)
    (hf : ∀ u : sphere c.center c.radius, F u = G u) :
    ((2 * k) * ((∫ θ in Icc 0 (2 * Real.pi),
      sourceWeight c G n p k θ * H (sourcePoint c θ)) +
      ∫ θ in Icc 0 (2 * Real.pi), conj (sourceWeight c G n p k θ) *
        H (reflect (sourcePoint c θ)))).re =
    (response c F (phaseDeriv n p) H -
      response c F (phaseDeriv n p) (fun u => conj (H (reflect u)))).re := by
  let Hs := fun u => conj (H (reflect u))
  let J := ∫ θ in Icc 0 (2 * Real.pi), sourceWeight c G n p k θ * Hs (sourcePoint c θ)
  have hj : (∫ θ in Icc 0 (2 * Real.pi), conj (sourceWeight c G n p k θ) *
      H (reflect (sourcePoint c θ))) = conj J := by
    dsimp only [J]
    rw [← integral_conj]
    apply setIntegral_congr_fun measurableSet_Icc
    intro θ _
    simp [Hs]
  have hscalar : (2 * k) * conj J = -conj ((2 * k) * J) := by
    simp only [map_mul, map_ofNat, hkc]
    ring
  rw [hj, mul_add, hscalar]
  change (_ + -conj ((2 * k) *
    (∫ θ in Icc 0 (2 * Real.pi), sourceWeight c G n p k θ * Hs (sourcePoint c θ)))).re = _
  rw [source_integral_eq_circle c G n p hk F H hf, source_integral_eq_circle c G n p hk F Hs hf]
  simp only [response, Hs, Complex.add_re, Complex.neg_re, Complex.conj_re,
    sub_eq_add_neg]
theorem hasDerivAt_objective_response {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} (G : ∀ i, OnContour (C i)) {n : ℕ} (hn : n ≠ 0)
    {α : ℝ → Shape ι} {t r : ℝ} {T : Set ℝ}
    (hT : IsOpen T) (ht : t ∈ T) (hα : ContDiffOn ℝ 1 α T)
    (hODE : ∀ t ∈ T, HasDerivAt α (pairedAtomVelocity C G n (α t)) t)
    (hs : Safe C n (α t)) (hr : 0 < r) (hr₁ : r < 1)
    (F : σ → ℂ → ℂ) (htrace : ∀ i (u : sphere (C i).center (C i).radius), F i u = G i u)
    (hF : ∀ i, DifferentiableOn ℂ (F i) (closedBall (C i).center (C i).radius))
    (hrC : ∀ i, 0 < (C i).radius)
    (h0C : ∀ i, (0 : ℂ) ∉ closedBall (C i).center (C i).radius)
    (hw : ∀ w ∈ sphere (0 : ℂ) r, ∀ i, w ∉ closedBall (C i).center (C i).radius)
    (hwr : ∀ w ∈ sphere (0 : ℂ) r, ∀ i, reflect w ∉ closedBall (C i).center (C i).radius)
    (hout : ∀ i θ, θ ∈ Icc 0 (2 * Real.pi) →
      r < ‖(sourcePoint (C i) θ : ℂ)‖ ∧ r < ‖reflect (sourcePoint (C i) θ)‖) :
    let P := negativeSpatial (I / (2 * (n : ℂ))) n (diskFunction (α t))
    let H := fun u : ℂ => P.eval u⁻¹
    HasDerivAt (fun t' => (coeff n (diskFunction (α t'))).re)
      (∑ i, (response (C i) (F i) (phaseDeriv n (α t)) H -
        response (C i) (F i) (phaseDeriv n (α t)) (fun u => conj (H (reflect u)))).re) t := by
  let k := I / (2 * (n : ℂ))
  have hk : k ≠ 0 := div_ne_zero I_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hn))
  have hkc : conj k = -k := by simp [k, map_div₀, map_ofNat, neg_div]
  have h := hasDerivAt_objective_paired_motion G hn hT ht hα hODE hs hr hr₁ F
    htrace hF hrC h0C hw hwr hout
  dsimp only at h ⊢
  rw [Finset.mul_sum, Complex.re_sum] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  exact (real_paired_source_eq_response (C i) (G i) n (α t) hk hkc (F i)
    (fun u => (negativeSpatial k n (diskFunction (α t))).eval u⁻¹) (htrace i)).symm
end Krzyz.PhysicalObjectiveResidue

end
end Source_Krzyz_PhysicalObjectiveResidue

-- Source file: Krzyz/FixedTraceJets.lean
section Source_Krzyz_FixedTraceJets

noncomputable section
namespace Krzyz.FixedTraceJets
open Complex Metric AtomMotion ContourAtomMotion
open scoped ContDiff
theorem iteratedDeriv_linear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {Q : ℝ → E} {t : ℝ} (j : ℕ) (h : ContDiffAt ℝ j Q t) :
    iteratedDeriv j (fun x => L (Q x)) t = L (iteratedDeriv j Q t) := by
  change iteratedDeriv j (L ∘ Q) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left h le_rfl]
  rfl
def projectTrace (c : Contour) (w : ℂ) : OnContour c →L[ℝ] ℂ :=
  ((2 * (Real.pi:ℂ) * I)⁻¹) •
    ((integrate c).comp (ContinuousLinearMap.mul ℝ (OnContour c) (kernelMap c w)))
theorem projectTrace_eq_project {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} {n : ℕ} {p : Shape ι} (h : Safe C n p) (k : κ)
    (w : ℂ) (hw : ∀ z : sphere (C k).center (C k).radius, w ≠ (z:ℂ)) (Q : OnContour (C k)) :
    projectTrace (C k) w Q =
      MeromorphicProjector.project (C k).center (C k).radius (extend (C k) Q) w := by
  change (2 * (Real.pi:ℂ) * I)⁻¹ * integrate (C k) (kernelMap (C k) w * Q) = _
  unfold MeromorphicProjector.project
  rw [integrate_eq_circleIntegral, div_eq_inv_mul]
  congr 1
  apply circleIntegral.integral_congr (C k).nonneg
  intro z hz
  simp only [extend_apply _ _ hz, ContinuousMap.mul_apply, kernelMap_apply h k hw ⟨z,hz⟩,
    ContourAtomMotion.kernel, MeromorphicProjector.differentialKernel, one_div]
theorem contDiff_inverse {c : Contour} {D : OnContour c} (h : IsUnit D) :
    ContDiffAt ℝ ∞ Ring.inverse D := by
  obtain ⟨e,rfl⟩ := h
  exact contDiffAt_ringInverse ℝ e
theorem smooth_density {ι κ : Type*} [Fintype ι] [Fintype κ] {C : κ → Contour}
    {α : ℝ → Shape ι} {n : ℕ} {t : ℝ} (h : Safe C n (α t)) (k : κ)
    {F : ℝ → OnContour (C k)} (hF : ContDiffAt ℝ ∞ F t) (hα : ContDiffAt ℝ ∞ α t) :
    ContDiffAt ℝ ∞ (fun x => F x * Ring.inverse (phaseMap (C k) n (α x))) t := by
  have hi : ContDiffAt ℝ ∞ (Ring.inverse : OnContour (C k) → OnContour (C k))
      (phaseMap (C k) n (α t)) := contDiff_inverse (phaseMap_isUnit_of_safe h k)
  have hp : ContDiffAt ℝ ∞ (fun x : ℝ => phaseMap (C k) n (α x)) t :=
    (phaseMap_smooth_of_safe h k).comp t hα
  have hq : ContDiffAt ℝ ∞
      ((Ring.inverse : OnContour (C k) → OnContour (C k)) ∘
        (fun x : ℝ => phaseMap (C k) n (α x))) t :=
    ContDiffAt.comp (g := (Ring.inverse : OnContour (C k) → OnContour (C k)))
      (f := fun x : ℝ => phaseMap (C k) n (α x)) t hi hp
  exact hF.mul hq
theorem project_quotient_derivative {ι κ : Type*} [Fintype ι] [Fintype κ] {C : κ → Contour}
    {α : ℝ → Shape ι} {n : ℕ} {t : ℝ} (h : Safe C n (α t)) (k : κ) (w : ℂ)
    {F : ℝ → OnContour (C k)} (hF : ContDiffAt ℝ ∞ F t) (hα : ContDiffAt ℝ ∞ α t) (j : ℕ) :
    iteratedDeriv j (fun x => projectTrace (C k) w
      (F x * Ring.inverse (phaseMap (C k) n (α x)))) t =
      projectTrace (C k) w
        (iteratedDeriv j (fun x => F x * Ring.inverse (phaseMap (C k) n (α x))) t) :=
  iteratedDeriv_linear _ j
    ((smooth_density h k hF hα).of_le (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤)))
theorem density_jet_evaluation {ι κ : Type*} [Fintype ι] [Fintype κ] {C : κ → Contour}
    {α : ℝ → Shape ι} {n : ℕ} {t : ℝ} (h : Safe C n (α t)) (k : κ)
    {F : ℝ → OnContour (C k)} (hF : ContDiffAt ℝ ∞ F t) (hα : ContDiffAt ℝ ∞ α t)
    (z : sphere (C k).center (C k).radius) (j : ℕ) :
    iteratedDeriv j (fun x => (F x * Ring.inverse (phaseMap (C k) n (α x))) z) t =
      (iteratedDeriv j (fun x => F x * Ring.inverse (phaseMap (C k) n (α x))) t) z :=
  iteratedDeriv_linear (ContinuousMap.evalCLM ℝ z) j
    ((smooth_density h k hF hα).of_le (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤)))
end Krzyz.FixedTraceJets

end
end Source_Krzyz_FixedTraceJets

-- Source file: Krzyz/ObjectiveResidue.lean
section Source_Krzyz_ObjectiveResidue

open scoped BigOperators
namespace Krzyz.ObjectiveResidue
section Jets
variable {S : Type*} [CommRing S]
def jetMul (a b : ℕ → S) (j : ℕ) : S :=
  ∑ i ∈ Finset.range (j + 1), (j.choose i : S) * (a i * b (j - i))
end Jets
section Evolution
variable {S : Type*} [CommRing S] [Algebra ℝ S]
end Evolution
end Krzyz.ObjectiveResidue

end Source_Krzyz_ObjectiveResidue

-- Source file: Krzyz/VariationalJets.lean
section Source_Krzyz_VariationalJets

namespace Krzyz
namespace RamifiedJets
open Filter Set
open scoped Topology
end RamifiedJets
end Krzyz

end Source_Krzyz_VariationalJets

-- Source file: Krzyz/ObjectiveTaylor.lean
section Source_Krzyz_ObjectiveTaylor

open Filter Set
open scoped Topology ComplexConjugate
namespace Krzyz.ObjectiveTaylor
theorem iteratedDeriv_mul_eq_jetMul {S : Type*} [NormedCommRing S] [NormedAlgebra ℝ S]
    {F G : ℝ → S} {p : ℕ} {t : ℝ}
    (hF : ContDiffAt ℝ p F t) (hG : ContDiffAt ℝ p G t) :
    iteratedDeriv p (fun x => F x * G x) t =
      ObjectiveResidue.jetMul (fun j => iteratedDeriv j F t) (fun j => iteratedDeriv j G t) p := by
  simpa only [ObjectiveResidue.jetMul, mul_assoc] using iteratedDeriv_fun_mul hF hG
end Krzyz.ObjectiveTaylor

end Source_Krzyz_ObjectiveTaylor

-- Source file: Krzyz/PoleDecomposition.lean
section Source_Krzyz_PoleDecomposition

noncomputable section
namespace Krzyz.PoleDecomposition
open Filter Metric Set
open scoped Topology
theorem power_div_to_pole {d : ℂ} (hd : d ≠ 0) {i m : ℕ} (hi : i < m) :
    d ^ i / d ^ m = (d⁻¹) ^ (m - 1 - i + 1) := by
  have he : m = i + (m - 1 - i + 1) := by omega
  conv_lhs => rw [he, pow_add]
  rw [div_mul_eq_div_div, div_self (pow_ne_zero _ hd), one_div, inv_pow]
theorem local_quotient_decomposition {a : ℂ} {H v : ℂ → ℂ} {m : ℕ}
    (hH : AnalyticAt ℂ H a) (hv : AnalyticAt ℂ v a)
    (hm : analyticOrderAt v a = m) :
    ∃ (b : ℕ → ℂ) (R : ℂ → ℂ), AnalyticAt ℂ R a ∧
      ∀ᶠ w in 𝓝 a, w ≠ a → H w / v w =
        MeromorphicProjector.principal (Finset.range m) (fun _ => a)
          (fun i => m - 1 - i) b w + R w := by
  obtain ⟨V, hV, hV₀, hfactor⟩ := hv.analyticOrderAt_eq_natCast.mp hm
  let T : ℂ → ℂ := fun z => H (z + a) / V (z + a)
  have ha : AnalyticAt ℂ (fun z : ℂ => z + a) 0 := analyticAt_id.add analyticAt_const
  have ht : AnalyticAt ℂ T 0 := (hH.div hV hV₀).fun_comp_of_eq ha (zero_add a)
  obtain ⟨F, hF, hTaylor⟩ := ht.exists_eventuallyEq_sum_add_pow_mul m
  have hshift : AnalyticAt ℂ (fun w : ℂ => w - a) a := analyticAt_id.sub analyticAt_const
  have htend : Tendsto (fun w : ℂ => w - a) (𝓝 a) (𝓝 (0 : ℂ)) := by
    simpa only [sub_self] using hshift.continuousAt.tendsto
  let b (i : ℕ) := iteratedDeriv i T 0 / (i.factorial : ℂ)
  refine ⟨b, fun w => F (w-a), hF.fun_comp_of_eq hshift (sub_self a), ?_⟩
  filter_upwards [hfactor, htend.eventually hTaylor] with w hwf hwt hwa
  have hd := sub_ne_zero.mpr hwa
  have hpow := pow_ne_zero m hd
  have hT : T (w-a) = H w / V w := by simp only [T, sub_add_cancel]
  rw [hT] at hwt
  simp only [smul_eq_mul] at hwt
  have htaylor : H w / V w = (∑ i ∈ Finset.range m, (w-a)^i * b i) + (w-a)^m * F (w-a) := by
    simpa only [b, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hwt
  have hsum : (∑ i ∈ Finset.range m, (w - a) ^ i * b i) / (w-a)^m =
      MeromorphicProjector.principal (Finset.range m) (fun _ => a) (fun i => m-1-i) b w := by
    unfold MeromorphicProjector.principal
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_comm ((w-a)^i), mul_div_assoc, power_div_to_pole hd (Finset.mem_range.mp hi)]
  rw [hwf, smul_eq_mul, mul_comm ((w-a)^m), div_mul_eq_div_div, htaylor, add_div, hsum,
    mul_comm ((w-a)^m), mul_div_cancel_right₀ _ hpow]
theorem principal_analyticAt {a w : ℂ} (h : w ≠ a) (m : ℕ) (b : ℕ → ℂ) :
    AnalyticAt ℂ (MeromorphicProjector.principal (Finset.range m) (fun _ => a)
      (fun i => m - 1 - i) b) w := by
  unfold MeromorphicProjector.principal
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul (((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr h)).pow _)
theorem finite_quotient_decomposition {c : ℂ} {r : ℝ} {H v : ℂ → ℂ}
    (S : Finset ℂ) (m : ℂ → ℕ) (hS : ∀ w ∈ S, w ∈ closedBall c r)
    (hH : AnalyticOnNhd ℂ H (closedBall c r)) (hv : AnalyticOnNhd ℂ v (closedBall c r))
    (hm : ∀ w ∈ S, analyticOrderAt v w = m w)
    (hn : ∀ w ∈ closedBall c r, w ∉ S → v w ≠ 0) :
    ∃ (b : (a : S) → ℕ → ℂ) (R : ℂ → ℂ), AnalyticOnNhd ℂ R (closedBall c r) ∧
      ∀ w : ℂ, w ∉ S → H w / v w =
        (∑ a : S, MeromorphicProjector.principal (Finset.range (m a)) (fun _ => (a : ℂ))
          (fun i => m a - 1 - i) (b a) w) + R w := by
  classical
  have localParts (a : S) := local_quotient_decomposition (hH _ (hS _ a.prop))
    (hv _ (hS _ a.prop)) (hm _ a.prop)
  choose b L hL he using localParts
  let P (a : S) := MeromorphicProjector.principal (Finset.range (m a))
    (fun _ => (a : ℂ)) (fun i => m a - 1 - i) (b a)
  let rest (a : S) (w : ℂ) := ∑ j ∈ Finset.univ.erase a, P j w
  let Ptot (w : ℂ) := ∑ j : S, P j w
  have split (a : S) (w : ℂ) : Ptot w = rest a w + P a w := by
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ a)).symm
  let R (w : ℂ) := if hw : w ∈ S then (L ⟨w, hw⟩ w - rest ⟨w, hw⟩ w)
    else H w / v w - Ptot w
  have avoid (w : ℂ) (I : Finset ℂ) (ha : w ∉ I) : ∀ᶠ z in 𝓝 w, z ∉ I :=
    I.finite_toSet.isClosed.isOpen_compl.mem_nhds ha
  refine ⟨b, R, ?_, fun w hw => by simp [R, hw, Ptot, P]⟩
  intro w hw
  by_cases hws : w ∈ S
  · let a : S := ⟨w, hws⟩
    have hother : w ∉ S.erase w := Finset.notMem_erase _ _
    have hra : AnalyticAt ℂ (rest a) w := by
      apply Finset.analyticAt_fun_sum
      intro j hj
      have hjne : j ≠ a := (Finset.mem_erase.mp hj).1
      exact principal_analyticAt (fun e => hjne (Subtype.ext e.symm)) (m j) (b j)
    apply ((hL a).sub hra).congr
    filter_upwards [he a, avoid w (S.erase w) hother] with z hz hza
    by_cases hwz : z = w
    · subst z
      simp [R, hws, a]
    · have hzS : z ∉ S := fun hzS => hza (Finset.mem_erase.mpr ⟨hwz, hzS⟩)
      rw [show R z = H z / v z - Ptot z by simp [R, hzS], hz hwz, split a z]
      change L a z - rest a z = P a z + L a z - (rest a z + P a z)
      ring
  · have hparts : AnalyticAt ℂ Ptot w := by
      apply Finset.analyticAt_fun_sum
      intro j _
      exact principal_analyticAt (a := (j : ℂ)) (w := w)
        (fun e => hws (e.symm ▸ j.prop)) (m j) (b j)
    apply (((hH w hw).div (hv w hw) (hn w hw hws)).sub hparts).congr
    filter_upwards [avoid w S hws] with z hz
    simp [R, hz]
end Krzyz.PoleDecomposition

end
end Source_Krzyz_PoleDecomposition

-- Source file: Krzyz/MovingQuotientJets.lean
section Source_Krzyz_MovingQuotientJets

noncomputable section
namespace Krzyz.MovingQuotientJets
open Filter Set
open scoped Topology Real
def timeDeriv (F : ℝ → ℂ → ℂ) (t : ℝ) (j : ℕ) (w : ℂ) : ℂ :=
  iteratedDeriv j (fun t' => F t' w) t
@[simp] theorem timeDeriv_zero (F : ℝ → ℂ → ℂ) (t : ℝ) : timeDeriv F t 0 = F t := by
  funext w
  simp only [timeDeriv, iteratedDeriv_zero]
theorem quotient_leibniz {N d : ℝ → ℂ → ℂ} {t : ℝ} {w : ℂ} {j : ℕ}
    (hN : ContDiffAt ℝ j (fun t' => N t' w) t)
    (hd : ContDiffAt ℝ j (fun t' => d t' w) t) (h0 : d t w ≠ 0) :
    let R := fun t' w' => N t' w' / d t' w'
    timeDeriv N t j w = d t w * timeDeriv R t j w +
      ∑ i : Fin j, (j.choose (i.val+1) : ℂ) *
        (timeDeriv d t (i.val+1) w * timeDeriv R t (j-i.val-1) w) := by
  dsimp only
  have he : (fun t' => d t' w * (N t' w / d t' w)) =ᶠ[𝓝 t] fun t' => N t' w := by
    filter_upwards [hd.continuousAt.eventually_ne h0] with t' ht'
    rw [mul_comm, div_mul_cancel₀ _ ht']
  have hR : ContDiffAt ℝ j (fun t' => N t' w / d t' w) t := by
    exact hN.mul (hd.fun_inv h0)
  rw [timeDeriv, ← he.iteratedDeriv_eq j,
    ObjectiveTaylor.iteratedDeriv_mul_eq_jetMul hd hR, ObjectiveResidue.jetMul,
    Finset.sum_range_succ']
  simp only [timeDeriv, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
    Nat.sub_sub]
  let f (k : ℕ) : ℂ := (j.choose (k+1) : ℂ) *
    (iteratedDeriv (k+1) (fun t' => d t' w) t *
      iteratedDeriv (j-(k+1)) (fun t' => N t' w / d t' w) t)
  change (∑ k ∈ Finset.range j, f k) + _ = _ + ∑ i : Fin j, f i.val
  rw [Finset.sum_range f, add_comm]
theorem exists_analytic_time_numerator {N d : ℝ → ℂ → ℂ} {t : ℝ} {s : Set ℂ}
    (hN : ∀ j, AnalyticOnNhd ℂ (timeDeriv N t j) s)
    (hd : ∀ j, AnalyticOnNhd ℂ (timeDeriv d t j) s)
    (hNs : ∀ (j : ℕ) w, w ∈ s → d t w ≠ 0 → ContDiffAt ℝ j (fun t' => N t' w) t)
    (hds : ∀ (j : ℕ) w, w ∈ s → d t w ≠ 0 → ContDiffAt ℝ j (fun t' => d t' w) t)
    (j : ℕ) : ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A s ∧
      ∀ w ∈ s, d t w ≠ 0 → A w = (d t w) ^ (j+1) *
        timeDeriv (fun t' w' => N t' w' / d t' w') t j w := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have lower (i : Fin j) := ih (j-i.val-1) (by have := i.isLt; omega)
    choose M hMa hMe using lower
    let L (i : Fin j) (w : ℂ) := (j.choose (i.val+1) : ℂ) *
      ((d t w)^i.val * timeDeriv d t (i.val+1) w * M i w)
    let A (w : ℂ) := (d t w)^j * timeDeriv N t j w - ∑ i : Fin j, L i w
    have hd₀ : AnalyticOnNhd ℂ (d t) s := by simpa only [timeDeriv_zero] using hd 0
    refine ⟨A, ?_, ?_⟩
    · intro w hw
      apply (((hd₀ w hw).pow j).mul (hN j w hw)).sub
      apply Finset.analyticAt_fun_sum
      intro i _
      exact analyticAt_const.mul ((((hd₀ w hw).pow i.val).mul (hd (i.val+1) w hw)).mul (hMa i w hw))
    · intro w hw h0
      have he := quotient_leibniz (hNs j w hw h0) (hds j w hw h0) h0
      dsimp only at he
      have hs : (∑ i : Fin j, L i w) = (d t w)^j *
          ∑ i : Fin j, (j.choose (i.val+1) : ℂ) * (timeDeriv d t (i.val+1) w *
            timeDeriv (fun t' w' => N t' w' / d t' w') t (j-i.val-1) w) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hi := i.isLt
        have hpow : (d t w)^i.val * (d t w)^(j-i.val-1+1) = (d t w)^j := by
          rw [← pow_add]
          congr 1
          omega
        dsimp only [L]
        rw [hMe i w hw h0, show (j.choose (i.val+1) : ℂ) *
            (d t w ^ i.val * timeDeriv d t (i.val+1) w *
              (d t w ^ (j-i.val-1+1) * timeDeriv (fun t' w' => N t' w' / d t' w') t
                  (j-i.val-1) w)) =
            ((d t w)^i.val * (d t w)^(j-i.val-1+1)) *
              ((j.choose (i.val+1) : ℂ) * (timeDeriv d t (i.val+1) w *
                timeDeriv (fun t' w' => N t' w' / d t' w') t (j-i.val-1) w)) by ring, hpow]
      dsimp only [A]
      rw [hs, he, pow_succ]
      ring
end Krzyz.MovingQuotientJets

end
end Source_Krzyz_MovingQuotientJets

-- Source file: Krzyz/AtomicQuotientJets.lean
section Source_Krzyz_AtomicQuotientJets

noncomputable section
open Set Filter Complex
open scoped Topology ContDiff ComplexConjugate
namespace Krzyz.AtomicQuotientJets
open AtomMotion ContourAtomMotion AtomicCoefficientSmooth MovingQuotientJets
structure Jets (t : ℝ) (s : Set ℂ) (F : ℝ → ℂ → ℂ) : Prop where
  analytic : ∀ j, AnalyticOnNhd ℂ (timeDeriv F t j) s
  smooth : ∀ w ∈ s, ContDiffAt ℝ ∞ (fun u ↦ F u w) t
theorem timeOnly {t : ℝ} {s : Set ℂ} {f : ℝ → ℂ}
    (h : ContDiffAt ℝ ∞ f t) : Jets t s (fun u _ ↦ f u) :=
  ⟨fun _ _ _ ↦ analyticAt_const, fun _ _ ↦ h⟩
theorem spaceOnly {t : ℝ} {s : Set ℂ} {f : ℂ → ℂ}
    (h : AnalyticOnNhd ℂ f s) : Jets t s (fun _ w ↦ f w) := by
  refine ⟨?_, fun _ _ ↦ contDiffAt_const⟩
  intro j
  cases j with
  | zero => simpa only [timeDeriv_zero] using h
  | succ j =>
    have he : timeDeriv (fun (_ : ℝ) w ↦ f w) t (j + 1) = fun _ ↦ 0 := by
      funext w
      simp [timeDeriv, iteratedDeriv_const]
    rw [he]
    exact fun _ _ ↦ analyticAt_const
theorem Jets.add {t : ℝ} {s : Set ℂ} (hs : IsOpen s) {F G : ℝ → ℂ → ℂ}
    (hF : Jets t s F) (hG : Jets t s G) : Jets t s (fun u w ↦ F u w + G u w) := by
  refine ⟨?_, fun w hw ↦ (hF.smooth w hw).add (hG.smooth w hw)⟩
  intro j w hw
  apply ((hF.analytic j w hw).add (hG.analytic j w hw)).congr
  filter_upwards [hs.mem_nhds hw] with z hz
  simp only [timeDeriv]
  exact (iteratedDeriv_fun_add (contDiffAt_infty.mp (hF.smooth z hz) j)
    (contDiffAt_infty.mp (hG.smooth z hz) j)).symm
theorem Jets.mul {t : ℝ} {s : Set ℂ} (hs : IsOpen s) {F G : ℝ → ℂ → ℂ}
    (hF : Jets t s F) (hG : Jets t s G) : Jets t s (fun u w ↦ F u w * G u w) := by
  refine ⟨?_, fun w hw ↦ (hF.smooth w hw).mul (hG.smooth w hw)⟩
  intro j w hw
  let B (z : ℂ) := ∑ i ∈ Finset.range (j+1),
    (j.choose i : ℂ) * (timeDeriv F t i z * timeDeriv G t (j-i) z)
  have hB : AnalyticAt ℂ B w := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact analyticAt_const.mul ((hF.analytic i w hw).mul (hG.analytic (j-i) w hw))
  apply hB.congr
  filter_upwards [hs.mem_nhds hw] with z hz
  exact (ObjectiveTaylor.iteratedDeriv_mul_eq_jetMul
    (contDiffAt_infty.mp (hF.smooth z hz) j) (contDiffAt_infty.mp (hG.smooth z hz) j)).symm
theorem Jets.inv {t : ℝ} {s : Set ℂ} (hs : IsOpen s) {F : ℝ → ℂ → ℂ}
    (hF : Jets t s F) (h0 : ∀ w ∈ s, F t w ≠ 0) :
    Jets t s (fun u w ↦ (F u w)⁻¹) := by
  refine ⟨?_, fun w hw ↦ (hF.smooth w hw).fun_inv (h0 w hw)⟩
  intro j
  have h1 : Jets t s (fun (_ : ℝ) (_ : ℂ) ↦ (1 : ℂ)) := timeOnly contDiffAt_const
  obtain ⟨A, hA, he⟩ := exists_analytic_time_numerator h1.analytic hF.analytic
    (fun i w hw _ ↦ contDiffAt_infty.mp (h1.smooth w hw) i)
    (fun i w hw _ ↦ contDiffAt_infty.mp (hF.smooth w hw) i) j
  intro w hw
  have ha : AnalyticAt ℂ (fun z ↦ F t z) w := by simpa only [timeDeriv_zero] using hF.analytic 0 w hw
  apply ((hA w hw).div (ha.pow _) (pow_ne_zero _ (h0 w hw))).congr
  filter_upwards [hs.mem_nhds hw] with z hz
  apply (div_eq_iff (pow_ne_zero _ (h0 z hz))).2
  simpa only [one_div, mul_comm] using he z hz (h0 z hz)
theorem Jets.sum {t : ℝ} {s : Set ℂ} (hs : IsOpen s) {κ : Type*}
    {T : Finset κ} {F : κ → ℝ → ℂ → ℂ} (h : ∀ i ∈ T, Jets t s (F i)) :
    Jets t s (fun u w ↦ ∑ i ∈ T, F i u w) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (timeOnly (t := t) (s := s) (f := fun _ ↦ 0) contDiffAt_const)
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i T)).add hs
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
theorem phaseDeriv_jets {ι : Type*} [Fintype ι] (n : ℕ) {t : ℝ} {s : Set ℂ}
    {α : ℝ → Shape ι} (hα : ContDiffAt ℝ ∞ α t) (hs : IsOpen s)
    (hsite : ∀ w ∈ s, ∀ i, site ((α t).1 i) ≠ w) :
    Jets t s (fun u w ↦ phaseDeriv n (α u) w) := by
  have hsmooth (i : ι) : ContDiffAt ℝ ∞ (fun u ↦ site ((α u).1 i)) t := by
    change ContDiffAt ℝ ∞ (fun u ↦ exp (Complex.ofRealCLM ((α u).1 i) * I)) t
    fun_prop
  have hm (i : ι) : ContDiffAt ℝ ∞ (fun u ↦ Complex.ofRealCLM ((α u).2 i)) t := by
    fun_prop
  unfold phaseDeriv
  apply Jets.add hs (timeOnly contDiffAt_const)
  apply Jets.mul hs (spaceOnly fun _ _ ↦ analyticAt_id.div_const)
  apply Jets.sum hs
  intro i _
  have hden : Jets t s (fun u w ↦ site ((α u).1 i) - w) :=
    Jets.add hs (timeOnly (hsmooth i)) (spaceOnly fun _ _ ↦ analyticAt_id.neg)
  have hp := Jets.mul hs hden hden
  have hi := Jets.inv hs hp (fun w hw ↦
    mul_ne_zero (sub_ne_zero.mpr (hsite w hw i)) (sub_ne_zero.mpr (hsite w hw i)))
  have hn := timeOnly (s := s) ((contDiffAt_const (c := (2 : ℂ))).mul (hm i) |>.mul (hsmooth i))
  simpa only [div_eq_mul_inv, pow_two, Complex.ofRealCLM_apply] using Jets.mul hs hn hi
end Krzyz.AtomicQuotientJets

end
end Source_Krzyz_AtomicQuotientJets

-- Source file: Krzyz/PhysicalObjectiveJets.lean
section Source_Krzyz_PhysicalObjectiveJets

noncomputable section
namespace Krzyz.PhysicalObjectiveJets
open Complex Metric Set Filter AtomMotion ContourAtomMotion ContourReflection
open SpatialCoefficientSplit PhysicalObjectiveResidue MovingQuotientJets AtomicQuotientJets
open ActualCoefficientVariation
open scoped ComplexConjugate ContDiff Topology
def lowerMultiplier {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) (u : ℂ) : ℂ :=
  (negativeSpatial (I / (2 * (n : ℂ))) n (diskFunction p)).eval u⁻¹
def pairedNumerator {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι)
    (F : ℂ → ℂ) (u : ℂ) : ℂ :=
  F u * (lowerMultiplier n p u - conj (lowerMultiplier n p (reflect u))) / u
def unmarkedResponse {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) (u : ℂ) : ℂ :=
  (lowerMultiplier n p u - conj (lowerMultiplier n p (reflect u))) /
    (u * phaseDeriv n p u)
theorem timeDeriv_pairedNumerator_div {ι : Type*} [Fintype ι] (n : ℕ)
    (α : ℝ → Shape ι) (F : ℂ → ℂ) (t : ℝ) (j : ℕ) (u : ℂ) :
    timeDeriv (fun s z => pairedNumerator n (α s) F z / phaseDeriv n (α s) z) t j u =
      F u * timeDeriv (fun s z => unmarkedResponse n (α s) z) t j u := by
  have he : (fun s => pairedNumerator n (α s) F u / phaseDeriv n (α s) u) =
      fun s => F u * unmarkedResponse n (α s) u := by
    funext s
    simp only [pairedNumerator, unmarkedResponse, div_eq_mul_inv, mul_inv_rev]
    ring
  simp only [timeDeriv, he, iteratedDeriv_const_mul_field]
def mode {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) (l : ℕ) : ℂ :=
  (2 * (I / (2 * (n : ℂ))) * ((l : ℂ) - n)) * coeff l (diskFunction p)
theorem smooth_mode {ι : Type*} [Fintype ι] (n l : ℕ) :
    ContDiff ℝ ∞ (fun p : Shape ι => mode n p l) :=
  contDiff_const.mul (AtomicCoefficientSmooth.contDiff_coeff_diskFunction l)
theorem lower_eq_sum {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) (u : ℂ) :
    lowerMultiplier n p u = ∑ l ∈ Finset.range n, mode n p l * (u⁻¹)^(n-l) := by
  rw [lowerMultiplier, negativeSpatial, Polynomial.eval_finsetSum]
  simp only [mode, Polynomial.eval_monomial]
theorem reflected_eq_sum {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) (u : ℂ) :
    conj (lowerMultiplier n p (reflect u)) =
      ∑ l ∈ Finset.range n, conj (mode n p l) * u^(n-l) := by
  simp [lower_eq_sum, reflect]
def plusBasis (c : Contour) (G : OnContour c)
    (h0 : ∀ z : sphere c.center c.radius, (z : ℂ) ≠ 0) (l : ℕ) : OnContour c :=
  ⟨fun z => G z * ((z : ℂ)⁻¹)^l / (z : ℂ),
    (G.continuous.mul ((continuous_subtype_val.inv₀ h0).pow _)).div
      continuous_subtype_val h0⟩
def minusBasis (c : Contour) (G : OnContour c)
    (h0 : ∀ z : sphere c.center c.radius, (z : ℂ) ≠ 0) (l : ℕ) : OnContour c :=
  ⟨fun z => G z * (z : ℂ)^l / (z : ℂ),
    (G.continuous.mul (continuous_subtype_val.pow _)).div continuous_subtype_val h0⟩
def numeratorTrace {ι : Type*} [Fintype ι] (c : Contour) (G : OnContour c)
    (h0 : ∀ z : sphere c.center c.radius, (z : ℂ) ≠ 0) (n : ℕ) (p : Shape ι) : OnContour c :=
  ∑ l ∈ Finset.range n, (mode n p l • plusBasis c G h0 (n-l) -
    conj (mode n p l) • minusBasis c G h0 (n-l))
theorem smooth_numeratorTrace {ι : Type*} [Fintype ι] (c : Contour) (G : OnContour c)
    (h0 : ∀ z : sphere c.center c.radius, (z : ℂ) ≠ 0) (n : ℕ) :
    ContDiff ℝ ∞ (numeratorTrace (ι := ι) c G h0 n) := by
  unfold numeratorTrace
  apply ContDiff.sum
  intro l _
  have hc : ContDiff ℝ ∞ (fun p : Shape ι => conj (mode n p l)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (smooth_mode n l)
  exact ((smooth_mode n l).smul contDiff_const).sub (hc.smul contDiff_const)
theorem numeratorTrace_apply {ι : Type*} [Fintype ι] (c : Contour) (G : OnContour c)
    (h0 : ∀ z : sphere c.center c.radius, (z : ℂ) ≠ 0) (n : ℕ) (p : Shape ι)
    (F : ℂ → ℂ) (hF : ∀ z : sphere c.center c.radius, F z = G z)
    (z : sphere c.center c.radius) :
    numeratorTrace c G h0 n p z = pairedNumerator n p F z := by
  rw [pairedNumerator, reflected_eq_sum, lower_eq_sum, hF z,
    ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  simp only [numeratorTrace, ContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
    plusBasis, minusBasis, ContinuousMap.coe_mk, div_eq_mul_inv]
  ring
def normalizedTrace (c : Contour) : OnContour c →L[ℝ] ℂ :=
  ((2 * (Real.pi : ℂ) * I)⁻¹) • integrate c
theorem paired_response_eq_integral {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Shape ι) (c : Contour) (F : ℂ → ℂ)
    (hF : ContinuousOn F (sphere c.center c.radius))
    (h0 : ∀ z ∈ sphere c.center c.radius, z ≠ 0)
    (hd : ContinuousOn (phaseDeriv n p) (sphere c.center c.radius))
    (hnd : ∀ z ∈ sphere c.center c.radius, phaseDeriv n p z ≠ 0) :
    response c F (phaseDeriv n p) (lowerMultiplier n p) -
      response c F (phaseDeriv n p) (fun u => conj (lowerMultiplier n p (reflect u))) =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        (∮ u in C(c.center, c.radius), pairedNumerator n p F u / phaseDeriv n p u) := by
  have hplus : ContinuousOn (lowerMultiplier n p) (sphere c.center c.radius) := by
    simp only [funext (lower_eq_sum n p)]
    apply continuousOn_finsetSum
    intro l _
    exact continuousOn_const.mul ((continuousOn_id.inv₀ h0).pow _)
  have hminus : ContinuousOn (fun u => conj (lowerMultiplier n p (reflect u)))
      (sphere c.center c.radius) := by
    simp only [funext (reflected_eq_sum n p)]
    apply continuousOn_finsetSum
    intro l _
    exact continuousOn_const.mul (continuousOn_id.pow _)
  have hi (H : ℂ → ℂ) (hH : ContinuousOn H (sphere c.center c.radius)) :
      CircleIntegrable (fun u => (F u / phaseDeriv n p u) * H u / u) c.center c.radius :=
    (((hF.div hd hnd).mul hH).div continuousOn_id h0).circleIntegrable c.nonneg
  unfold response
  rw [← mul_sub, ← circleIntegral.integral_sub (hi _ hplus) (hi _ hminus)]
  congr 1
  apply circleIntegral.integral_congr c.nonneg
  intro z _
  simp only [pairedNumerator, div_eq_mul_inv]
  ring
theorem iteratedDeriv_objective_eq_contour {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} (G : ∀ i, OnContour (C i)) {n : ℕ} (hn : n ≠ 0)
    {α : ℝ → Shape ι} {t r : ℝ} {T : Set ℝ}
    (hT : IsOpen T) (ht : t ∈ T) (hα : ContDiffOn ℝ ∞ α T)
    (hODE : ∀ s ∈ T, HasDerivAt α (pairedAtomVelocity C G n (α s)) s)
    (hs : ∀ s ∈ T, Safe C n (α s)) (hr : 0 < r) (hr₁ : r < 1)
    (F : σ → ℂ → ℂ)
    (htrace : ∀ i (u : sphere (C i).center (C i).radius), F i u = G i u)
    (hF : ∀ i, DifferentiableOn ℂ (F i) (closedBall (C i).center (C i).radius))
    (hrC : ∀ i, 0 < (C i).radius)
    (h0C : ∀ i, (0 : ℂ) ∉ closedBall (C i).center (C i).radius)
    (hw : ∀ w ∈ sphere (0 : ℂ) r, ∀ i, w ∉ closedBall (C i).center (C i).radius)
    (hwr : ∀ w ∈ sphere (0 : ℂ) r, ∀ i, reflect w ∉ closedBall (C i).center (C i).radius)
    (hout : ∀ i θ, θ ∈ Icc 0 (2 * Real.pi) →
      r < ‖(sourcePoint (C i) θ : ℂ)‖ ∧ r < ‖reflect (sourcePoint (C i) θ)‖)
    (j : ℕ) :
    iteratedDeriv (j+1) (fun s => (coeff n (diskFunction (α s))).re) t =
      ∑ i, ((2 * (Real.pi : ℂ) * I)⁻¹ *
        (∮ u in C((C i).center, (C i).radius),
          timeDeriv (fun s u => pairedNumerator n (α s) (F i) u / phaseDeriv n (α s) u)
            t j u)).re := by
  let hzero (i : σ) (z : sphere (C i).center (C i).radius) := (hs t ht i z).1
  let N (i : σ) (s : ℝ) := numeratorTrace (C i) (G i) (hzero i) n (α s)
  let Q (i : σ) (s : ℝ) := N i s * Ring.inverse (phaseMap (C i) n (α s))
  have hat : ContDiffAt ℝ ∞ α t := hα.contDiffAt (hT.mem_nhds ht)
  have hN (i : σ) : ContDiffAt ℝ ∞ (N i) t :=
    (smooth_numeratorTrace (C i) (G i) (hzero i) n).contDiffAt.comp t hat
  have hQ (i : σ) : ContDiffAt ℝ j (Q i) t :=
    contDiffAt_infty.mp (FixedTraceJets.smooth_density (hs t ht) i (hN i) hat) j
  have hvalue (s : ℝ) (hst : s ∈ T) (i : σ)
      (z : sphere (C i).center (C i).radius) :
      Q i s z = pairedNumerator n (α s) (F i) z / phaseDeriv n (α s) z := by
    simp only [Q, N, ContinuousMap.mul_apply, numeratorTrace_apply _ _ _ _ _ _ (htrace i),
      phaseMap_inverse_apply_of_safe (hs s hst), div_eq_mul_inv]
  have hint (s : ℝ) (hst : s ∈ T) (i : σ) : normalizedTrace (C i) (Q i s) =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        (∮ z in C((C i).center, (C i).radius),
          pairedNumerator n (α s) (F i) z / phaseDeriv n (α s) z) := by
    change ((2 * (Real.pi : ℂ) * I)⁻¹) * integrate (C i) (Q i s) = _
    rw [integrate_eq_circleIntegral]
    congr 1
    apply circleIntegral.integral_congr (C i).nonneg
    intro z hz
    rw [extend_apply _ _ hz]
    exact hvalue s hst i ⟨z,hz⟩
  have he : (deriv (fun s => (coeff n (diskFunction (α s))).re)) =ᶠ[𝓝 t]
      (fun s => ∑ i, (normalizedTrace (C i) (Q i s)).re) := by
    filter_upwards [hT.mem_nhds ht] with s hst
    rw [(hasDerivAt_objective_response G hn hT hst (contDiffOn_infty.mp hα 1) hODE
      (hs s hst) hr hr₁ F htrace hF hrC h0C hw hwr hout).deriv]
    apply Finset.sum_congr rfl
    intro i _
    rw [hint s hst i]
    congr 1
    apply paired_response_eq_integral
    · exact (hF i).continuousOn.mono sphere_subset_closedBall
    · exact fun z hz => (hs s hst i ⟨z,hz⟩).1
    · rw [continuousOn_iff_continuous_restrict]
      convert (phaseMap (C i) n (α s)).continuous using 1
      funext z
      exact (phaseMap_apply_of_safe (hs s hst) i z).symm
    · exact fun z hz => (hs s hst i ⟨z,hz⟩).2.2
  rw [iteratedDeriv_succ', he.iteratedDeriv_eq]
  have hSmooth (i : σ) : ContDiffAt ℝ j (fun s => (normalizedTrace (C i) (Q i s)).re) t :=
    (Complex.reCLM.comp (normalizedTrace (C i))).contDiff.contDiffAt.comp t (hQ i)
  rw [iteratedDeriv_fun_sum (fun i _ => hSmooth i)]
  apply Finset.sum_congr rfl
  intro i _
  change iteratedDeriv j ((Complex.reCLM.comp (normalizedTrace (C i))) ∘ Q i) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv, (Complex.reCLM.comp
    (normalizedTrace (C i))).iteratedFDeriv_comp_left (hQ i) le_rfl]
  change (normalizedTrace (C i) (iteratedDeriv j (Q i) t)).re = _
  change (((2 * (Real.pi : ℂ) * I)⁻¹) * integrate (C i) (iteratedDeriv j (Q i) t)).re = _
  rw [integrate_eq_circleIntegral]
  congr 2
  apply circleIntegral.integral_congr (C i).nonneg
  intro z hz
  rw [extend_apply _ _ hz]
  let zz : sphere (C i).center (C i).radius := ⟨z,hz⟩
  have heval : (fun s => Q i s zz) =ᶠ[𝓝 t]
      fun s => pairedNumerator n (α s) (F i) z / phaseDeriv n (α s) z := by
    filter_upwards [hT.mem_nhds ht] with s hst
    exact hvalue s hst i zz
  exact (FixedTraceJets.density_jet_evaluation (hs t ht) i (hN i) hat zz j).symm.trans
    (heval.iteratedDeriv_eq j)
theorem pairedNumerator_jets {ι : Type*} [Fintype ι] (n : ℕ)
    {α : ℝ → Shape ι} {t : ℝ} {s : Set ℂ} (hα : ContDiffAt ℝ ∞ α t)
    (hs : IsOpen s) (h0 : ∀ z ∈ s, z ≠ 0) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F s) :
    Jets t s (fun u z => pairedNumerator n (α u) F z) := by
  have he : (fun u z => pairedNumerator n (α u) F z) =
      fun u z => (F z / z) *
        ∑ l ∈ Finset.range n, (mode n (α u) l * (z⁻¹)^(n-l) +
          (-conj (mode n (α u) l)) * z^(n-l)) := by
    funext u z
    rw [pairedNumerator, reflected_eq_sum, lower_eq_sum, Finset.sum_add_distrib]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  rw [he]
  apply Jets.mul hs (spaceOnly (fun z hz => (hF z hz).div analyticAt_id (h0 z hz)))
  apply Jets.sum hs
  intro l _
  have hm := (smooth_mode (ι := ι) n l).contDiffAt.comp t hα
  have hc : ContDiffAt ℝ ∞ (fun u => -conj (mode n (α u) l)) t :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp t hm).neg
  exact Jets.add hs
    (Jets.mul hs (timeOnly hm) (spaceOnly fun z hz => (analyticAt_id.inv (h0 z hz)).pow _))
    (Jets.mul hs (timeOnly hc) (spaceOnly fun _ _ => analyticAt_id.pow _))
end Krzyz.PhysicalObjectiveJets

end
end Source_Krzyz_PhysicalObjectiveJets

-- Source file: Krzyz/PhysicalCubic.lean
section Source_Krzyz_PhysicalCubic

noncomputable section
namespace Krzyz.PhysicalCubic
open Complex Set Metric Filter AtomMotion ContourAtomMotion ContourReflection
  PhysicalObjectiveJets AtomicLieJets MovingQuotientJets
open scoped Topology ContDiff ComplexConjugate
structure PairedPath (ι σ : Type*) [Fintype ι] [Fintype σ] where
  n : ℕ
  hn : n ≠ 0
  C : σ → Contour
  G : ∀ i, OnContour (C i)
  mark : σ → ℂ → ℂ
  trace : ∀ i (u : sphere (C i).center (C i).radius), mark i u = G i u
  hol : ∀ i, DifferentiableOn ℂ (mark i) (closedBall (C i).center (C i).radius)
  pos : ∀ i, 0 < (C i).radius
  omitZero : ∀ i, (0 : ℂ) ∉ closedBall (C i).center (C i).radius
  α : ℝ → Shape ι
  T : Set ℝ
  timeOpen : IsOpen T
  smooth : ContDiffOn ℝ ∞ α T
  ode : ∀ s ∈ T, HasDerivAt α (pairedAtomVelocity C G n (α s)) s
  safe : ∀ s ∈ T, Safe C n (α s)
  r : ℝ
  rpos : 0 < r
  rlt : r < 1
  exterior : ∀ w ∈ sphere (0 : ℂ) r, ∀ i, w ∉ closedBall (C i).center (C i).radius
  reflectedExterior : ∀ w ∈ sphere (0 : ℂ) r, ∀ i,
    reflect w ∉ closedBall (C i).center (C i).radius
  insideSources : ∀ i θ, θ ∈ Icc 0 (2 * Real.pi) →
    r < ‖(ActualCoefficientVariation.sourcePoint (C i) θ : ℂ)‖ ∧
    r < ‖reflect (ActualCoefficientVariation.sourcePoint (C i) θ)‖
variable {ι σ : Type*} [Fintype ι] [Fintype σ]
def PairedPath.objective (P : PairedPath ι σ) (t : ℝ) : ℝ :=
  (coeff P.n (diskFunction (P.α t))).re
def PairedPath.den (P : PairedPath ι σ) (w : ℂ) (p : Shape ι) : ℂ := phaseDeriv P.n p w
def PairedPath.velocity (P : PairedPath ι σ) : Shape ι → Shape ι :=
  pairedAtomVelocity P.C P.G P.n
end Krzyz.PhysicalCubic

end
end Source_Krzyz_PhysicalCubic

-- Source file: Krzyz/PhysicalLowerFourier.lean
section Source_Krzyz_PhysicalLowerFourier

noncomputable section
namespace Krzyz.PhysicalLowerFourier
open Complex Metric Set MeasureTheory Polynomial AtomMotion ContourAtomMotion ContourReflection
open ActualCoefficientVariation SpatialCoefficientSplit CoefficientProjectionFlow
open PhysicalObjectiveResidue
open scoped ComplexConjugate ContDiff
theorem site_sub_ne_zero {w : ℂ} (a : ℝ) (hw : w ∈ disk) : site a - w ≠ 0 := by
  intro he
  have h := mem_disk.mp hw
  rw [← sub_eq_zero.mp he, norm_site] at h
  exact (lt_irrefl 1) h
theorem diskFunction_differentiableOn {ι : Type*} [Fintype ι] (p : Shape ι) :
    DifferentiableOn ℂ (diskFunction p) disk := by
  intro w hw
  have hterm (i : ι) : DifferentiableAt ℂ (fun z => (p.2 i : ℂ) * AtomMotion.kernel (p.1 i) z) w := by
    unfold AtomMotion.kernel
    exact (differentiableAt_const _).mul
      (((differentiableAt_const _).add differentiableAt_id).div
        ((differentiableAt_const _).sub differentiableAt_id) (site_sub_ne_zero _ hw))
  have hsum : DifferentiableAt ℂ (exponent p) w := by
    unfold exponent
    exact DifferentiableAt.fun_sum fun i _ => hterm i
  exact ((Complex.differentiableAt_exp.comp w hsum.neg)).differentiableWithinAt
theorem extract_finsetSum {σ : Type*} (S : Finset σ) {r : ℝ} (hr : 0 < r) (j : ℕ)
    (F : σ → ℂ → ℂ) (hF : ∀ i ∈ S, ContinuousOn (F i) (sphere 0 r)) :
    extract r j (fun w => ∑ i ∈ S, F i w) = ∑ i ∈ S, extract r j (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [extract, circleIntegral]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hhead := hF i (Finset.mem_insert_self i S)
    have htail : ∀ k ∈ S, ContinuousOn (F k) (sphere 0 r) :=
      fun k hk => hF k (Finset.mem_insert_of_mem hk)
    rw [extract_add hr j hhead (continuousOn_finsetSum _ htail), ih htail]
open MeasureTheory FourierProjection in
theorem extract_finite_density_lower {σ : Type*} (S : Finset σ) {r a b : ℝ}
    (hr : 0 < r) {n j : ℕ} (hj : j < n) (k : ℂ) (src ρ : σ → ℝ → ℂ)
    (hsrc : ∀ l ∈ S, ContinuousOn (src l) (Icc a b))
    (hρ : ∀ l ∈ S, ContinuousOn (ρ l) (Icc a b))
    (hout : ∀ l ∈ S, ∀ θ ∈ Icc a b, r < ‖src l θ‖)
    (P : Polynomial ℂ) (hP : P.eval 0 = 0) (hdegree : P.natDegree ≤ n) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (closedBall 0 r)) (hg0 : g 0 = 0) :
    extract r j (fun z => -(z ^ n) *
        (∑ l ∈ S, ∫ θ in Icc a b, ρ l θ * ContourProjector.kernel k z (src l θ)) *
          (P.eval z⁻¹ + g z)) =
      ∑ l ∈ S, ∫ θ in Icc a b, -ρ l θ * (negativePolynomial k (src l θ) P).coeff (n - j) := by
  let K := Icc a b ×ˢ sphere (0 : ℂ) r
  let H (l : σ) (θ : ℝ) (z : ℂ) := -ρ l θ *
    (z ^ n * (ContourProjector.kernel k z (src l θ) * (P.eval z⁻¹ + g z)))
  have hz0 (z : ℂ) (hz : z ∈ sphere 0 r) : z ≠ 0 := by
    intro he
    rw [he, mem_sphere, dist_self] at hz
    exact hr.ne' hz.symm
  have hH (l : σ) (hl : l ∈ S) : ContinuousOn (Function.uncurry (H l)) K := by
    have hZ : ContinuousOn (fun p : ℝ × ℂ => p.2) K := continuous_snd.continuousOn
    have hR : ContinuousOn (fun p : ℝ × ℂ => ρ l p.1) K :=
      (hρ l hl).comp continuous_fst.continuousOn fun _ hp => hp.1
    have hU : ContinuousOn (fun p : ℝ × ℂ => src l p.1) K :=
      (hsrc l hl).comp continuous_fst.continuousOn fun _ hp => hp.1
    have hG : ContinuousOn (fun p : ℝ × ℂ => g p.2) K :=
      hg.continuousOn.comp hZ fun _ hp => sphere_subset_closedBall hp.2
    have hP' : ContinuousOn (fun p : ℝ × ℂ => P.eval p.2⁻¹) K :=
      P.continuous.comp_continuousOn (hZ.inv₀ fun p hp => hz0 p.2 hp.2)
    have hker : ContinuousOn (fun p : ℝ × ℂ =>
        ContourProjector.kernel k p.2 (src l p.1)) K := by
      unfold ContourProjector.kernel
      refine (continuousOn_const.mul (hZ.add hU)).div (hZ.sub hU) ?_
      intro p hp
      apply sub_ne_zero.mpr
      intro he
      have hh : ‖p.2‖ = r := by simpa [mem_sphere, dist_zero_right] using hp.2
      have hu := hout l hl p.1 hp.1
      rw [← he, hh] at hu
      exact (lt_irrefl _) hu
    exact hR.neg.mul ((hZ.pow n).mul (hker.mul (hP'.add hG)))
  have hEq : EqOn (fun z => -(z ^ n) *
        (∑ l ∈ S, ∫ θ in Icc a b, ρ l θ * ContourProjector.kernel k z (src l θ)) *
          (P.eval z⁻¹ + g z))
      (fun z => ∫ θ in Icc a b, ∑ l ∈ S, H l θ z) (sphere 0 r) := by
    intro z hz
    have hI (l : σ) (hl : l ∈ S) : IntegrableOn (fun θ => H l θ z) (Icc a b) := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      exact (hH l hl).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hθ => ⟨hθ, hz⟩)
    change -(z ^ n) * (∑ l ∈ S, ∫ θ in Icc a b,
      ρ l θ * ContourProjector.kernel k z (src l θ)) * (P.eval z⁻¹ + g z) =
      ∫ θ in Icc a b, ∑ l ∈ S, H l θ z
    rw [integral_finsetSum S hI, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    have he (θ : ℝ) : H l θ z = -(z ^ n) *
        (ρ l θ * ContourProjector.kernel k z (src l θ)) * (P.eval z⁻¹ + g z) := by
      dsimp [H]
      ring
    simp only [he, integral_mul_const, integral_const_mul]
  have hsum : ContinuousOn (Function.uncurry (fun θ z => ∑ l ∈ S, H l θ z)) K :=
    continuousOn_finsetSum _ hH
  rw [extract_congr hr j hEq, extract_setIntegral hr j hsum]
  have houtInt (l : σ) (hl : l ∈ S) : IntegrableOn (fun θ => -ρ l θ * (negativePolynomial k (src l θ) P).coeff (n - j)) (Icc a b) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact (hρ l hl).neg.mul (continuousOn_negativePolynomial_coeff (hsrc l hl)
      (fun θ hθ => norm_pos_iff.mp (hr.trans (hout l hl θ hθ))) k P (n - j))
  rw [← integral_finsetSum S houtInt]
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ hθ
  have hθC (l : σ) (hl : l ∈ S) : ContinuousOn (H l θ) (sphere 0 r) :=
    (hH l hl).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨hθ, hz⟩)
  change extract r j (fun z => ∑ l ∈ S, H l θ z) =
    ∑ l ∈ S, -ρ l θ * (negativePolynomial k (src l θ) P).coeff (n - j)
  rw [extract_finsetSum S hr j (fun l z => H l θ z) hθC]
  apply Finset.sum_congr rfl
  intro l hl
  change extract r j (fun z => -ρ l θ *
      (z ^ n * (ContourProjector.kernel k z (src l θ) * (P.eval z⁻¹ + g z)))) = _
  rw [extract_const_mul, extract_kernel_split hr (hout l hl θ hθ) n j hj.le P hP hg hg0,
    if_neg hj.ne, extract_cleared_inversePolynomial hr hj.le _
      ((negativePolynomial_natDegree _ _ P).trans hdegree)]
open MeasureTheory SpatialCoefficientSplit in
open scoped ComplexConjugate in
theorem extract_paired_lower_eq_sources {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} (G : ∀ l, OnContour (C l)) {n j : ℕ} (hn : n ≠ 0) (hj : j < n) {p : Shape ι}
    (hs : Safe C n p) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hwa : ∀ w ∈ sphere (0 : ℂ) r, ∀ l (z : sphere (C l).center (C l).radius), w ≠ (z : ℂ))
    (hwr : ∀ w ∈ sphere (0 : ℂ) r, ∀ l (z : sphere (C l).center (C l).radius),
      reflect w ≠ (z : ℂ))
    (hout : ∀ l θ, θ ∈ Icc 0 (2 * Real.pi) →
      r < ‖(sourcePoint (C l) θ : ℂ)‖ ∧ r < ‖reflect (sourcePoint (C l) θ)‖) :
    let k := I / (2 * (n : ℂ))
    let P := negativeSpatial k n (diskFunction p)
    extract r j (fun w => I * phaseDeriv n p w * pairedVelocity C G n p w * diskFunction p w) =
      ∑ l,
        ((∫ θ in Icc 0 (2 * Real.pi),
          -sourceWeight (C l) (G l) n p k θ * (FourierProjection.negativePolynomial k (sourcePoint (C l) θ) P).coeff (n - j)) +
        ∫ θ in Icc 0 (2 * Real.pi), -conj (sourceWeight (C l) (G l) n p k θ) *
          (FourierProjection.negativePolynomial k (reflect (sourcePoint (C l) θ)) P).coeff (n - j)) := by
  let k := I / (2 * (n : ℂ))
  let P := negativeSpatial k n (diskFunction p)
  let src : σ ⊕ σ → ℝ → ℂ :=
    Sum.elim (fun l θ => (sourcePoint (C l) θ : ℂ))
      (fun l θ => reflect (sourcePoint (C l) θ))
  let ρ : σ ⊕ σ → ℝ → ℂ :=
    Sum.elim (fun l => sourceWeight (C l) (G l) n p k)
      (fun l θ => conj (sourceWeight (C l) (G l) n p k θ))
  have hk : k ≠ 0 := div_ne_zero I_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hn))
  have hkc : conj k = -k := by simp [k, map_div₀, map_ofNat, neg_div]
  obtain ⟨g, hg, hg0, hsplit⟩ := spatial_split (κ := k) (n := n) (diskFunction_differentiableOn p)
  have hsrc : ∀ l : σ ⊕ σ, ContinuousOn (src l) (Icc 0 (2 * Real.pi)) := by
    intro l
    cases l with
    | inl l => exact (continuous_circleMap _ _).continuousOn
    | inr l =>
      have hU : Continuous (fun θ => (sourcePoint (C l) θ : ℂ)) := continuous_circleMap _ _
      exact ((continuous_star.comp hU).inv₀
        (fun θ => by simpa using (hs l (sourcePoint (C l) θ)).1)).continuousOn
  have hρ : ∀ l : σ ⊕ σ, ContinuousOn (ρ l) (Icc 0 (2 * Real.pi)) := by
    intro l
    cases l with
    | inl l => exact (continuous_sourceWeight G hs hk l).continuousOn
    | inr l => exact (continuous_star.comp (continuous_sourceWeight G hs hk l)).continuousOn
  have hout' : ∀ l : σ ⊕ σ, ∀ θ ∈ Icc 0 (2 * Real.pi), r < ‖src l θ‖ := by
    intro l θ hθ
    cases l with
    | inl l => exact (hout l θ hθ).1
    | inr l => exact (hout l θ hθ).2
  have hdisk : closedBall (0 : ℂ) r ⊆ disk := by
    intro w hw
    have hh : ‖w‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hw
    exact mem_disk.mpr (hh.trans_lt hr₁)
  have heq : EqOn (fun w => -(w ^ n) * pairedVelocity C G n p w *
      spatialDeriv k n (diskFunction p) w)
      (fun w => -(w ^ n) *
        (∑ l, ∫ θ in Icc 0 (2 * Real.pi), ρ l θ * ContourProjector.kernel k w (src l θ)) *
          (P.eval w⁻¹ + g w)) (sphere 0 r) := by
    intro w hw
    have hwNorm : ‖w‖ = r := by simpa [mem_sphere, dist_zero_right] using hw
    have hw0 : w ≠ 0 := fun e => hr.ne' (by simpa [e] using hwNorm.symm)
    have haway (l : σ) (z : sphere (C l).center (C l).radius) : w ≠ (z : ℂ) := hwa w hw l z
    dsimp only
    rw [hsplit w (hdisk (sphere_subset_closedBall hw)) hw0,
      pairedVelocity_eq_density G hs hk hkc hw0 haway (hwr w hw)]
    simp only [Fintype.sum_sum_type, src, ρ, P, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  change extract r j _ = _
  rw [extract_phase_response_eq_angular p hn hr hr₁, extract_congr hr j heq]
  have h := extract_finite_density_lower Finset.univ hr hj k src ρ
    (fun l _ => hsrc l) (fun l _ => hρ l) (fun l _ => hout' l) P
    (negativeSpatial_eval_zero _ _ _) (negativeSpatial_natDegree _ _ _) (hg.differentiableOn.mono hdisk) hg0
  simpa only [Fintype.sum_sum_type, src, ρ, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib] using h
open MeasureTheory SpatialCoefficientSplit in
open scoped ComplexConjugate in
theorem inversePolynomial_eval_as_modes {n : ℕ} (P : Polynomial ℂ)
    (hdegree : P.natDegree ≤ n) (hzero : P.eval 0 = 0) (x : ℂ) :
    P.eval x = ∑ j ∈ Finset.range n, P.coeff (n - j) * x ^ (n - j) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdegree), Finset.sum_range_succ']
  have h0 : P.coeff 0 = 0 := P.coeff_zero_eq_eval_zero.trans hzero
  simp only [h0, zero_mul, add_zero]
  rw [← Finset.sum_range_reflect (fun i => P.coeff (i + 1) * x ^ (i + 1)) n]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn := Finset.mem_range.mp hj
  rw [show n - 1 - j + 1 = n - j by omega]
theorem negativeSpatial_eq_lower_angular (k : ℂ) (n : ℕ) (f : ℂ → ℂ) {w : ℂ}
    (hw : w ≠ 0) :
    (negativeSpatial k n f).eval w⁻¹ = 2 * k * w * deriv (lowerPart n f) w := by
  let M (j : ℕ) (z : ℂ) := coeff j f * z⁻¹ ^ (n - j)
  have hM (j : ℕ) (hj : j ∈ Finset.range n) :
      HasDerivAt (M j)
        (coeff j f * (-(↑(n - j) : ℂ) * w⁻¹ ^ (n - j) / w)) w := by
    have hn : 0 < n - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    dsimp [M]
    rw [hm]
    have ht := (((hasDerivAt_id w).inv hw).pow (m + 1)).const_mul (coeff j f)
    change HasDerivAt (fun z : ℂ => coeff j f * z⁻¹ ^ (m + 1))
      (coeff j f * ((((m + 1 : ℕ) : ℂ) * w⁻¹ ^ (m + 1 - 1)) * (-1 / w ^ 2))) w at ht
    convert ht using 1
    simp only [Nat.add_sub_cancel, div_eq_mul_inv, ← inv_pow, pow_succ w⁻¹ m, pow_two w⁻¹]
    ring
  unfold lowerPart
  rw [(HasDerivAt.fun_sum hM).deriv, Finset.mul_sum, negativeSpatial, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [eval_monomial, Nat.cast_sub (Finset.mem_range.mp hj).le]
  field_simp [hw]
  ring
theorem sum_modes_integral {a b : ℝ} {src ρ : ℝ → ℂ}
    (hsrc : ContinuousOn src (Icc a b)) (hρ : ContinuousOn ρ (Icc a b))
    (h0 : ∀ θ ∈ Icc a b, src θ ≠ 0) (k w : ℂ) {n : ℕ}
    (P : Polynomial ℂ) (hP : P.eval 0 = 0) (hdeg : P.natDegree ≤ n) :
    (∑ j ∈ Finset.range n,
      (∫ θ in Icc a b, -ρ θ * (FourierProjection.negativePolynomial k (src θ) P).coeff (n - j)) *
        w⁻¹ ^ (n - j)) =
      ∫ θ in Icc a b, -ρ θ * (FourierProjection.negativePolynomial k (src θ) P).eval w⁻¹ := by
  let Q (θ : ℝ) := FourierProjection.negativePolynomial k (src θ) P
  let M (j : ℕ) (θ : ℝ) := -ρ θ * (Q θ).coeff (n - j)
  change ∑ j ∈ Finset.range n, (∫ θ in Icc a b, M j θ) * w⁻¹ ^ (n - j) = _
  simp_rw [← integral_mul_const]
  have hI (j : ℕ) : IntegrableOn (fun θ => M j θ * w⁻¹ ^ (n - j)) (Icc a b) :=
    ((hρ.neg.mul (continuousOn_negativePolynomial_coeff hsrc h0 k P _)).mul
      continuousOn_const).integrableOn_compact isCompact_Icc
  rw [← integral_finsetSum (Finset.range n) (fun j _ => hI j)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ _
  change ∑ j ∈ Finset.range n, M j θ * w⁻¹ ^ (n - j) = -ρ θ * (Q θ).eval w⁻¹
  rw [inversePolynomial_eval_as_modes _ ((negativePolynomial_natDegree _ _ P).trans hdeg)
    (FourierProjection.negativePolynomial_eval_zero hP), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [M, Q, mul_assoc]
theorem hasDerivAt_lowerPart_paired_density {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} (G : ∀ i, OnContour (C i)) {n : ℕ} (hn : n ≠ 0)
    {α : ℝ → Shape ι} {t r : ℝ} {T : Set ℝ}
    (hT : IsOpen T) (ht : t ∈ T) (hα : ContDiffOn ℝ 1 α T)
    (hODE : ∀ t ∈ T, HasDerivAt α (pairedAtomVelocity C G n (α t)) t)
    (hs : Safe C n (α t)) (hr : 0 < r) (hr₁ : r < 1)
    (F : σ → ℂ → ℂ) (htrace : ∀ i (u : sphere (C i).center (C i).radius), F i u = G i u)
    (hF : ∀ i, DifferentiableOn ℂ (F i) (closedBall (C i).center (C i).radius))
    (hrC : ∀ i, 0 < (C i).radius)
    (h0C : ∀ i, (0 : ℂ) ∉ closedBall (C i).center (C i).radius)
    (hw : ∀ w ∈ sphere (0 : ℂ) r, ∀ i, w ∉ closedBall (C i).center (C i).radius)
    (hwr : ∀ w ∈ sphere (0 : ℂ) r, ∀ i, reflect w ∉ closedBall (C i).center (C i).radius)
    (hout : ∀ i θ, θ ∈ Icc 0 (2 * Real.pi) →
      r < ‖(sourcePoint (C i) θ : ℂ)‖ ∧ r < ‖reflect (sourcePoint (C i) θ)‖)
    (w : ℂ) :
    let k := I / (2 * (n : ℂ))
    let P := negativeSpatial k n (diskFunction (α t))
    HasDerivAt (fun s => lowerPart n (diskFunction (α s)) w)
      (∑ i, ((∫ θ in Icc 0 (2 * Real.pi), -sourceWeight (C i) (G i) n (α t) k θ *
        (FourierProjection.negativePolynomial k (sourcePoint (C i) θ) P).eval w⁻¹) +
        ∫ θ in Icc 0 (2 * Real.pi), -conj (sourceWeight (C i) (G i) n (α t) k θ) *
          (FourierProjection.negativePolynomial k (reflect (sourcePoint (C i) θ)) P).eval w⁻¹)) t := by
  let k := I / (2 * (n : ℂ))
  let P := negativeSpatial k n (diskFunction (α t))
  let U (i : σ) (θ : ℝ) : ℂ := sourcePoint (C i) θ
  let R (i : σ) := sourceWeight (C i) (G i) n (α t) k
  let Q (u : ℂ) := FourierProjection.negativePolynomial k u P
  let A (i : σ) (j : ℕ) := ∫ θ in Icc 0 (2 * Real.pi), -R i θ * (Q (U i θ)).coeff (n - j)
  let B (i : σ) (j : ℕ) :=
    ∫ θ in Icc 0 (2 * Real.pi), -conj (R i θ) * (Q (reflect (U i θ))).coeff (n - j)
  have ha (w : ℂ) (hw' : w ∈ sphere 0 r) (i : σ) (z : sphere (C i).center (C i).radius) :
      w ≠ (z : ℂ) := fun he => hw w hw' i (he.symm ▸ sphere_subset_closedBall z.prop)
  have har (w : ℂ) (hw' : w ∈ sphere 0 r) (i : σ) (z : sphere (C i).center (C i).radius) :
      reflect w ≠ (z : ℂ) := fun he => hwr w hw' i (he.symm ▸ sphere_subset_closedBall z.prop)
  have hm (j : ℕ) (hj : j ∈ Finset.range n) :
      HasDerivAt (fun s => coeff j (diskFunction (α s))) (∑ i, (A i j + B i j)) t := by
    have h := hasDerivAt_coeff_paired_motion (j := j) G hT ht hα hODE hs hr hr₁
      F htrace hF hrC h0C hw hwr
    rw [extract_paired_lower_eq_sources G hn (Finset.mem_range.mp hj) hs hr hr₁ ha har hout] at h
    exact h
  have hL := HasDerivAt.fun_sum fun j hj => (hm j hj).mul_const (w⁻¹ ^ (n - j))
  change HasDerivAt (fun s => lowerPart n (diskFunction (α s)) w)
    (∑ j ∈ Finset.range n, (∑ i, (A i j + B i j)) * w⁻¹ ^ (n - j)) t at hL
  simp_rw [Finset.sum_mul, add_mul] at hL
  rw [Finset.sum_comm] at hL
  dsimp only
  convert hL using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_add_distrib]
  have hk : k ≠ 0 := div_ne_zero I_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hn))
  have hU : Continuous (U i) := continuous_circleMap _ _
  have hU0 (θ : ℝ) : U i θ ≠ 0 := (hs i (sourcePoint (C i) θ)).1
  have hUr : Continuous (fun θ => reflect (U i θ)) :=
    (continuous_star.comp hU).inv₀ (fun θ => by simpa using hU0 θ)
  have hR := continuous_sourceWeight G hs hk i
  have hRc : Continuous (fun θ => conj (R i θ)) := continuous_star.comp hR
  have hA := sum_modes_integral hU.continuousOn hR.continuousOn (fun θ _ => hU0 θ) k w P
    (negativeSpatial_eval_zero _ _ _) (negativeSpatial_natDegree _ _ _)
    (a := 0) (b := 2 * Real.pi)
  have hB := sum_modes_integral hUr.continuousOn hRc.continuousOn
    (fun θ _ => inv_ne_zero (by simpa using hU0 θ)) k w P
    (negativeSpatial_eval_zero _ _ _) (negativeSpatial_natDegree _ _ _)
    (a := 0) (b := 2 * Real.pi)
  exact (congrArg₂ (· + ·) hA hB).symm
end Krzyz.PhysicalLowerFourier

end
end Source_Krzyz_PhysicalLowerFourier

-- Source file: Krzyz/FourierDefectMotion.lean
section Source_Krzyz_FourierDefectMotion

noncomputable section
namespace Krzyz.FourierDefectMotion
open Complex ContourReflection
open scoped ComplexConjugate
def sharp (Q : ℂ → ℂ) (w : ℂ) : ℂ := conj (Q (reflect w))
theorem sharp_paired (Q : ℂ → ℂ) (w : ℂ) : sharp (paired Q) w = paired Q w := by
  simp [sharp, paired, reflect, map_inv₀, add_comm]
def V (A : ℝ → ℝ) (L : ℝ → ℂ → ℂ) (t : ℝ) (w : ℂ) : ℂ :=
  (A t : ℂ) + L t w + sharp (L t) w
def Y (L : ℝ → ℂ → ℂ) (t : ℝ) (w : ℂ) : ℂ :=
  (sharp (L t) w - L t w) / I
def Yspatial (Lz : ℂ → ℂ) (w : ℂ) : ℂ := (sharp Lz w - Lz w) / I
end Krzyz.FourierDefectMotion

end
end Source_Krzyz_FourierDefectMotion

-- Source file: Krzyz/PhysicalYFourier.lean
section Source_Krzyz_PhysicalYFourier

noncomputable section
namespace Krzyz.PhysicalYFourier
open Complex Metric Set MeasureTheory Polynomial AtomMotion ContourAtomMotion ContourReflection
open ActualCoefficientVariation SpatialCoefficientSplit CoefficientProjectionFlow
open PhysicalObjectiveResidue FourierDefectMotion PhysicalLowerFourier
open scoped ComplexConjugate ContDiff
def jointProject {σ : Type*} [Fintype σ] (C : σ → Contour) (F : σ → ℂ → ℂ)
    (d H : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∑ i, (MeromorphicProjector.project (C i).center (C i).radius (fun u => F i u / d u * H u) w +
    conj (MeromorphicProjector.project (C i).center (C i).radius
      (fun u => F i u / d u * sharp H u) (reflect w)))
def jointResidue {σ : Type*} [Fintype σ] (C : σ → Contour) (F : σ → ℂ → ℂ)
    (d H : ℂ → ℂ) : ℂ :=
  ∑ i, (response (C i) (F i) d H - conj (response (C i) (F i) d (sharp H)))
theorem source_kernel_eq_project {ι : Type*} [Fintype ι] (c : Contour)
    (G : OnContour c) (n : ℕ) (p : Shape ι) {k w : ℂ} (hk : k ≠ 0) (F H : ℂ → ℂ)
    (htrace : ∀ u : sphere c.center c.radius, F u = G u)
    (h0 : ∀ u : sphere c.center c.radius, (u : ℂ) ≠ 0)
    (hw : ∀ u : sphere c.center c.radius, w ≠ (u : ℂ)) :
    (∫ θ in Icc 0 (2 * Real.pi), sourceWeight c G n p k θ *
      ContourProjector.kernel k w (sourcePoint c θ) * H (sourcePoint c θ)) =
    MeromorphicProjector.project c.center c.radius (fun u => F u / phaseDeriv n p u * H u) w := by
  let K (u : ℂ) := ContourProjector.kernel k w u
  have he := source_integral_eq_circle c G n p hk F (fun u => K u * H u) htrace
  have hcircle : (∮ u in C(c.center, c.radius), (F u / phaseDeriv n p u) * (K u * H u) / u) =
    ∮ u in C(c.center, c.radius), (2 * k) *
      (MeromorphicProjector.differentialKernel w u * (F u / phaseDeriv n p u * H u)) := by
    apply circleIntegral.integral_congr c.nonneg
    intro u hu
    dsimp [K]
    rw [← MeromorphicProjector.differentialKernel_eq hk (h0 ⟨u, hu⟩) (hw ⟨u, hu⟩)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp [hk]
  have ha (θ : ℝ) : sourceWeight c G n p k θ * (K (sourcePoint c θ) * H (sourcePoint c θ)) =
      sourceWeight c G n p k θ * K (sourcePoint c θ) * H (sourcePoint c θ) := by ring
  simp_rw [ha] at he
  unfold MeromorphicProjector.project
  change _ = (∮ u in C(c.center, c.radius), MeromorphicProjector.differentialKernel w u *
    (F u / phaseDeriv n p u * H u)) / (2 * (Real.pi : ℂ) * I)
  rw [hcircle, circleIntegral.integral_const_mul] at he
  rw [div_eq_inv_mul]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hk)
  convert he using 1
  ring
theorem reflected_away {w u : ℂ} (h : reflect w ≠ u) : w ≠ reflect u := by
  intro e
  apply h
  simp [e, ContourReflection.reflect, map_inv₀]
open FourierProjection ContourProjector in
theorem integrated_negative_formula_away {a b : ℝ} {κ w : ℂ} (hw : w ≠ 0) (P : Polynomial ℂ)
    {src ρ : ℝ → ℂ} (hsrc : ContinuousOn src (Icc a b)) (hρ : ContinuousOn ρ (Icc a b))
    (hu0 : ∀ θ ∈ Icc a b, src θ ≠ 0) (hwu : ∀ θ ∈ Icc a b, w ≠ src θ) :
    (∫ θ in Icc a b, -ρ θ * (negativePolynomial κ (src θ) P).eval w⁻¹) =
      -(∫ θ in Icc a b, ρ θ * kernel κ w (src θ)) * P.eval w⁻¹ +
        (∫ θ in Icc a b, ρ θ * kernel κ w (src θ) * P.eval (src θ)⁻¹) -
        κ * (∫ θ in Icc a b, ρ θ * P.eval (src θ)⁻¹) := by
  let c (θ : ℝ) := ρ θ * kernel κ w (src θ)
  let p (θ : ℝ) := P.eval (src θ)⁻¹
  have hp : ContinuousOn p (Icc a b) :=
    P.continuous.comp_continuousOn (hsrc.inv₀ hu0)
  have hk : ContinuousOn (fun θ => kernel κ w (src θ)) (Icc a b) := by
    unfold ContourProjector.kernel
    exact (continuousOn_const.mul (continuousOn_const.add hsrc)).div
      (continuousOn_const.sub hsrc) (fun θ hθ => sub_ne_zero.mpr (hwu θ hθ))
  have hc : ContinuousOn c (Icc a b) := hρ.mul hk
  have h1 : IntegrableOn (fun θ => -c θ * P.eval w⁻¹) (Icc a b) :=
    (hc.neg.mul continuousOn_const).integrableOn_compact isCompact_Icc
  have h2 : IntegrableOn (fun θ => c θ * p θ) (Icc a b) :=
    (hc.mul hp).integrableOn_compact isCompact_Icc
  have h3 : IntegrableOn (fun θ => κ * (ρ θ * p θ)) (Icc a b) :=
    (continuousOn_const.mul (hρ.mul hp)).integrableOn_compact isCompact_Icc
  have hEq : EqOn (fun θ => -ρ θ * (negativePolynomial κ (src θ) P).eval w⁻¹)
      (fun θ => (-c θ * P.eval w⁻¹ + c θ * p θ) - κ * (ρ θ * p θ)) (Icc a b) := by
    intro θ hθ
    dsimp only [c, p]
    rw [negativePolynomial_eval (hu0 θ hθ) hw (hwu θ hθ)]
    ring
  have hs : (∫ θ in Icc a b, (-c θ * P.eval w⁻¹ + c θ * p θ) - κ * (ρ θ * p θ)) =
      (∫ θ in Icc a b, -c θ * P.eval w⁻¹ + c θ * p θ) -
        ∫ θ in Icc a b, κ * (ρ θ * p θ) := integral_sub (h1.add h2) h3
  rw [setIntegral_congr_fun measurableSet_Icc hEq, hs, integral_add h1 h2,
    integral_mul_const, integral_neg, integral_const_mul]
theorem conj_cotangent_reflect {w u k : ℂ} (hw : w ≠ 0) (hu : u ≠ 0)
    (hne : reflect w ≠ u) (hk : conj k = -k) :
    conj (ContourProjector.kernel k (reflect w) u) =
      ContourProjector.kernel k w (reflect u) := by
  have hu' : conj u ≠ 0 := by simpa using hu
  have hwu : w * conj u - 1 ≠ 0 := by
    intro h
    apply hne
    have he : w * conj u = 1 := sub_eq_zero.mp h
    have he' : conj w * u = 1 := by
      simpa only [map_mul, Complex.conj_conj, map_one] using congrArg (conj : ℂ → ℂ) he
    exact inv_eq_of_mul_eq_one_right he'
  have h1 : w⁻¹ + conj u = (1 + w * conj u) / w := by field_simp
  have h2 : w⁻¹ - conj u = -(w * conj u - 1) / w := by field_simp; ring
  have h3 : w + (conj u)⁻¹ = (w * conj u + 1) / conj u := by field_simp
  have h4 : w - (conj u)⁻¹ = (w * conj u - 1) / conj u := by field_simp
  simp only [ContourProjector.kernel, ContourReflection.reflect, map_div₀, map_mul, map_add, map_sub, map_inv₀,
    Complex.conj_conj, hk, h1, h2, h3, h4]
  field_simp [hwu]
  ring
theorem paired_three_terms_single {ι : Type*} [Fintype ι] (c : Contour)
    (G : OnContour c) (n : ℕ) (p : Shape ι) {k w : ℂ} (hk : k ≠ 0)
    (hkc : conj k = -k) (hw0 : w ≠ 0)
    (F : ℂ → ℂ) (htrace : ∀ u : sphere c.center c.radius, F u = G u)
    (h0 : ∀ u : sphere c.center c.radius, (u : ℂ) ≠ 0)
    (hw : ∀ u : sphere c.center c.radius, w ≠ (u : ℂ))
    (hwr : ∀ u : sphere c.center c.radius, reflect w ≠ (u : ℂ))
    (hρ : Continuous (sourceWeight c G n p k))
    (P : Polynomial ℂ) :
    let U := fun θ : ℝ => (sourcePoint c θ : ℂ)
    let R := sourceWeight c G n p k
    let H := fun u : ℂ => P.eval u⁻¹
    let K := ContourProjector.kernel k w
    ((∫ θ in Icc 0 (2 * Real.pi), -R θ * (FourierProjection.negativePolynomial k (U θ) P).eval w⁻¹) +
      ∫ θ in Icc 0 (2 * Real.pi), -conj (R θ) *
        (FourierProjection.negativePolynomial k (reflect (U θ)) P).eval w⁻¹) =
      -((∫ θ in Icc 0 (2 * Real.pi), R θ * K (U θ)) +
        ∫ θ in Icc 0 (2 * Real.pi), conj (R θ) * K (reflect (U θ))) * H w +
      (MeromorphicProjector.project c.center c.radius (fun u => F u / phaseDeriv n p u * H u) w +
        conj (MeromorphicProjector.project c.center c.radius
          (fun u => F u / phaseDeriv n p u * sharp H u) (reflect w))) -
      (response c F (phaseDeriv n p) H - conj (response c F (phaseDeriv n p) (sharp H))) / 2 := by
  dsimp only
  let U := fun θ : ℝ => (sourcePoint c θ : ℂ)
  let R := sourceWeight c G n p k
  let H := fun u : ℂ => P.eval u⁻¹
  let K := ContourProjector.kernel k w
  let J := Icc 0 (2 * Real.pi)
  have hU : Continuous U := continuous_circleMap _ _
  have hUr : Continuous (fun θ => reflect (U θ)) :=
    (continuous_star.comp hU).inv₀ (fun θ => by simpa using h0 (sourcePoint c θ))
  have hρr : Continuous (fun θ => conj (R θ)) := continuous_star.comp hρ
  rw [integrated_negative_formula_away hw0 P hU.continuousOn hρ.continuousOn
    (fun θ _ => h0 (sourcePoint c θ)) (fun θ _ => hw (sourcePoint c θ)),
    integrated_negative_formula_away hw0 P hUr.continuousOn
      hρr.continuousOn
      (fun θ _ => inv_ne_zero (by simpa using h0 (sourcePoint c θ)))
      (fun θ _ => reflected_away (hwr (sourcePoint c θ)))]
  have hp : (∫ θ in J, R θ * K (U θ) * H (U θ)) =
      MeromorphicProjector.project c.center c.radius (fun u => F u / phaseDeriv n p u * H u) w :=
    source_kernel_eq_project c G n p hk F H htrace h0 hw
  have hp' : (∫ θ in J, R θ * ContourProjector.kernel k (reflect w) (U θ) * sharp H (U θ)) =
      MeromorphicProjector.project c.center c.radius
        (fun u => F u / phaseDeriv n p u * sharp H u) (reflect w) :=
    source_kernel_eq_project c G n p hk F (sharp H) htrace h0 hwr
  have hP : (∫ θ in J, conj (R θ) * K (reflect (U θ)) * H (reflect (U θ))) =
      conj (∫ θ in J, R θ * ContourProjector.kernel k (reflect w) (U θ) * sharp H (U θ)) := by
    rw [← integral_conj]
    apply setIntegral_congr_fun measurableSet_Icc
    intro θ _
    simp only [map_mul, sharp, Complex.conj_conj]
    rw [conj_cotangent_reflect hw0 (h0 (sourcePoint c θ)) (hwr (sourcePoint c θ)) hkc]
  have hc := source_integral_eq_circle c G n p hk F H htrace
  have hc' := source_integral_eq_circle c G n p hk F (sharp H) htrace
  have hC : (∫ θ in J, conj (R θ) * H (reflect (U θ))) =
      conj (∫ θ in J, R θ * sharp H (U θ)) := by
    rw [← integral_conj]
    apply setIntegral_congr_fun measurableSet_Icc
    intro θ _
    simp [sharp]
  have hr' := congrArg (conj : ℂ → ℂ) hc'
  change (2 * k) * (∫ θ in J, R θ * H (U θ)) = response c F (phaseDeriv n p) H at hc
  change conj ((2 * k) * (∫ θ in J, R θ * sharp H (U θ))) =
    conj (response c F (phaseDeriv n p) (sharp H)) at hr'
  simp only [map_mul, map_ofNat, hkc] at hr'
  change -_ * _ + (∫ θ in J, R θ * K (U θ) * H (U θ)) -
    k * (∫ θ in J, R θ * H (U θ)) +
    (-_ * _ + (∫ θ in J, conj (R θ) * K (reflect (U θ)) * H (reflect (U θ))) -
      k * (∫ θ in J, conj (R θ) * H (reflect (U θ)))) = _
  rw [hP, hp, hp', hC, ← hc, ← hr']
  ring
theorem hasDerivAt_lowerPart_paired_motion {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} (G : ∀ i, OnContour (C i)) {n : ℕ} (hn : n ≠ 0)
    {α : ℝ → Shape ι} {t r : ℝ} {T : Set ℝ}
    (hT : IsOpen T) (ht : t ∈ T) (hα : ContDiffOn ℝ 1 α T)
    (hODE : ∀ t ∈ T, HasDerivAt α (pairedAtomVelocity C G n (α t)) t)
    (hs : Safe C n (α t)) (hr : 0 < r) (hr₁ : r < 1)
    (F : σ → ℂ → ℂ) (htrace : ∀ i (u : sphere (C i).center (C i).radius), F i u = G i u)
    (hF : ∀ i, DifferentiableOn ℂ (F i) (closedBall (C i).center (C i).radius))
    (hrC : ∀ i, 0 < (C i).radius)
    (h0C : ∀ i, (0 : ℂ) ∉ closedBall (C i).center (C i).radius)
    (hw : ∀ w ∈ sphere (0 : ℂ) r, ∀ i, w ∉ closedBall (C i).center (C i).radius)
    (hwr : ∀ w ∈ sphere (0 : ℂ) r, ∀ i, reflect w ∉ closedBall (C i).center (C i).radius)
    (hout : ∀ i θ, θ ∈ Icc 0 (2 * Real.pi) →
      r < ‖(sourcePoint (C i) θ : ℂ)‖ ∧ r < ‖reflect (sourcePoint (C i) θ)‖)
    {w : ℂ} (hw0 : w ≠ 0)
    (hwa : ∀ i (u : sphere (C i).center (C i).radius), w ≠ (u : ℂ))
    (hwra : ∀ i (u : sphere (C i).center (C i).radius), reflect w ≠ (u : ℂ)) :
    let H := fun u : ℂ => (negativeSpatial (I / (2 * (n : ℂ))) n (diskFunction (α t))).eval u⁻¹
    let d := phaseDeriv n (α t)
    HasDerivAt (fun s => lowerPart n (diskFunction (α s)) w)
      (-pairedVelocity C G n (α t) w * H w + jointProject C F d H w - jointResidue C F d H / 2) t := by
  dsimp only
  let k := I / (2 * (n : ℂ))
  let P := negativeSpatial k n (diskFunction (α t))
  have hk : k ≠ 0 := div_ne_zero I_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hn))
  have hkc : conj k = -k := by simp [k, map_div₀, map_ofNat, neg_div]
  have h := hasDerivAt_lowerPart_paired_density G hn hT ht hα hODE hs hr hr₁ F
    htrace hF hrC h0C hw hwr hout w
  dsimp only at h
  rw [pairedVelocity_eq_density G hs hk hkc hw0 hwa hwra]
  convert h using 1
  simp only [jointProject, jointResidue, ← Finset.sum_neg_distrib, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (paired_three_terms_single (C i) (G i) n (α t) hk hkc hw0 (F i) (htrace i)
    (fun u => (hs i u).1) (hwa i) (hwra i) (continuous_sourceWeight G hs hk i) P).symm
theorem sharp_sharp (H : ℂ → ℂ) (z : ℂ) : sharp (sharp H) z = H z := by
  simp [sharp, ContourReflection.reflect, map_inv₀]
theorem sharp_Yspatial (H : ℂ → ℂ) : sharp (Yspatial H) = Yspatial H := by
  funext z
  unfold Yspatial
  change conj ((sharp H (reflect z) - H (reflect z)) / I) = _
  rw [map_div₀, map_sub, Complex.conj_I, show conj (sharp H (reflect z)) = H z from sharp_sharp H z]
  change (H z - sharp H z) / -I = (sharp H z - H z) / I
  ring
theorem source_project_Yspatial (c : Contour) {F d H : ℂ → ℂ} {w : ℂ}
    (h0 : (0 : ℂ) ∉ sphere c.center c.radius) (hw : w ∉ sphere c.center c.radius)
    (hF : ContinuousOn (fun u => F u / d u) (sphere c.center c.radius))
    (hH : ContinuousOn H (sphere c.center c.radius))
    (hsH : ContinuousOn (sharp H) (sphere c.center c.radius)) :
    MeromorphicProjector.project c.center c.radius (fun u => F u / d u * Yspatial H u) w =
      (MeromorphicProjector.project c.center c.radius (fun u => F u / d u * sharp H u) w -
        MeromorphicProjector.project c.center c.radius (fun u => F u / d u * H u) w) / I := by
  let K := MeromorphicProjector.differentialKernel w
  have hK : ContinuousOn K (sphere c.center c.radius) := by
    unfold K MeromorphicProjector.differentialKernel
    have hsub : ContinuousOn (fun u : ℂ => w - u) (sphere c.center c.radius) :=
      continuousOn_const.sub continuousOn_id
    have hmul : ContinuousOn (fun u : ℂ => 2 * u) (sphere c.center c.radius) :=
      continuousOn_const.mul continuousOn_id
    exact (hsub.inv₀ fun u hu => sub_ne_zero.mpr fun e => hw (e.symm ▸ hu)).add
      (hmul.inv₀ fun u hu => mul_ne_zero (by norm_num) (fun e => h0 (e ▸ hu)))
  have h1 : CircleIntegrable (fun u => K u * (F u / d u * sharp H u)) c.center c.radius :=
    (hK.mul (hF.mul hsH)).circleIntegrable c.nonneg
  have h2 : CircleIntegrable (fun u => K u * (F u / d u * H u)) c.center c.radius :=
    (hK.mul (hF.mul hH)).circleIntegrable c.nonneg
  have he (u : ℂ) : K u * (F u / d u * Yspatial H u) =
      I⁻¹ * (K u * (F u / d u * sharp H u) - K u * (F u / d u * H u)) := by
    unfold Yspatial
    ring
  unfold MeromorphicProjector.project
  change (∮ u in C(c.center, c.radius), K u * (F u / d u * Yspatial H u)) / _ = _
  simp_rw [he]
  rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub h1 h2]
  ring
theorem jointProject_Yspatial {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} (G : ∀ i, OnContour (C i)) {n : ℕ} {p : Shape ι}
    (hs : Safe C n p) (F : σ → ℂ → ℂ)
    (htrace : ∀ i (u : sphere (C i).center (C i).radius), F i u = G i u)
    {H : ℂ → ℂ} {w : ℂ}
    (hwa : ∀ i (u : sphere (C i).center (C i).radius), w ≠ (u : ℂ))
    (hwra : ∀ i (u : sphere (C i).center (C i).radius), reflect w ≠ (u : ℂ))
    (hH : ∀ i, ContinuousOn H (sphere (C i).center (C i).radius))
    (hsH : ∀ i, ContinuousOn (sharp H) (sphere (C i).center (C i).radius)) :
    jointProject C F (phaseDeriv n p) (Yspatial H) w =
      (conj (jointProject C F (phaseDeriv n p) H (reflect w)) -
        jointProject C F (phaseDeriv n p) H w) / I := by
  simp only [jointProject, sharp_Yspatial, map_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have h0 : (0 : ℂ) ∉ sphere (C i).center (C i).radius := fun hz => (hs i ⟨0,hz⟩).1 rfl
  have hF : ContinuousOn (fun u => F i u / phaseDeriv n p u) (sphere (C i).center (C i).radius) := by
    rw [continuousOn_iff_continuous_restrict]
    exact ((G i).continuous.mul (Ring.inverse (phaseMap (C i) n p)).continuous).congr fun z => by
      simp [htrace i z, div_eq_mul_inv, phaseMap_inverse_apply_of_safe hs i z]
  rw [source_project_Yspatial _ h0 (fun h => hwa i ⟨w,h⟩ rfl) hF (hH i) (hsH i),
    source_project_Yspatial _ h0 (fun h => hwra i ⟨reflect w,h⟩ rfl) hF (hH i) (hsH i)]
  simp only [map_div₀, Complex.conj_I, map_sub, map_add, Complex.conj_conj,
    show reflect (reflect w) = w by simp [ContourReflection.reflect, map_inv₀]]
  ring
theorem hasDerivAt_Y_paired_motion {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} (G : ∀ i, OnContour (C i)) {n : ℕ} (hn : n ≠ 0)
    {α : ℝ → Shape ι} {t r : ℝ} {T : Set ℝ}
    (hT : IsOpen T) (ht : t ∈ T) (hα : ContDiffOn ℝ 1 α T)
    (hODE : ∀ t ∈ T, HasDerivAt α (pairedAtomVelocity C G n (α t)) t)
    (hs : Safe C n (α t)) (hr : 0 < r) (hr₁ : r < 1)
    (F : σ → ℂ → ℂ) (htrace : ∀ i (u : sphere (C i).center (C i).radius), F i u = G i u)
    (hF : ∀ i, DifferentiableOn ℂ (F i) (closedBall (C i).center (C i).radius))
    (hrC : ∀ i, 0 < (C i).radius)
    (h0C : ∀ i, (0 : ℂ) ∉ closedBall (C i).center (C i).radius)
    (hw : ∀ w ∈ sphere (0 : ℂ) r, ∀ i, w ∉ closedBall (C i).center (C i).radius)
    (hwr : ∀ w ∈ sphere (0 : ℂ) r, ∀ i, reflect w ∉ closedBall (C i).center (C i).radius)
    (hout : ∀ i θ, θ ∈ Icc 0 (2 * Real.pi) →
      r < ‖(sourcePoint (C i) θ : ℂ)‖ ∧ r < ‖reflect (sourcePoint (C i) θ)‖)
    {w : ℂ} (hw0 : w ≠ 0)
    (hwa : ∀ i (u : sphere (C i).center (C i).radius), w ≠ (u : ℂ))
    (hwra : ∀ i (u : sphere (C i).center (C i).radius), reflect w ≠ (u : ℂ)) :
    let H := fun u : ℂ => (negativeSpatial (I / (2 * (n : ℂ))) n (diskFunction (α t))).eval u⁻¹
    let J := Yspatial H
    let d := phaseDeriv n (α t)
    HasDerivAt (fun s => Y (fun x => lowerPart n (diskFunction (α x))) s w)
      (-pairedVelocity C G n (α t) w * J w + jointProject C F d J w +
        (jointResidue C F d H - conj (jointResidue C F d H)) / (2 * I)) t := by
  dsimp only
  let P := negativeSpatial (I / (2 * (n : ℂ))) n (diskFunction (α t))
  let H := fun u : ℂ => P.eval u⁻¹
  let d := phaseDeriv n (α t)
  have h := hasDerivAt_lowerPart_paired_motion G hn hT ht hα hODE hs hr hr₁ F htrace hF hrC
    h0C hw hwr hout hw0 hwa hwra
  have href : reflect (reflect w) = w := by simp [ContourReflection.reflect, map_inv₀]
  have h' := hasDerivAt_lowerPart_paired_motion G hn hT ht hα hODE hs hr hr₁ F htrace hF hrC
    h0C hw hwr hout (by simp [ContourReflection.reflect, hw0]) hwra (by simpa only [href] using hwa)
  have hc := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t h'
  have hy := (hc.sub h).div_const I
  change HasDerivAt (fun s => Y (fun x => lowerPart n (diskFunction (α x))) s w)
    ((conj (-pairedVelocity C G n (α t) (reflect w) * H (reflect w) +
      jointProject C F d H (reflect w) - jointResidue C F d H / 2) -
      (-pairedVelocity C G n (α t) w * H w + jointProject C F d H w - jointResidue C F d H / 2)) / I) t at hy
  have hH (i : σ) : ContinuousOn H (sphere (C i).center (C i).radius) :=
    P.continuous.comp_continuousOn (continuousOn_id.inv₀ fun u hu => (hs i ⟨u, hu⟩).1)
  have hsH (i : σ) : ContinuousOn (sharp H) (sphere (C i).center (C i).radius) := by
    have hr : ContinuousOn (fun u : ℂ => reflect u) (sphere (C i).center (C i).radius) :=
      continuous_star.continuousOn.inv₀ fun u hu => by simpa using (hs i ⟨u,hu⟩).1
    exact continuous_star.comp_continuousOn (P.continuous.comp_continuousOn
      (hr.inv₀ fun u hu => by simp [ContourReflection.reflect, (hs i ⟨u, hu⟩).1]))
  change HasDerivAt _ (-pairedVelocity C G n (α t) w * Yspatial H w +
    jointProject C F d (Yspatial H) w +
      (jointResidue C F d H - conj (jointResidue C F d H)) / (2 * I)) t
  rw [jointProject_Yspatial G hs F htrace hwa hwra hH hsH]
  convert hy using 1
  have hv : conj (pairedVelocity C G n (α t) (reflect w)) = pairedVelocity C G n (α t) w :=
    sharp_paired _ w
  simp only [map_sub, map_add, map_mul, map_neg, map_div₀, map_ofNat, hv, Yspatial, sharp]
  ring
theorem Yspatial_eq_angular (n : ℕ) (f : ℂ → ℂ) {k w : ℂ}
    (hkc : conj k = -k) (hw : w ≠ 0) :
    let H := fun u : ℂ => (negativeSpatial k n f).eval u⁻¹
    Yspatial H w = 2 * k * w * deriv (fun z => (sharp (lowerPart n f) z - lowerPart n f z) / I) w := by
  dsimp only
  let H := fun u : ℂ => (negativeSpatial k n f).eval u⁻¹
  let G := fun z : ℂ => ∑ j ∈ Finset.range n, conj (coeff j f) * z ^ (n - j)
  have hG : sharp (lowerPart n f) = G := by
    funext z
    simp [G, sharp, lowerPart, ContourReflection.reflect, map_sum]
  have hGD : HasDerivAt G
      (∑ j ∈ Finset.range n, conj (coeff j f) * ((n - j : ℕ) : ℂ) * w ^ (n - j - 1)) w := by
    unfold G
    exact HasDerivAt.fun_sum fun j _ => by
      simpa only [mul_assoc] using (hasDerivAt_pow (n - j) w).const_mul (conj (coeff j f))
  have hL : DifferentiableAt ℂ (lowerPart n f) w := by
    unfold lowerPart
    exact DifferentiableAt.fun_sum fun j _ => (differentiableAt_const _).mul
      ((differentiableAt_id.inv hw).pow _)
  have hsH : sharp H w = 2 * k * w * deriv G w := by
    change conj ((negativeSpatial k n f).eval (reflect w)⁻¹) = _
    rw [negativeSpatial, eval_finsetSum, map_sum, hGD.deriv, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [eval_monomial]
    simp only [map_mul, map_sub, map_ofNat, map_natCast, hkc, ContourReflection.reflect, inv_inv, map_pow, Complex.conj_conj]
    have hjn := Finset.mem_range.mp hj
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.sub_pos_of_lt hjn).ne')
    have hcast : ((j : ℂ) - n) = -((n - j : ℕ) : ℂ) := by
      rw [Nat.cast_sub hjn.le]
      ring
    rw [hcast, hm, Nat.succ_sub_one, pow_succ]
    ring
  have hD : deriv (fun z => (G z - lowerPart n f z) / I) w =
      (deriv G w - deriv (lowerPart n f) w) / I :=
    ((hGD.differentiableAt.hasDerivAt.sub hL.hasDerivAt).div_const I).deriv
  change (sharp H w - H w) / I = _
  have hLz : H w = 2 * k * w * deriv (lowerPart n f) w :=
    negativeSpatial_eq_lower_angular k n f hw
  rw [hG, hD, hsH, hLz]
  ring
end Krzyz.PhysicalYFourier

end
end Source_Krzyz_PhysicalYFourier

-- Source file: Krzyz/PhysicalFourierMixed.lean
section Source_Krzyz_PhysicalFourierMixed

noncomputable section
namespace Krzyz.PhysicalFourierMixed
open Complex AtomMotion SpatialCoefficientSplit PhysicalLowerFourier
open FourierDefectMotion MovingQuotientJets PhysicalObjectiveJets
open AtomicQuotientJets Filter Set
open scoped ComplexConjugate ContDiff Topology
theorem timeDeriv_separated {κ : Type*} (s : Finset κ)
    (a : κ → ℝ → ℂ) (b : κ → ℂ → ℂ) (t : ℝ) (j : ℕ)
    (ha : ∀ i ∈ s, ContDiffAt ℝ j (a i) t) (w : ℂ) :
    timeDeriv (fun u z => ∑ i ∈ s, a i u * b i z) t j w =
      ∑ i ∈ s, iteratedDeriv j (a i) t * b i w := by
  unfold timeDeriv
  have h (i : κ) (hi : i ∈ s) : ContDiffAt ℝ j (fun u => a i u * b i w) t :=
    (ha i hi).mul contDiffAt_const
  rw [iteratedDeriv_fun_sum h]
  apply Finset.sum_congr rfl
  intro i _
  exact iteratedDeriv_mul_const_field (a i) (b i w)
def modes (n : ℕ) : Finset (Bool × ℕ) :=
  Finset.univ.product (Finset.range n)
def weight {ι : Type*} [Fintype ι] (α : ℝ → Shape ι)
    (i : Bool × ℕ) (t : ℝ) : ℂ :=
  if i.1 then conj (coeff i.2 (diskFunction (α t))) / I
  else -coeff i.2 (diskFunction (α t)) / I
def basis (n : ℕ) (i : Bool × ℕ) (w : ℂ) : ℂ :=
  if i.1 then w^(n-i.2) else w⁻¹^(n-i.2)
theorem Y_eq_sum {ι : Type*} [Fintype ι] (α : ℝ → Shape ι)
    (n : ℕ) :
    Y (fun u => lowerPart n (diskFunction (α u))) =
      fun t w => ∑ i ∈ modes n, weight α i t * basis n i w := by
  funext t w
  have hsharp : sharp (lowerPart n (diskFunction (α t))) w =
      ∑ l ∈ Finset.range n, conj (coeff l (diskFunction (α t))) * w^(n-l) := by
    simp [sharp, lowerPart, ContourReflection.reflect]
  have hp (l : ℕ) : weight α (true, l) t * basis n (true, l) w =
      (conj (coeff l (diskFunction (α t))) * w^(n-l)) / I := by
    change (conj (coeff l (diskFunction (α t))) / I) * w^(n-l) = _
    rw [mul_div_right_comm]
  have hm (l : ℕ) : weight α (false, l) t * basis n (false, l) w =
      -((coeff l (diskFunction (α t)) * w⁻¹^(n-l)) / I) := by
    change (-coeff l (diskFunction (α t)) / I) * w⁻¹^(n-l) = _
    rw [neg_div, neg_mul, mul_div_right_comm]
  have hpairs : (∑ i ∈ modes n, weight α i t * basis n i w) =
      ∑ b : Bool, ∑ i ∈ Finset.range n, weight α (b,i) t * basis n (b,i) w :=
    Finset.sum_product (Finset.univ : Finset Bool) (Finset.range n)
      (fun i => weight α i t * basis n i w)
  rw [Y, hsharp, lowerPart, hpairs, Fintype.sum_bool, sub_div,
    Finset.sum_div, Finset.sum_div]
  simp only [hp, hm, Finset.sum_neg_distrib, sub_eq_add_neg]
theorem smooth_weight {ι : Type*} [Fintype ι] {α : ℝ → Shape ι}
    {t : ℝ} (hα : ContDiffAt ℝ ∞ α t) (i : Bool × ℕ) :
    ContDiffAt ℝ ∞ (weight α i) t := by
  have ha := (AtomicCoefficientSmooth.contDiff_coeff_diskFunction (ι := ι) i.2).contDiffAt.comp t hα
  have hc : ContDiffAt ℝ ∞ (fun u => conj (coeff i.2 (diskFunction (α u)))) t :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp t ha
  rcases i with ⟨b, i⟩
  cases b
  · exact ha.neg.div_const I
  · exact hc.div_const I
theorem analyticAt_basis (n : ℕ) (i : Bool × ℕ) {w : ℂ} (hw : w ≠ 0) :
    AnalyticAt ℂ (basis n i) w := by
  rcases i with ⟨b, i⟩
  have hid : AnalyticAt ℂ (fun z : ℂ => z) w := analyticAt_id
  cases b
  · exact (hid.inv hw).pow (n-i)
  · exact hid.pow (n-i)
theorem analyticAt_Y {ι : Type*} [Fintype ι] (n : ℕ)
    (α : ℝ → Shape ι) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    AnalyticAt ℂ (Y (fun u => lowerPart n (diskFunction (α u))) t) w := by
  rw [Y_eq_sum α n]
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul (analyticAt_basis n i hw)
theorem angular_timeDeriv_Y {ι : Type*} [Fintype ι] (n : ℕ)
    {α : ℝ → Shape ι} {t : ℝ} (hα : ContDiffAt ℝ ∞ α t)
    (j : ℕ) {w : ℂ} (hw : w ≠ 0) :
    2 * (I / (2 * (n : ℂ))) * w *
        deriv (timeDeriv (Y (fun u => lowerPart n (diskFunction (α u)))) t j) w =
      timeDeriv (fun u => Yspatial (lowerMultiplier n (α u))) t j w := by
  let k : ℂ := I / (2 * (n : ℂ))
  let M : ℂ := 2 * k * w
  have hkc : conj k = -k := by simp [k, map_div₀, map_ofNat, neg_div]
  have ha (i : Bool × ℕ) (_ : i ∈ modes n) : ContDiffAt ℝ j (weight α i) t :=
    contDiffAt_infty.mp (smooth_weight hα i) j
  have hd (i : Bool × ℕ) := (analyticAt_basis n i hw).differentiableAt.hasDerivAt
  have hsum (a : Bool × ℕ → ℂ) :
      HasDerivAt (fun z => ∑ i ∈ modes n, a i * basis n i z)
        (∑ i ∈ modes n, a i * deriv (basis n i) w) w :=
    HasDerivAt.fun_sum fun i _ => (hd i).const_mul (a i)
  have hpoint (u : ℝ) :
      Yspatial (lowerMultiplier n (α u)) w =
        M * ∑ i ∈ modes n, weight α i u * deriv (basis n i) w := by
    change Yspatial (fun z => (negativeSpatial k n (diskFunction (α u))).eval z⁻¹) w = _
    rw [PhysicalYFourier.Yspatial_eq_angular n (diskFunction (α u)) hkc hw]
    have hY := congrFun (Y_eq_sum α n) u
    change (fun z => (sharp (lowerPart n (diskFunction (α u))) z -
      lowerPart n (diskFunction (α u)) z) / I) = _ at hY
    rw [hY, (hsum (fun i => weight α i u)).deriv]
  have hYjet : timeDeriv (Y (fun u => lowerPart n (diskFunction (α u)))) t j =
      fun z => ∑ i ∈ modes n, iteratedDeriv j (weight α i) t * basis n i z := by
    rw [Y_eq_sum α n]
    funext z
    exact timeDeriv_separated _ _ _ _ _ ha z
  change M * _ = _
  rw [hYjet, (hsum fun i => iteratedDeriv j (weight α i) t).deriv]
  symm
  change iteratedDeriv j (fun u => Yspatial (lowerMultiplier n (α u)) w) t = _
  rw [funext hpoint, iteratedDeriv_const_mul_field]
  congr 1
  exact timeDeriv_separated _ _ (fun i z => deriv (basis n i) z) _ _ ha w
theorem Yspatial_jets {ι : Type*} [Fintype ι] (n : ℕ)
    {α : ℝ → Shape ι} {t : ℝ} (hα : ContDiffAt ℝ ∞ α t)
    {s : Set ℂ} (hs : IsOpen s) (h0 : ∀ z ∈ s, z ≠ 0) :
    Jets t s (fun u z => Yspatial (lowerMultiplier n (α u)) z) := by
  have hP := pairedNumerator_jets n hα hs h0 (F := fun z : ℂ => z)
    (fun _ _ => analyticAt_id)
  have hB := Jets.mul hs hP (timeOnly (contDiffAt_const (c := -I⁻¹)))
  have heq (z : ℂ) (hz : z ∈ s) :
      (fun u => pairedNumerator n (α u) (fun x => x) z * (-I⁻¹)) =
        fun u => Yspatial (lowerMultiplier n (α u)) z := by
    funext u
    rw [pairedNumerator]
    rw [mul_div_cancel_left₀ _ (h0 z hz)]
    simp only [Yspatial, sharp, div_eq_mul_inv]
    ring
  refine ⟨?_, ?_⟩
  · intro j z hz
    apply (hB.analytic j z hz).congr
    filter_upwards [hs.mem_nhds hz] with v hv
    exact congrArg (fun f : ℝ → ℂ => iteratedDeriv j f t) (heq v hv)
  · intro z hz
    simpa only [heq z hz] using hB.smooth z hz
end Krzyz.PhysicalFourierMixed

end
end Source_Krzyz_PhysicalFourierMixed

-- Source file: Krzyz/DiskProjectionGerms.lean
section Source_Krzyz_DiskProjectionGerms

noncomputable section
open Set Complex Metric
open scoped ContDiff
namespace Krzyz.DiskProjectionGerms
open AtomMotion ContourAtomMotion FixedTraceJets
def complexIntegrate (c : Contour) : OnContour c →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := integrate c
      map_add' := map_add (integrate c)
      map_smul' := fun a F ↦ by
        change integrate c (a • F) = a * integrate c F
        simp only [integrate_eq_circleIntegral]
        rw [← circleIntegral.integral_const_mul]
        apply circleIntegral.integral_congr c.nonneg
        intro z hz
        simp only [extend_apply _ _ hz, ContinuousMap.smul_apply, smul_eq_mul] }
    ‖integrate c‖ (fun F ↦ (integrate c).le_opNorm F)
def constants (c : Contour) : ℂ →L[ℂ] OnContour c :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const _
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl } 1
    (fun z ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg z)).2 fun _ ↦ le_rfl)
def coordinate (c : Contour) : OnContour c :=
  ⟨Subtype.val, continuous_subtype_val⟩
theorem analyticAt_kernelMap (c : Contour) (w : ℂ)
    (hw : w ∉ sphere c.center c.radius) : AnalyticAt ℂ (kernelMap c) w := by
  let denom := fun z : ℂ ↦ constants c z - coordinate c
  have hden : AnalyticAt ℂ denom w := ((constants c).analyticAt w).sub analyticAt_const
  have hunit : IsUnit (denom w) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun z ↦ sub_ne_zero.mpr
      (fun he ↦ by
        change w = (z : ℂ) at he
        exact hw (he.symm ▸ z.property))
  obtain ⟨u, hu⟩ := hunit
  have hi : AnalyticAt ℂ (Ring.inverse : OnContour c → OnContour c) (denom w) := by
    rw [← hu]
    exact analyticAt_inverse u
  have h := (hi.comp hden).add
    (analyticAt_const (v := Ring.inverse (constants c 2 * coordinate c)))
  exact h
theorem analyticAt_projectTrace (c : Contour) (Q : OnContour c) {w : ℂ}
    (hw : w ∉ sphere c.center c.radius) :
    AnalyticAt ℂ (fun z ↦ projectTrace c z Q) w := by
  have hp : AnalyticAt ℂ (fun z : ℂ ↦ kernelMap c z * Q) w :=
    (analyticAt_kernelMap c w hw).mul analyticAt_const
  have h : AnalyticAt ℂ (fun z : ℂ ↦ complexIntegrate c (kernelMap c z * Q)) w :=
    AnalyticAt.comp (f := fun z : ℂ ↦ kernelMap c z * Q)
      ((complexIntegrate c).analyticAt (kernelMap c w * Q)) hp
  exact analyticAt_const.mul h
def rawSum {κ : Type*} [Fintype κ] (C : κ → Contour)
    (Q : ∀ k, OnContour (C k)) (w : ℂ) : ℂ :=
  ∑ k, projectTrace (C k) w (Q k)
theorem analyticAt_rawSum {κ : Type*} [Fintype κ] (C : κ → Contour)
    (Q : ∀ k, OnContour (C k)) {a : ℂ}
    (ha : ∀ k, a ∉ sphere (C k).center (C k).radius) :
    AnalyticAt ℂ (rawSum C Q) a :=
  Finset.analyticAt_fun_sum _ (fun k _ ↦ analyticAt_projectTrace (C k) (Q k) (ha k))
theorem corrected_eq_zero_of_holomorphic {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} {n : ℕ} {p : Shape ι} (h : Safe C n p)
    (Q : ∀ k, OnContour (C k)) (F : κ → ℂ → ℂ)
    (htrace : ∀ k (z : sphere (C k).center (C k).radius), F k z = Q k z)
    (hhol : ∀ k, DifferentiableOn ℂ (F k) (closedBall (C k).center (C k).radius))
    (hr : ∀ k, 0 < (C k).radius)
    (h0 : ∀ k, (0 : ℂ) ∉ closedBall (C k).center (C k).radius)
    (k₀ : κ) {w : ℂ} (hin : w ∈ ball (C k₀).center (C k₀).radius)
    (hout : ∀ k, k ≠ k₀ → w ∉ closedBall (C k).center (C k).radius) :
    rawSum C Q w + F k₀ w = 0 := by
  classical
  have haway (k : κ) : w ∉ sphere (C k).center (C k).radius := by
    by_cases hk : k = k₀
    · subst k
      exact ne_of_lt hin
    · exact fun hw ↦ hout k hk (sphere_subset_closedBall hw)
  have hproject (k : κ) : projectTrace (C k) w (Q k) =
      MeromorphicProjector.project (C k).center (C k).radius (F k) w := by
    rw [projectTrace_eq_project h k w
      (fun z he ↦ haway k (he ▸ z.property)) (Q k)]
    unfold MeromorphicProjector.project
    congr 1
    apply circleIntegral.integral_congr (C k).nonneg
    intro z hz
    dsimp only
    rw [extend_apply _ _ hz, ← htrace k ⟨z, hz⟩]
  unfold rawSum
  rw [Finset.sum_eq_single k₀]
  · rw [hproject]
    exact (MeromorphicProjector.project_regular (hr _) (h0 _) (hhol _)).2 hin
  · intro k _ hk
    rw [hproject]
    exact (MeromorphicProjector.project_regular (hr _) (h0 _) (hhol _)).1 (hout k hk)
  · simp
theorem corrected_quotient_timeJet_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} {α : ℝ → Shape ι} {n : ℕ} {t : ℝ}
    (h : Safe C n (α t)) (hα : ContDiffAt ℝ ∞ α t)
    (F : ∀ k, ℝ → OnContour (C k)) (hF : ∀ k, ContDiffAt ℝ ∞ (F k) t)
    (j : ℕ) (L : κ → ℂ → ℂ)
    (htrace : ∀ k (z : sphere (C k).center (C k).radius),
      L k z = (iteratedDeriv j (fun x ↦ F k x *
        Ring.inverse (phaseMap (C k) n (α x))) t) z)
    (hhol : ∀ k, DifferentiableOn ℂ (L k) (closedBall (C k).center (C k).radius))
    (hr : ∀ k, 0 < (C k).radius)
    (h0 : ∀ k, (0 : ℂ) ∉ closedBall (C k).center (C k).radius)
    (k₀ : κ) {w : ℂ} (hin : w ∈ ball (C k₀).center (C k₀).radius)
    (hout : ∀ k, k ≠ k₀ → w ∉ closedBall (C k).center (C k).radius) :
    (∑ k, iteratedDeriv j (fun x ↦ projectTrace (C k) w
       (F k x * Ring.inverse (phaseMap (C k) n (α x)))) t) + L k₀ w = 0 := by
  simp only [project_quotient_derivative h _ w (hF _) hα j]
  exact corrected_eq_zero_of_holomorphic h _ L htrace hhol hr h0 k₀ hin hout
end Krzyz.DiskProjectionGerms

end
end Source_Krzyz_DiskProjectionGerms

-- Source file: Krzyz/MarkedPhysicalProjection.lean
section Source_Krzyz_MarkedPhysicalProjection

noncomputable section
open Set Complex Metric
open scoped Topology ContDiff
namespace Krzyz.MarkedPhysicalProjection
open AtomMotion ContourAtomMotion FixedTraceJets DiskProjectionGerms MeromorphicProjector
theorem density_jet_of_marked_multiplier {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} {α : ℝ → Shape ι} {n : ℕ} {t : ℝ}
    (h : Safe C n (α t)) (hsafe : ∀ᶠ x in 𝓝 t, Safe C n (α x))
    (hα : ContDiffAt ℝ ∞ α t) (k : κ) (M : OnContour (C k))
    (H : ℝ → OnContour (C k)) (hH : ContDiffAt ℝ ∞ H t)
    (j : ℕ) (z : sphere (C k).center (C k).radius) :
    (iteratedDeriv j (fun x => (M * H x) *
        Ring.inverse (phaseMap (C k) n (α x))) t) z =
      M z * iteratedDeriv j (fun x => H x z / phaseDeriv n (α x) z) t := by
  rw [← density_jet_evaluation h k (contDiffAt_const.mul hH) hα z j]
  have he : (fun x => ((M * H x) * Ring.inverse (phaseMap (C k) n (α x))) z) =ᶠ[𝓝 t]
      fun x => M z * (H x z / phaseDeriv n (α x) z) := by
    filter_upwards [hsafe] with x hx
    simp only [ContinuousMap.mul_apply, phaseMap_inverse_apply_of_safe hx k, div_eq_mul_inv, mul_assoc]
  rw [he.iteratedDeriv_eq j, iteratedDeriv_const_mul_field]
theorem trace_eq_holomorphic_marked {ι κ : Type*}
    [Fintype ι] [Fintype κ] {C : κ → Contour} {α : ℝ → Shape ι}
    {n : ℕ} {t : ℝ} (h : Safe C n (α t)) (hsafe : ∀ᶠ x in 𝓝 t, Safe C n (α x))
    (hα : ContDiffAt ℝ ∞ α t) (k : κ) (M : OnContour (C k))
    (H : ℝ → OnContour (C k)) (hH : ContDiffAt ℝ ∞ H t)
    (j : ℕ) (G S : ℂ → ℂ)
    (hG : ∀ z : sphere (C k).center (C k).radius, G z = M z)
    (hS : ∀ z : sphere (C k).center (C k).radius,
      S z = iteratedDeriv j (fun x => H x z / phaseDeriv n (α x) z) t)
    (z : sphere (C k).center (C k).radius) :
    G z * S z = (iteratedDeriv j (fun x => (M * H x) *
        Ring.inverse (phaseMap (C k) n (α x))) t) z := by
  rw [density_jet_of_marked_multiplier h hsafe hα k M H hH j z, hG z, hS z]
theorem exterior_jet_eq_zero_of_holomorphic_quotient {ι κ : Type*}
    [Fintype ι] [Fintype κ] {C : κ → Contour} {α : ℝ → Shape ι}
    {n : ℕ} {t : ℝ} (h : Safe C n (α t)) (hsafe : ∀ᶠ x in 𝓝 t, Safe C n (α x))
    (hα : ContDiffAt ℝ ∞ α t) (k : κ) (M : OnContour (C k))
    (H : ℝ → OnContour (C k)) (hH : ContDiffAt ℝ ∞ H t)
    (j : ℕ) (G S : ℂ → ℂ)
    (hG : ∀ z : sphere (C k).center (C k).radius, G z = M z)
    (hS : ∀ z : sphere (C k).center (C k).radius,
      S z = iteratedDeriv j (fun x => H x z / phaseDeriv n (α x) z) t)
    (hGhol : DifferentiableOn ℂ G (closedBall (C k).center (C k).radius))
    (hShol : DifferentiableOn ℂ S (closedBall (C k).center (C k).radius))
    (hr : 0 < (C k).radius)
    (h0 : (0 : ℂ) ∉ closedBall (C k).center (C k).radius)
    {w : ℂ} (hw : w ∉ closedBall (C k).center (C k).radius) :
    iteratedDeriv j (fun x => projectTrace (C k) w
      ((M * H x) * Ring.inverse (phaseMap (C k) n (α x)))) t = 0 := by
  let Q := iteratedDeriv j (fun x => (M * H x) *
    Ring.inverse (phaseMap (C k) n (α x))) t
  rw [project_quotient_derivative h k w (contDiffAt_const.mul hH) hα j]
  change projectTrace (C k) w Q = 0
  rw [projectTrace_eq_project h k w (fun z he => hw (he ▸ sphere_subset_closedBall z.property)) Q]
  have he : project (C k).center (C k).radius (extend (C k) Q) w =
      project (C k).center (C k).radius (fun z => G z * S z) w := by
    unfold project
    congr 1
    apply circleIntegral.integral_congr (C k).nonneg
    intro z hz
    dsimp only
    rw [extend_apply _ _ hz, ← trace_eq_holomorphic_marked h hsafe hα k M H hH j G S
      hG hS ⟨z, hz⟩]
  rw [he]
  exact (project_regular hr h0 (hGhol.mul hShol)).1 hw
theorem corrected_jet_eq_zero_of_holomorphic_quotient {ι κ : Type*}
    [Fintype ι] [Fintype κ] {C : κ → Contour} {α : ℝ → Shape ι}
    {n : ℕ} {t : ℝ} (h : Safe C n (α t)) (hsafe : ∀ᶠ x in 𝓝 t, Safe C n (α x))
    (hα : ContDiffAt ℝ ∞ α t) (M : ∀ k, OnContour (C k))
    (H : ∀ k, ℝ → OnContour (C k)) (hH : ∀ k, ContDiffAt ℝ ∞ (H k) t)
    (j : ℕ) (G S : κ → ℂ → ℂ)
    (hG : ∀ k (z : sphere (C k).center (C k).radius), G k z = M k z)
    (hS : ∀ k (z : sphere (C k).center (C k).radius),
      S k z = iteratedDeriv j (fun x => H k x z / phaseDeriv n (α x) z) t)
    (hGhol : ∀ k, DifferentiableOn ℂ (G k) (closedBall (C k).center (C k).radius))
    (hShol : ∀ k, DifferentiableOn ℂ (S k) (closedBall (C k).center (C k).radius))
    (hr : ∀ k, 0 < (C k).radius)
    (h0 : ∀ k, (0 : ℂ) ∉ closedBall (C k).center (C k).radius)
    (k₀ : κ) {w : ℂ} (hin : w ∈ ball (C k₀).center (C k₀).radius)
    (hout : ∀ k, k ≠ k₀ → w ∉ closedBall (C k).center (C k).radius) :
    (∑ k, iteratedDeriv j (fun x => projectTrace (C k) w
      ((M k * H k x) * Ring.inverse (phaseMap (C k) n (α x)))) t) + G k₀ w * S k₀ w = 0 :=
  corrected_quotient_timeJet_eq_zero h hα (fun k x => M k * H k x)
    (fun k => contDiffAt_const.mul (hH k)) j (fun k z => G k z * S k z)
    (fun k => trace_eq_holomorphic_marked h hsafe hα k (M k) (H k) (hH k) j
      (G k) (S k) (hG k) (hS k))
    (fun k => (hGhol k).mul (hShol k)) hr h0 k₀ hin hout
end Krzyz.MarkedPhysicalProjection

end
end Source_Krzyz_MarkedPhysicalProjection

-- Source file: Krzyz/PhysicalYForcing.lean
section Source_Krzyz_PhysicalYForcing

noncomputable section
namespace Krzyz.PhysicalYForcing
open Complex Metric Set Filter AtomMotion ContourAtomMotion ContourReflection
open FourierDefectMotion FixedTraceJets PhysicalObjectiveJets PhysicalYFourier
  MarkedPhysicalProjection
open scoped ComplexConjugate ContDiff Topology
def lowerSpatial {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) : ℂ → ℂ :=
  Yspatial (lowerMultiplier n p)
theorem sharp_lowerSpatial {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) :
    sharp (lowerSpatial n p) = lowerSpatial n p := by
  funext z
  have h : reflect (reflect z) = z := by simp [reflect, map_inv₀]
  unfold lowerSpatial
  simp only [Yspatial, sharp, map_div₀, map_sub, Complex.conj_I, Complex.conj_conj, h]
  ring
def negativeBasis (c : Contour)
    (h0 : ∀ z : sphere c.center c.radius, (z : ℂ) ≠ 0) (l : ℕ) : OnContour c :=
  ⟨fun z => ((z : ℂ)⁻¹)^l, (continuous_subtype_val.inv₀ h0).pow _⟩
def positiveBasis (c : Contour) (l : ℕ) : OnContour c :=
  ⟨fun z => (z : ℂ)^l, continuous_subtype_val.pow _⟩
def lowerSpatialTrace {ι : Type*} [Fintype ι] (n : ℕ) (c : Contour)
    (h0 : ∀ z : sphere c.center c.radius, (z : ℂ) ≠ 0) (p : Shape ι) : OnContour c :=
  ∑ l ∈ Finset.range n,
    ((conj (mode n p l) / I) • positiveBasis c (n-l) -
      (mode n p l / I) • negativeBasis c h0 (n-l))
theorem smooth_lowerSpatialTrace {ι : Type*} [Fintype ι] (n : ℕ) (c : Contour)
    (h0 : ∀ z : sphere c.center c.radius, (z : ℂ) ≠ 0) :
    ContDiff ℝ ∞ (lowerSpatialTrace (ι := ι) n c h0) := by
  unfold lowerSpatialTrace
  apply ContDiff.sum
  intro l _
  have h := smooth_mode (ι := ι) n l
  have hc := (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h
  exact ((hc.div_const I).smul contDiff_const).sub ((h.div_const I).smul contDiff_const)
theorem lowerSpatialTrace_apply {ι : Type*} [Fintype ι] (n : ℕ) (c : Contour)
    (h0 : ∀ z : sphere c.center c.radius, (z : ℂ) ≠ 0) (p : Shape ι)
    (z : sphere c.center c.radius) :
    lowerSpatialTrace n c h0 p z = lowerSpatial n p z := by
  simp only [lowerSpatialTrace, ContinuousMap.sum_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, smul_eq_mul, lowerSpatial, Yspatial, sharp, Finset.sum_sub_distrib]
  rw [reflected_eq_sum, lower_eq_sum]
  simp only [sub_div, Finset.sum_div]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro l _ <;>
    simp only [positiveBasis, negativeBasis, ContinuousMap.coe_mk] <;> ring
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
theorem smooth_jointProject_lowerSpatial {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} {α : ℝ → Shape ι} {n : ℕ} {t : ℝ}
    (hs : Safe C n (α t)) (hsafe : ∀ᶠ x in 𝓝 t, Safe C n (α x))
    (hα : ContDiffAt ℝ ∞ α t) (M : ∀ k, OnContour (C k)) (G : σ → ℂ → ℂ)
    (hG : ∀ k (z : sphere (C k).center (C k).radius), G k z = M k z)
    {w : ℂ} (hw : ∀ k, w ∉ sphere (C k).center (C k).radius)
    (hwr : ∀ k, reflect w ∉ sphere (C k).center (C k).radius) :
    ContDiffAt ℝ ∞ (fun x =>
      jointProject C G (phaseDeriv n (α x)) (lowerSpatial n (α x)) w) t := by
  let hnz (k : σ) (z : sphere (C k).center (C k).radius) := (hs k z).1
  let H (k : σ) (x : ℝ) := lowerSpatialTrace n (C k) (hnz k) (α x)
  let Q (k : σ) (x : ℝ) := (M k * H k x) * Ring.inverse (phaseMap (C k) n (α x))
  let R (k : σ) (u : ℂ) (x : ℝ) := projectTrace (C k) u (Q k x)
  have hH (k : σ) : ContDiffAt ℝ ∞ (H k) t :=
    (smooth_lowerSpatialTrace n (C k) (hnz k)).contDiffAt.comp t hα
  have hR (k : σ) (u : ℂ) : ContDiffAt ℝ ∞ (R k u) t :=
    (projectTrace (C k) u).contDiff.contDiffAt.comp t
      (smooth_density hs k (contDiffAt_const.mul (hH k)) hα)
  have he : (fun x => jointProject C G (phaseDeriv n (α x)) (lowerSpatial n (α x)) w) =ᶠ[𝓝 t]
      fun x => ∑ k, (R k w x + conj (R k (reflect w) x)) := by
    filter_upwards [hsafe] with x hx
    simp only [jointProject, sharp_lowerSpatial, R, Q, H]
    apply Finset.sum_congr rfl
    intro k _
    rw [project_eq_actual_trace hx k (M k) (G k) (hG k) (hnz k) (hw k),
      project_eq_actual_trace hx k (M k) (G k) (hG k) (hnz k) (hwr k)]
  apply ContDiffAt.congr_of_eventuallyEq _ he
  apply ContDiffAt.sum
  intro k _
  exact (hR k w).add ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp t
    (hR k (reflect w)))
theorem iteratedDeriv_jointProject_eq_neg_local {ι σ : Type*} [Fintype ι] [Fintype σ]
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
    (hwr : ∀ k, reflect w ∉ closedBall (C k).center (C k).radius) :
    iteratedDeriv j (fun x =>
      jointProject C G (phaseDeriv n (α x)) (lowerSpatial n (α x)) w) t =
      -(G k₀ w * S k₀ w) := by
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
  have he : (fun x => jointProject C G (phaseDeriv n (α x)) (lowerSpatial n (α x)) w) =ᶠ[𝓝 t]
      fun x => ∑ k, J k x := by
    filter_upwards [hsafe] with x hx
    simp only [jointProject, sharp_lowerSpatial, J, R, Q, H]
    apply Finset.sum_congr rfl
    intro k _
    rw [project_eq_actual_trace hx k (M k) (G k) (hG k) (hnz k) (hoff k),
      project_eq_actual_trace hx k (M k) (G k) (hG k) (hnz k)
        (fun hz => hwr k (sphere_subset_closedBall hz))]
  have hS' (k : σ) (z : sphere (C k).center (C k).radius) :
      S k z = iteratedDeriv j (fun x => H k x z / phaseDeriv n (α x) z) t := by
    simpa only [H, lowerSpatialTrace_apply] using hS k z
  have hzero (k : σ) : iteratedDeriv j (fun x => conj (R k (reflect w) x)) t = 0 := by
    change iteratedDeriv j ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ R k (reflect w)) t = 0
    rw [iteratedDeriv_eq_iteratedFDeriv,
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).iteratedFDeriv_comp_left (hR k (reflect w)) le_rfl]
    change conj (iteratedDeriv j (R k (reflect w)) t) = 0
    rw [show iteratedDeriv j (R k (reflect w)) t = 0 from
      exterior_jet_eq_zero_of_holomorphic_quotient hs hsafe hα k
        (M k) (H k) (hH k) j (G k) (S k) (hG k) (hS' k)
        (hGhol k) (hShol k) (hr k) (h0 k) (hwr k), map_zero]
  have hJ (k : σ) : iteratedDeriv j (J k) t = iteratedDeriv j (R k w) t := by
    rw [show J k = fun x => R k w x + conj (R k (reflect w) x) from rfl,
      iteratedDeriv_fun_add (hR k w) (hc k), hzero k, add_zero]
  have hJs (k : σ) : ContDiffAt ℝ j (J k) t := (hR k w).add (hc k)
  rw [he.iteratedDeriv_eq j, iteratedDeriv_fun_sum (fun k _ => hJs k)]
  simp_rw [hJ]
  have ht := corrected_jet_eq_zero_of_holomorphic_quotient hs hsafe hα M H hH
      j G S hG hS' hGhol hShol hr h0 k₀ hin hout
  change (∑ k, iteratedDeriv j (R k w) t) + G k₀ w * S k₀ w = 0 at ht
  exact eq_neg_of_add_eq_zero_left ht
end Krzyz.PhysicalYForcing

end
end Source_Krzyz_PhysicalYForcing

-- Source file: Krzyz/PhysicalPhaseEvolution.lean
section Source_Krzyz_PhysicalPhaseEvolution

noncomputable section
namespace Krzyz.PhysicalPhaseEvolution
open Complex Filter Metric Set AtomMotion ContourAtomMotion ContourReflection AtomicReflectedEvolution
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1600000 in
def mixedAtom (s mass ds dm w : ℂ) :=
  2*(dm*s+mass*ds)/(s-w)^2 - 4*mass*s*ds/(s-w)^3
set_option maxHeartbeats 1600000 in
theorem spatial_response {ι : Type*} [Fintype ι] (p dp : Shape ι) (w : ℂ)
    (hs : ∀ i, site (p.1 i) ≠ w) :
    HasDerivAt (exponentVelocity p dp)
      (∑ i, mixedAtom (site (p.1 i)) (p.2 i) (site (p.1 i)*I*(dp.1 i:ℂ)) (dp.2 i) w) w := by
  unfold exponentVelocity
  apply HasDerivAt.fun_sum
  intro i _
  let s := site (p.1 i)
  let ds := s * I * (dp.1 i : ℂ)
  have hn : s-w ≠ 0 := sub_ne_zero.mpr (hs i)
  have hden := (hasDerivAt_id w).const_sub s
  have hk := ((hasDerivAt_id w).const_add s).fun_div hden hn
  have hnum := ((((hasDerivAt_id w).const_mul 2).mul_const s).mul_const I).mul_const (dp.1 i:ℂ)
  have hrat := hnum.fun_div (hden.pow 2) (pow_ne_zero _ hn)
  have h := (hk.const_mul (dp.2 i:ℂ)).fun_sub (hrat.const_mul (p.2 i:ℂ))
  convert h using 1 <;> first | rfl | (unfold mixedAtom; dsimp [s, ds, id] at *; field_simp [hn]; ring)
set_option maxHeartbeats 1600000 in
theorem phase_time_derivative {ι : Type*} [Fintype ι] {α : ℝ → Shape ι} {dp : Shape ι}
    {t : ℝ} (ha : HasDerivAt α dp t) (n : ℕ) (w : ℂ)
    (hs : ∀ i, site ((α t).1 i) ≠ w) :
    HasDerivAt (fun x => phaseDeriv n (α x) w)
      ((w/(n:ℂ))*deriv (exponentVelocity (α t) dp) w) t := by
  rw [(spatial_response (α t) dp w hs).deriv]
  unfold phaseDeriv
  apply HasDerivAt.const_add 1
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  have hangle : HasDerivAt (fun x => (α x).1) dp.1 t := by
    simpa using ha.hasFDerivAt.fst.hasDerivAt
  have hmass : HasDerivAt (fun x => (α x).2) dp.2 t := by
    simpa using ha.hasFDerivAt.snd.hasDerivAt
  have hμ := (hasDerivAt_pi.mp hmass i).ofReal_comp
  have hσ := (((hasDerivAt_pi.mp hangle i).ofReal_comp).mul_const I).cexp
  let s := site ((α t).1 i)
  change HasDerivAt (fun x => site ((α x).1 i)) (s*((dp.1 i:ℂ)*I)) t at hσ
  have hn : s-w ≠ 0 := sub_ne_zero.mpr (hs i)
  have hq := ((hμ.const_mul 2).fun_mul hσ).fun_div ((hσ.sub_const w).pow 2) (pow_ne_zero _ hn)
  convert hq using 1 <;> first | rfl | skip
  simp only [Pi.pow_apply, mixedAtom, Nat.reduceSub, pow_one, s] at *
  field_simp [hn]
  ring
end Krzyz.PhysicalPhaseEvolution

end
end Source_Krzyz_PhysicalPhaseEvolution

-- Source file: Krzyz/PhysicalInteriorPhase.lean
section Source_Krzyz_PhysicalInteriorPhase

noncomputable section
namespace Krzyz.PhysicalInteriorPhase
open Complex Metric Set Filter AtomMotion ContourAtomMotion ContourReflection AtomicEvolution
  AtomicReflectedEvolution DiskProjectionGerms FixedTraceJets
open scoped Topology ComplexConjugate
def physicalMark {ι κ : Type*} [Fintype ι] [Fintype κ] (C : κ → Contour)
    (G : ∀ i, OnContour (C i)) (n : ℕ) (p : Shape ι) (w : ℂ) : ℂ :=
  I * exponentVelocity p (pairedAtomVelocity C G n p) w
theorem turns_eq_raw {κ : Type*} [Fintype κ] (C : κ → Contour)
    (G : ∀ i, OnContour (C i)) (w : ℂ) :
    turns C (fun i => kernelMap (C i) w * G i) = rawSum C G w := by
  change _ * ∑ i, integrate (C i) (kernelMap (C i) w * G i) =
    ∑ i, _ * integrate (C i) (kernelMap (C i) w * G i)
  rw [Finset.mul_sum]
theorem paired_realResponse {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : κ → Contour) (G : ∀ i, OnContour (C i)) (n : ℕ) (p : Shape ι) (w : ℂ) :
    exponentVelocity p (pairedAtomVelocity C G n p) w =
      complexResponse p n (pairedVelocity C G n p) (pairedSlope C G n p) w := by
  have hr (i : ι) : ((pairedVelocity C G n p (site (p.1 i))).re : ℂ) =
      pairedVelocity C G n p (site (p.1 i)) := by
    apply Complex.ext <;> simp [(occupied_site_reality C G n p i).1]
  have hs (i : ι) : ((pairedSlope C G n p (site (p.1 i))).re : ℂ) =
      pairedSlope C G n p (site (p.1 i)) := by
    apply Complex.ext <;> simp [(occupied_site_reality C G n p i).2]
  unfold exponentVelocity complexResponse pairedAtomVelocity velocity
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, hr i, hs i]
theorem mark_eq_slope_raw_sub_projection {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} (G : ∀ i, OnContour (C i)) {n : ℕ} {p : Shape ι}
    (hs : Safe C n p) {w : ℂ} (h0 : w ≠ 0) (ha : ∀ i, site (p.1 i) ≠ w)
    (hw : ∀ i (u : sphere (C i).center (C i).radius), w ≠ (u:ℂ))
    (hrw : ∀ i (u : sphere (C i).center (C i).radius), reflect w ≠ (u:ℂ)) :
    physicalMark C G n p w =
      phaseDeriv n p w * pairedVelocity C G n p w - paired (rawSum C G) w := by
  have har (i : ι) : site (p.1 i) ≠ reflect w := by
    intro h
    exact ha i (by simpa using congrArg reflect h)
  rw [physicalMark, paired_realResponse]
  unfold pairedVelocity pairedSlope
  rw [paired_response p n _ _ h0 ha, complexContourResponse_eq G hs w hw ha,
    complexContourResponse_eq G hs (reflect w) hrw har, phaseDeriv_reflect n p h0 ha]
  change I * (I * turns C (fun i => kernelMap (C i) w * G i) - _ -
    conj (I * turns C (fun i => kernelMap (C i) (reflect w) * G i) - _)) = _
  rw [turns_eq_raw, turns_eq_raw]
  simp only [paired, map_sub, map_mul, conj_I, conj_conj]
  linear_combination (norm := ring_nf) (rawSum C G w + conj (rawSum C G (reflect w)) -
    phaseDeriv n p w * (contourVelocity C G n p w +
      conj (contourVelocity C G n p (reflect w)))) * Complex.I_sq
theorem mark_eq_mark_add_slope_raw_inside {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : κ → Contour} (G : ∀ i, OnContour (C i)) {n : ℕ} {p : Shape ι}
    (hs : Safe C n p) (F : κ → ℂ → ℂ)
    (htrace : ∀ i (u : sphere (C i).center (C i).radius), F i u = G i u)
    (hF : ∀ i, DifferentiableOn ℂ (F i) (closedBall (C i).center (C i).radius))
    (hr : ∀ i, 0 < (C i).radius)
    (hz : ∀ i, (0 : ℂ) ∉ closedBall (C i).center (C i).radius)
    (j : κ) {w : ℂ} (hin : w ∈ ball (C j).center (C j).radius)
    (ho : ∀ i, i ≠ j → w ∉ closedBall (C i).center (C i).radius)
    (hor : ∀ i, reflect w ∉ closedBall (C i).center (C i).radius)
    (ha : ∀ i, site (p.1 i) ≠ w) :
    physicalMark C G n p w = F j w + phaseDeriv n p w * pairedVelocity C G n p w := by
  have h0 : w ≠ 0 := fun he => hz j (he ▸ ball_subset_closedBall hin)
  have hw (i : κ) (u : sphere (C i).center (C i).radius) : w ≠ (u : ℂ) := by
    intro e
    by_cases h : i = j
    · subst i
      exact (ne_of_lt hin) (e ▸ u.property)
    · exact ho i h (e ▸ sphere_subset_closedBall u.property)
  have hrw (i : κ) (u : sphere (C i).center (C i).radius) : reflect w ≠ (u : ℂ) :=
    fun e => hor i (e ▸ sphere_subset_closedBall u.property)
  have hraw := corrected_eq_zero_of_holomorphic hs G F htrace hF hr hz j hin ho
  have href := turns_unweighted_eq_zero G hs (reflect w) F htrace hF hr hz hor
  change turns C (fun i => kernelMap (C i) (reflect w) * G i) = 0 at href
  rw [turns_eq_raw] at href
  rw [mark_eq_slope_raw_sub_projection G hs h0 ha hw hrw, paired, href, map_zero, add_zero]
  linear_combination -hraw
theorem slope_time_derivative {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : κ → Contour) (G : ∀ i, OnContour (C i)) (n : ℕ) {α : ℝ → Shape ι} {t : ℝ}
    (hODE : HasDerivAt α (pairedAtomVelocity C G n (α t)) t)
    {w : ℂ} (ha : ∀ i, site ((α t).1 i) ≠ w) :
    HasDerivAt (fun s => phaseDeriv n (α s) w)
      (-(I*w/(n:ℂ)) * deriv (physicalMark C G n (α t)) w) t := by
  have h := PhysicalPhaseEvolution.phase_time_derivative hODE n w ha
  change HasDerivAt _ (-(I*w/(n:ℂ)) *
    deriv (fun u => I * exponentVelocity (α t) (pairedAtomVelocity C G n (α t)) u) w) t
  rw [deriv_const_mul_field]
  convert h using 1
  rw [show -(I*w/(n:ℂ)) * (I * _) = -(I*I) * (w/(n:ℂ)) *
    deriv (exponentVelocity (α t) (pairedAtomVelocity C G n (α t))) w by ring]
  simp
end Krzyz.PhysicalInteriorPhase

end
end Source_Krzyz_PhysicalInteriorPhase

-- Source file: Krzyz/MixedAtomicPhase.lean
section Source_Krzyz_MixedAtomicPhase

noncomputable section
namespace Krzyz.MixedAtomicPhase
open Filter Set Complex AtomMotion ContourAtomMotion ContourReflection
  PhysicalInteriorPhase AtomicLieJets
open scoped Topology ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def directional (v : E) (f : E → F) (p : E) : F := fderiv ℝ f p v
theorem smooth_directional {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) (v : E) : ContDiffOn ℝ ∞ (directional v f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
theorem directional_comm {p : E} {f : E → F} (hf : ContDiffAt ℝ ∞ f p) (v w : E) :
    directional v (directional w f) p = directional w (directional v f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((contDiffAt_infty.mp hf 2).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have eval (u a : E) : directional a (directional u f) p = fderiv ℝ (fderiv ℝ f) p a u := by
    unfold directional
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [eval, eval]
  exact ((contDiffAt_infty.mp hf 2).isSymmSndFDerivAt (by simp)).eq v w
theorem iterated_directional_comm {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) (v w : E) (j : ℕ) :
    EqOn (along (fun _ => v) (directional w f) j)
      (directional w (along (fun _ => v) f j)) U := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    intro p hp
    have he : along (fun _ => v) (directional w f) j =ᶠ[𝓝 p]
        directional w (along (fun _ => v) f j) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact ih hq
    change fderiv ℝ _ p v = _
    rw [he.fderiv_eq]
    exact directional_comm ((smooth_along hU contDiffOn_const hf j).contDiffAt
      (hU.mem_nhds hp)) v w
def realSpatial (f : ℂ → ℂ) (w : ℂ) : ℂ := fderiv ℝ f w (1 : ℂ)
theorem realSpatial_eq_deriv {f : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℂ f w) :
    realSpatial f w = deriv f w := by
  change fderiv ℝ f w (1 : ℂ) = _
  rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl
def et : ℝ × ℂ := (1,0)
def ew : ℝ × ℂ := (0,1)
theorem slice_spatial {g : ℝ × ℂ → ℂ} {t : ℝ} {w : ℂ}
    (hg : DifferentiableAt ℝ g (t,w)) :
    realSpatial (fun z => g (t,z)) w = directional ew g (t,w) := by
  have h := hg.hasFDerivAt.comp w
    ((hasFDerivAt_const (𝕜 := ℝ) (x := w) t).prodMk (hasFDerivAt_id (𝕜 := ℝ) w))
  change fderiv ℝ (g ∘ fun z => (t,z)) w (1:ℂ) = _
  rw [h.fderiv]
  simp [directional, ew]
theorem slice_time {U : Set (ℝ × ℂ)} (hU : IsOpen U) {g : ℝ × ℂ → ℂ}
    (hg : ContDiffOn ℝ ∞ g U) (j : ℕ) {t : ℝ} {w : ℂ} (hp : (t,w) ∈ U) :
    iteratedDeriv j (fun s => g (s,w)) t = along (fun _ => et) g j (t,w) := by
  let T := {s : ℝ | (s,w) ∈ U}
  have hT : IsOpen T := hU.preimage (continuous_id.prodMk continuous_const)
  apply iteratedDeriv_eq_along hU contDiffOn_const hg hT (fun _ h => h) _ j t hp
  intro s _
  exact (hasDerivAt_id s).prodMk (hasDerivAt_const s w)
theorem time_spatial_comm {U : Set (ℝ × ℂ)} (hU : IsOpen U)
    {g : ℝ × ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g U) (j : ℕ)
    {t : ℝ} {w : ℂ} (hp : (t,w) ∈ U) :
    iteratedDeriv j (fun s => realSpatial (fun z => g (s,z)) w) t =
      realSpatial (fun z => iteratedDeriv j (fun s => g (s,z)) t) w := by
  have ht : ∀ᶠ s in 𝓝 t, (s,w) ∈ U :=
    (continuous_id.prodMk (continuous_const (y := w))).continuousAt (hU.mem_nhds hp)
  have hw : ∀ᶠ z in 𝓝 w, (t,z) ∈ U :=
    ((continuous_const (y := t)).prodMk continuous_id).continuousAt (hU.mem_nhds hp)
  have h1 : (fun s => realSpatial (fun z => g (s,z)) w) =ᶠ[𝓝 t]
      fun s => directional ew g (s,w) := by
    filter_upwards [ht] with s hs
    exact slice_spatial ((hg.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp))
  have h2 : (fun z => iteratedDeriv j (fun s => g (s,z)) t) =ᶠ[𝓝 w]
      fun z => along (fun _ => et) g j (t,z) := by
    filter_upwards [hw] with z hz
    exact slice_time hU hg j hz
  rw [h1.iteratedDeriv_eq j, slice_time hU (smooth_directional hU hg ew) j hp,
    iterated_directional_comm hU hg et ew j hp]
  change _ = fderiv ℝ _ w (1:ℂ)
  rw [h2.fderiv_eq]
  exact (slice_spatial ((smooth_along hU contDiffOn_const hg j).contDiffAt
    (hU.mem_nhds hp) |>.differentiableAt (by simp))).symm
theorem analytic_mark_fixed {ι σ : Type*} [Fintype ι] [Fintype σ]
    (C : σ → Contour) (G : ∀ i, OnContour (C i)) (n : ℕ) (p : Shape ι) {w : ℂ}
    (ha : ∀ i, site (p.1 i) ≠ w) : AnalyticAt ℂ (physicalMark C G n p) w := by
  unfold physicalMark exponentVelocity
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro i _
  unfold AtomMotion.kernel
  have hne := sub_ne_zero.mpr (ha i)
  exact (analyticAt_const.mul ((analyticAt_const.add analyticAt_id).div
    (analyticAt_const.sub analyticAt_id) hne)).sub
    (analyticAt_const.mul (((((analyticAt_const.mul analyticAt_id).mul analyticAt_const).mul
      analyticAt_const).mul analyticAt_const).div ((analyticAt_const.sub analyticAt_id).pow 2)
      (pow_ne_zero _ hne)))
def offAtoms {ι : Type*} (T : Set ℝ) (α : ℝ → Shape ι) : Set (ℝ × ℂ) :=
  {q | q.1 ∈ T ∧ ∀ i, site ((α q.1).1 i) ≠ q.2}
theorem smooth_site {ι : Type*} [Fintype ι] (i : ι) :
    ContDiff ℝ ∞ (fun p : Shape ι => site (p.1 i)) := by
  change ContDiff ℝ ∞ (fun p : Shape ι => exp (ofRealCLM (p.1 i) * I))
  fun_prop
theorem offAtoms_open {ι : Type*} [Fintype ι] {T : Set ℝ} (hT : IsOpen T)
    {α : ℝ → Shape ι} (hα : ContDiffOn ℝ ∞ α T) : IsOpen (offAtoms T α) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hat : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => α q.1) p :=
    (hα.contDiffAt (hT.mem_nhds hp.1)).comp p contDiffAt_fst
  have hm (i : ι) : ∀ᶠ q in 𝓝 p, site ((α q.1).1 i) ≠ q.2 := by
    have hsite := (smooth_site i).contDiffAt.comp p hat
    have haway := (hsite.continuousAt.sub continuous_snd.continuousAt).eventually_ne
      (sub_ne_zero.mpr (hp.2 i))
    exact haway.mono fun q hq => sub_ne_zero.mp hq
  filter_upwards [continuous_fst.continuousAt (hT.mem_nhds hp.1), eventually_all.mpr hm]
    with q hq ha
  exact ⟨hq,ha⟩
theorem mark_jointly_smooth {ι σ : Type*} [Fintype ι] [Fintype σ] (C : σ → Contour)
    (G : ∀ i, OnContour (C i)) (n : ℕ) {T : Set ℝ} (hT : IsOpen T)
    {α : ℝ → Shape ι} (hα : ContDiffOn ℝ ∞ α T) (hs : ∀ s ∈ T, Safe C n (α s)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => physicalMark C G n (α q.1) q.2) (offAtoms T α) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hat : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => α q.1) p :=
    (hα.contDiffAt (hT.mem_nhds hp.1)).comp p contDiffAt_fst
  have hv : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => pairedAtomVelocity C G n (α q.1)) p :=
    ((smooth_paired C G n).contDiffAt ((isOpen_safe C n).mem_nhds (hs _ hp.1))).comp p hat
  unfold physicalMark exponentVelocity
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro i _
  let a (q : ℝ × ℂ) := site ((α q.1).1 i)
  let m (q : ℝ × ℂ) : ℂ := (α q.1).2 i
  let dm (q : ℝ × ℂ) : ℂ := (pairedAtomVelocity C G n (α q.1)).2 i
  let dy (q : ℝ × ℂ) : ℂ := (pairedAtomVelocity C G n (α q.1)).1 i
  have hsite : ContDiffAt ℝ ∞ a p := (smooth_site i).contDiffAt.comp p hat
  have hMa : ContDiff ℝ ∞ (fun q : Shape ι => ofRealCLM (q.2 i)) := by fun_prop
  have hAn : ContDiff ℝ ∞ (fun q : Shape ι => ofRealCLM (q.1 i)) := by fun_prop
  have hm : ContDiffAt ℝ ∞ m p := hMa.contDiffAt.comp p hat
  have hdm : ContDiffAt ℝ ∞ dm p := hMa.contDiffAt.comp p hv
  have hdy : ContDiffAt ℝ ∞ dy p := hAn.contDiffAt.comp p hv
  have ha : a p - p.2 ≠ 0 := sub_ne_zero.mpr (hp.2 i)
  change ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => dm q * ((a q + q.2)/(a q - q.2)) -
    m q * (2*q.2*a q*I*dy q/(a q-q.2)^2)) p
  have hz : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.2) p := contDiffAt_snd
  have hden := hsite.sub hz
  have hnum := ((((contDiffAt_const (c := (2:ℂ))).mul hz).mul hsite).mul
    (contDiffAt_const (c := I))).mul hdy
  simp only [div_eq_mul_inv]
  exact (hdm.mul ((hsite.add hz).mul (hden.fun_inv ha))).sub
    (hm.mul (hnum.mul ((hden.pow 2).fun_inv (pow_ne_zero _ ha))))
theorem slope_succ_jet {ι σ : Type*} [Fintype ι] [Fintype σ] (C : σ → Contour)
    (G : ∀ i, OnContour (C i)) (n : ℕ) {T : Set ℝ} (hT : IsOpen T)
    {α : ℝ → Shape ι} (hα : ContDiffOn ℝ ∞ α T) (hs : ∀ s ∈ T, Safe C n (α s))
    (hODE : ∀ s ∈ T, HasDerivAt α (pairedAtomVelocity C G n (α s)) s)
    {t : ℝ} (ht : t ∈ T) {w : ℂ} (ha : ∀ i, site ((α t).1 i) ≠ w) (j : ℕ) :
    iteratedDeriv (j+1) (fun s => phaseDeriv n (α s) w) t =
      -(I * w / (n:ℂ)) *
        realSpatial (fun z => iteratedDeriv j (fun s => physicalMark C G n (α s) z) t) w := by
  have hU := offAtoms_open hT hα
  have hp : (t,w) ∈ offAtoms T α := ⟨ht,ha⟩
  have hnear : ∀ᶠ s in 𝓝 t, (s,w) ∈ offAtoms T α :=
    (continuous_id.prodMk (continuous_const (y := w))).continuousAt (hU.mem_nhds hp)
  have he : deriv (fun s => phaseDeriv n (α s) w) =ᶠ[𝓝 t] fun s =>
      -(I*w/(n:ℂ)) * realSpatial (physicalMark C G n (α s)) w := by
    filter_upwards [hnear] with s hs'
    rw [realSpatial_eq_deriv (analytic_mark_fixed C G n (α s) hs'.2).differentiableAt]
    exact (slope_time_derivative C G n (hODE s hs'.1) hs'.2).deriv
  rw [iteratedDeriv_succ', he.iteratedDeriv_eq j, iteratedDeriv_const_mul_field]
  congr 1
  exact time_spatial_comm hU (mark_jointly_smooth C G n hT hα hs) j hp
theorem physical_mark_jets {ι σ : Type*} [Fintype ι] [Fintype σ] (C : σ → Contour)
    (G : ∀ i, OnContour (C i)) (n : ℕ) {α : ℝ → Shape ι} {t : ℝ}
    (hα : ContDiffAt ℝ ∞ α t) (hsafe : Safe C n (α t))
    {U : Set ℂ} (hU : IsOpen U) (hoff : ∀ w ∈ U, ∀ i, site ((α t).1 i) ≠ w) :
    AtomicQuotientJets.Jets t U (fun s w => physicalMark C G n (α s) w) := by
  let v := fun s => pairedAtomVelocity C G n (α s)
  have hv : ContDiffAt ℝ ∞ v t :=
    ((smooth_paired C G n).contDiffAt ((isOpen_safe C n).mem_nhds hsafe)).comp t hα
  have hz : AtomicQuotientJets.Jets t U (fun _ w => w) :=
    AtomicQuotientJets.spaceOnly fun _ _ => analyticAt_id
  have hnz : AtomicQuotientJets.Jets t U (fun _ w => -w) :=
    AtomicQuotientJets.spaceOnly fun _ _ => analyticAt_id.neg
  unfold physicalMark exponentVelocity
  apply AtomicQuotientJets.Jets.mul hU (AtomicQuotientJets.timeOnly contDiffAt_const)
  apply AtomicQuotientJets.Jets.sum hU
  intro i _
  let a := fun s => site ((α s).1 i)
  have ha : ContDiffAt ℝ ∞ a t := by
    change ContDiffAt ℝ ∞ (fun s => exp (ofRealCLM ((α s).1 i) * I)) t
    fun_prop
  have hdist := (AtomicQuotientJets.timeOnly (s := U) ha).add hU hnz
  have hinv := hdist.inv hU (fun w hw => by
    simpa [sub_eq_add_neg, a] using sub_ne_zero.mpr (hoff w hw i))
  have ht1 : ContDiffAt ℝ ∞ (fun s => ofRealCLM ((v s).2 i)) t := by fun_prop
  have ht2 : ContDiffAt ℝ ∞ (fun s => -(2 * ofRealCLM ((α s).2 i) * a s * I *
      ofRealCLM ((v s).1 i))) t := by fun_prop
  have he := ((AtomicQuotientJets.timeOnly ht1).mul hU
    (((AtomicQuotientJets.timeOnly ha).add hU hz).mul hU hinv)).add hU
    (((AtomicQuotientJets.timeOnly ht2).mul hU hz).mul hU (hinv.mul hU hinv))
  convert he using 1
  funext s w
  dsimp only [AtomMotion.kernel, a, v, ofRealCLM_apply]
  simp only [div_eq_mul_inv, ← inv_pow, sub_eq_add_neg]
  ring
def markJet {ι σ : Type*} [Fintype ι] [Fintype σ] (C : σ → Contour)
    (G : ∀ i, OnContour (C i)) (n : ℕ) (α : ℝ → Shape ι) (t : ℝ) (j : ℕ) (w : ℂ) : ℂ :=
  iteratedDeriv j (fun s => physicalMark C G n (α s) w) t
theorem analytic_markJet {ι σ : Type*} [Fintype ι] [Fintype σ] (C : σ → Contour)
    (G : ∀ i, OnContour (C i)) (n : ℕ) {α : ℝ → Shape ι} {t : ℝ}
    (hα : ContDiffAt ℝ ∞ α t) (hsafe : Safe C n (α t)) (j : ℕ) {w : ℂ}
    (hoff : ∀ i, site ((α t).1 i) ≠ w) :
    AnalyticAt ℂ (markJet C G n α t j) w := by
  let U : Set ℂ := ⋂ i, {z | site ((α t).1 i) ≠ z}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_ne_fun continuous_const continuous_id
  exact (physical_mark_jets C G n hα hsafe hU (fun _ hz => mem_iInter.mp hz)).analytic j w
    (mem_iInter.mpr hoff)
end Krzyz.MixedAtomicPhase

end
end Source_Krzyz_MixedAtomicPhase

-- Source file: Krzyz/PhysicalStationaryY.lean
section Source_Krzyz_PhysicalStationaryY

noncomputable section
namespace Krzyz.PhysicalStationaryY
open Complex Filter Metric Set AtomMotion ContourAtomMotion ContourReflection
open SpatialCoefficientSplit FourierDefectMotion PhysicalCubic PhysicalObjectiveJets
open PhysicalYFourier PhysicalYForcing PhysicalFourierMixed PhysicalInteriorPhase
open MovingQuotientJets AtomicQuotientJets MixedAtomicPhase
open scoped ComplexConjugate ContDiff Topology
variable {ι σ : Type*} [Fintype ι] [Fintype σ]
structure InitialDisks (P : PairedPath ι σ) (t : ℝ) where
  V : σ → ℂ → ℂ
  R : σ → ℂ → ℂ
  regularV : ∀ j, DifferentiableOn ℂ (V j)
    (closedBall (P.C j).center (P.C j).radius)
  regularR : ∀ j, DifferentiableOn ℂ (R j)
    (closedBall (P.C j).center (P.C j).radius)
  otherExterior : ∀ j w, w ∈ closedBall (P.C j).center (P.C j).radius →
    ∀ k, k ≠ j → w ∉ closedBall (P.C k).center (P.C k).radius
  reflectedExterior : ∀ j w, w ∈ closedBall (P.C j).center (P.C j).radius →
    ∀ k, reflect w ∉ closedBall (P.C k).center (P.C k).radius
  offAtom : ∀ j w, w ∈ closedBall (P.C j).center (P.C j).radius →
    ∀ i, site ((P.α t).1 i) ≠ w
  slopeNonzero : ∀ j w, w ∈ closedBall (P.C j).center (P.C j).radius →
    w ≠ (P.C j).center → phaseDeriv P.n (P.α t) w ≠ 0
  stationary : ∀ j w, w ∈ closedBall (P.C j).center (P.C j).radius →
    lowerSpatial P.n (P.α t) w = phaseDeriv P.n (P.α t) w * V j w
  angularV : ∀ j w, w ∈ closedBall (P.C j).center (P.C j).radius →
    I * w / (P.n : ℂ) * deriv (V j) w = phaseDeriv P.n (P.α t) w * R j w
def scalarCorrection (P : PairedPath ι σ) (t : ℝ) : ℂ :=
  let res := jointResidue P.C P.mark (phaseDeriv P.n (P.α t)) (lowerMultiplier P.n (P.α t))
  (res - conj res) / (2 * I)
theorem hasDerivAt_Y_stationary (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    (D : InitialDisks P t) (j : σ) {w : ℂ} (hin : w ∈ ball (P.C j).center (P.C j).radius) :
    HasDerivAt (fun s => Y (fun x => lowerPart P.n (diskFunction (P.α x))) s w)
      (-physicalMark P.C P.G P.n (P.α t) w * D.V j w + scalarCorrection P t) t := by
  have hcl := ball_subset_closedBall hin
  have hw : w ≠ 0 := fun h => P.omitZero j (h ▸ hcl)
  have hwa (k : σ) (u : sphere (P.C k).center (P.C k).radius) : w ≠ (u : ℂ) := by
    intro e
    by_cases hk : k = j
    · subst k
      exact (ne_of_lt hin) (e ▸ u.property)
    · exact D.otherExterior j w hcl k hk (e ▸ sphere_subset_closedBall u.property)
  have hwra (k : σ) (u : sphere (P.C k).center (P.C k).radius) : reflect w ≠ (u : ℂ) :=
    fun e => D.reflectedExterior j w hcl k (e ▸ sphere_subset_closedBall u.property)
  have hα : ContDiffAt ℝ ∞ P.α t :=
    P.smooth.contDiffAt (P.timeOpen.mem_nhds ht)
  have hs : ∀ᶠ x in 𝓝 t, Safe P.C P.n (P.α x) := by
    filter_upwards [P.timeOpen.mem_nhds ht] with x hx
    exact P.safe x hx
  have h := hasDerivAt_Y_paired_motion P.G P.hn P.timeOpen ht (contDiffOn_infty.mp P.smooth 1)
    P.ode (P.safe t ht) P.rpos P.rlt P.mark P.trace P.hol P.pos P.omitZero P.exterior
    P.reflectedExterior P.insideSources hw hwa hwra
  have hV (k : σ) (z : sphere (P.C k).center (P.C k).radius) :
      D.V k z = iteratedDeriv 0 (fun x => lowerSpatial P.n (P.α x) z /
        phaseDeriv P.n (P.α x) z) t := by
    rw [iteratedDeriv_zero, D.stationary k z (sphere_subset_closedBall z.property)]
    exact (mul_div_cancel_left₀ _ ((P.safe t ht) k z).2.2).symm
  have hproj := iteratedDeriv_jointProject_eq_neg_local (P.safe t ht) hs hα P.G P.mark D.V
    0 P.trace hV P.hol D.regularV P.pos P.omitZero j hin
    (D.otherExterior j w hcl) (D.reflectedExterior j w hcl)
  rw [iteratedDeriv_zero] at hproj
  change HasDerivAt _ (-pairedVelocity P.C P.G P.n (P.α t) w *
    lowerSpatial P.n (P.α t) w +
    jointProject P.C P.mark (phaseDeriv P.n (P.α t)) (lowerSpatial P.n (P.α t)) w +
    scalarCorrection P t) t at h
  rw [hproj, D.stationary j w hcl] at h
  rw [mark_eq_mark_add_slope_raw_inside P.G (P.safe t ht) P.mark P.trace P.hol P.pos
    P.omitZero j hin (D.otherExterior j w hcl) (D.reflectedExterior j w hcl) (D.offAtom j w hcl)]
  convert h using 1
  ring
theorem hasDerivAt_quotient_stationary_interior (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    (D : InitialDisks P t) (j : σ) {w : ℂ} (hin : w ∈ ball (P.C j).center (P.C j).radius)
    (hnotcenter : w ≠ (P.C j).center) :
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
    filter_upwards [isOpen_ball.mem_nhds hin] with z hz
    simpa only [timeDeriv, iteratedDeriv_one] using (hasDerivAt_Y_stationary P ht D j hz).deriv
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
  have hang : a * deriv (D.V j) w = d w * D.R j w := D.angularV j w hcl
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
    (D : InitialDisks P t) (j : σ) {w : ℂ} (hcl : w ∈ closedBall (P.C j).center (P.C j).radius)
    (hnotcenter : w ≠ (P.C j).center) :
    HasDerivAt (fun s => lowerSpatial P.n (P.α s) w / phaseDeriv P.n (P.α s) w)
      (-physicalMark P.C P.G P.n (P.α t) w * D.R j w) t := by
  let K := closedBall (P.C j).center (P.C j).radius
  let Ω := ball (P.C j).center (P.C j).radius \ {(P.C j).center}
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
    exact hb.neg.mul ((D.regularR j).continuousOn w hcl)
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
end Krzyz.PhysicalStationaryY

end
end Source_Krzyz_PhysicalStationaryY

-- Source file: Krzyz/PhysicalYCorrection.lean
section Source_Krzyz_PhysicalYCorrection

noncomputable section
namespace Krzyz.PhysicalYCorrection
open Complex Metric Set Filter AtomMotion ContourAtomMotion ContourReflection
open PhysicalObjectiveJets PhysicalYFourier PhysicalObjectiveResidue FixedTraceJets FourierDefectMotion
open scoped ComplexConjugate ContDiff Topology
def inverseCoordinate (c : Contour)
    (h0 : ∀ z : sphere c.center c.radius, (z : ℂ) ≠ 0) : OnContour c :=
  ⟨fun z => (z : ℂ)⁻¹, continuous_subtype_val.inv₀ h0⟩
def lowerTrace {ι : Type*} [Fintype ι] (n : ℕ) (c : Contour)
    (h0 : ∀ z : sphere c.center c.radius, (z : ℂ) ≠ 0) (p : Shape ι) : OnContour c :=
  ∑ l ∈ Finset.range n, mode n p l • (inverseCoordinate c h0) ^ (n-l)
def reflectedTrace {ι : Type*} [Fintype ι] (n : ℕ) (c : Contour)
    (p : Shape ι) : OnContour c :=
  ∑ l ∈ Finset.range n, conj (mode n p l) •
    (⟨Subtype.val, continuous_subtype_val⟩ : OnContour c) ^ (n-l)
theorem lowerTrace_eval {ι : Type*} [Fintype ι] (n : ℕ) (c : Contour)
    (h0 : ∀ z : sphere c.center c.radius, (z : ℂ) ≠ 0) (p : Shape ι)
    (z : sphere c.center c.radius) :
    lowerTrace n c h0 p z = lowerMultiplier n p z := by
  rw [lower_eq_sum]
  simp [lowerTrace, inverseCoordinate, smul_eq_mul]
theorem reflectedTrace_eval {ι : Type*} [Fintype ι] (n : ℕ) (c : Contour)
    (p : Shape ι) (z : sphere c.center c.radius) :
    reflectedTrace n c p z = sharp (lowerMultiplier n p) z := by
  unfold sharp
  rw [reflected_eq_sum]
  simp [reflectedTrace, smul_eq_mul]
def responseTrace (c : Contour)
    (h0 : ∀ z : sphere c.center c.radius, (z : ℂ) ≠ 0) : OnContour c →L[ℝ] ℂ :=
  ((2 * (Real.pi : ℂ) * I)⁻¹) •
    ((integrate c).comp (ContinuousLinearMap.mul ℝ (OnContour c) (inverseCoordinate c h0)))
theorem response_eq_trace {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} {n : ℕ} {p : Shape ι} (hs : Safe C n p) (k : σ)
    (h0 : ∀ z : sphere (C k).center (C k).radius, (z : ℂ) ≠ 0)
    (M H : OnContour (C k)) (G J : ℂ → ℂ)
    (hG : ∀ z : sphere (C k).center (C k).radius, G z = M z)
    (hJ : ∀ z : sphere (C k).center (C k).radius, J z = H z) :
    response (C k) G (phaseDeriv n p) J =
      responseTrace (C k) h0 ((M * H) * Ring.inverse (phaseMap (C k) n p)) := by
  change _ = (2 * (Real.pi : ℂ) * I)⁻¹ *
    integrate (C k) (inverseCoordinate (C k) h0 * ((M * H) * Ring.inverse (phaseMap (C k) n p)))
  rw [response, integrate_eq_circleIntegral]
  congr 1
  apply circleIntegral.integral_congr (C k).nonneg
  intro u hu
  dsimp only
  let z : sphere (C k).center (C k).radius := ⟨u, hu⟩
  rw [extend_apply _ _ hu]
  change _ = (inverseCoordinate (C k) h0 * ((M * H) * Ring.inverse (phaseMap (C k) n p))) z
  rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply,
    phaseMap_inverse_apply_of_safe hs k z, ← hG z, ← hJ z]
  change G u / phaseDeriv n p u * J u / u = u⁻¹ * (G u * J u * (phaseDeriv n p u)⁻¹)
  simp only [div_eq_mul_inv]
  ring
theorem smooth_jointResidue_lowerMultiplier {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} {α : ℝ → Shape ι} {n : ℕ} {t : ℝ}
    (hs : Safe C n (α t)) (hsafe : ∀ᶠ x in 𝓝 t, Safe C n (α x))
    (hα : ContDiffAt ℝ ∞ α t) (M : ∀ k, OnContour (C k)) (G : σ → ℂ → ℂ)
    (hG : ∀ k (z : sphere (C k).center (C k).radius), G k z = M k z) :
    ContDiffAt ℝ ∞ (fun x =>
      jointResidue C G (phaseDeriv n (α x)) (lowerMultiplier n (α x))) t := by
  let hnz (k : σ) (z : sphere (C k).center (C k).radius) := (hs k z).1
  let Hp (k : σ) (p : Shape ι) := lowerTrace n (C k) (hnz k) p
  let Hm (k : σ) (p : Shape ι) := reflectedTrace n (C k) p
  have hp (k : σ) : ContDiff ℝ ∞ (Hp k) := by
    unfold Hp lowerTrace
    apply ContDiff.sum
    intro l _
    exact (smooth_mode (ι := ι) n l).smul contDiff_const
  have hm (k : σ) : ContDiff ℝ ∞ (Hm k) := by
    unfold Hm reflectedTrace
    apply ContDiff.sum
    intro l _
    exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp
      (smooth_mode (ι := ι) n l)).smul contDiff_const
  let T (k : σ) := responseTrace (C k) (hnz k)
  let Q (k : σ) (H : Shape ι → OnContour (C k)) (x : ℝ) :=
    (M k * H (α x)) * Ring.inverse (phaseMap (C k) n (α x))
  have hQ (k : σ) (H : Shape ι → OnContour (C k)) (hH : ContDiff ℝ ∞ H) :
      ContDiffAt ℝ ∞ (fun x => T k (Q k H x)) t :=
    (T k).contDiff.contDiffAt.comp t
      (smooth_density hs k (contDiffAt_const.mul (hH.contDiffAt.comp t hα)) hα)
  have he : (fun x => ∑ k, (T k (Q k (Hp k) x) - conj (T k (Q k (Hm k) x)))) =ᶠ[𝓝 t]
      (fun x => jointResidue C G (phaseDeriv n (α x)) (lowerMultiplier n (α x))) := by
    filter_upwards [hsafe] with x hx
    unfold jointResidue
    apply Finset.sum_congr rfl
    intro k _
    rw [response_eq_trace hx k (hnz k) (M k) (Hp k (α x)) (G k)
      (lowerMultiplier n (α x)) (hG k) (fun z => (lowerTrace_eval n _ _ _ z).symm),
      response_eq_trace hx k (hnz k) (M k) (Hm k (α x)) (G k)
        (sharp (lowerMultiplier n (α x))) (hG k) (fun z => (reflectedTrace_eval n _ _ z).symm)]
  apply ContDiffAt.congr_of_eventuallyEq _ he.symm
  apply ContDiffAt.sum
  intro k _
  exact (hQ k (Hp k) (hp k)).sub
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp t (hQ k (Hm k) (hm k)))
theorem smooth_scalarCorrection {ι σ : Type*} [Fintype ι] [Fintype σ]
    {C : σ → Contour} {α : ℝ → Shape ι} {n : ℕ} {t : ℝ}
    (hs : Safe C n (α t)) (hsafe : ∀ᶠ x in 𝓝 t, Safe C n (α x))
    (hα : ContDiffAt ℝ ∞ α t) (M : ∀ k, OnContour (C k)) (G : σ → ℂ → ℂ)
    (hG : ∀ k (z : sphere (C k).center (C k).radius), G k z = M k z) :
    ContDiffAt ℝ ∞ (fun x =>
      (jointResidue C G (phaseDeriv n (α x)) (lowerMultiplier n (α x)) -
       conj (jointResidue C G (phaseDeriv n (α x)) (lowerMultiplier n (α x)))) / (2 * I)) t := by
  have h := smooth_jointResidue_lowerMultiplier hs hsafe hα M G hG
  exact (h.sub ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp t h)).div_const _
end Krzyz.PhysicalYCorrection

end
end Source_Krzyz_PhysicalYCorrection

-- Source file: Krzyz/PhysicalRegularTransport.lean
section Source_Krzyz_PhysicalRegularTransport

noncomputable section
namespace Krzyz.PhysicalRegularTransport
open Complex Filter Set Metric AtomMotion ContourAtomMotion ContourReflection
open PhysicalCubic PhysicalStationaryY PhysicalInteriorPhase MixedAtomicPhase
  PhysicalYForcing PhysicalYFourier PhysicalFourierMixed FourierDefectMotion
  MovingQuotientJets SpatialCoefficientSplit
open scoped ContDiff Topology ComplexConjugate
variable {ι σ : Type*} [Fintype ι] [Fintype σ]
def quotientJet (P : PairedPath ι σ) (t : ℝ) (q : ℕ) (w : ℂ) : ℂ :=
  iteratedDeriv q (fun s => lowerSpatial P.n (P.α s) w / phaseDeriv P.n (P.α s) w) t
theorem lower_timeJet_of_regular_quotient (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    (D : InitialDisks P t) (q : ℕ) (S : σ → ℂ → ℂ)
    (hS : ∀ k w, w ∈ closedBall (P.C k).center (P.C k).radius →
      w ≠ (P.C k).center → S k w = quotientJet P t q w)
    (hSreg : ∀ k, DifferentiableOn ℂ (S k) (closedBall (P.C k).center (P.C k).radius))
    (j : σ) {w : ℂ} (hin : w ∈ ball (P.C j).center (P.C j).radius)
    (hnc : w ≠ (P.C j).center) :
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
  have hor (i : σ) : reflect w ∉ sphere (P.C i).center (P.C i).radius :=
    fun hh => D.reflectedExterior j w hcl i (sphere_subset_closedBall hh)
  have haf : ∀ᶠ s in 𝓝 t, ∀ i, site ((P.α s).1 i) ≠ w := by
    apply eventually_all.mpr
    intro i
    have hc : ContDiffAt ℝ ∞ (fun s => site ((P.α s).1 i)) t := by
      change ContDiffAt ℝ ∞ (fun s => exp (ofRealCLM ((P.α s).1 i) * I)) t
      fun_prop
    exact hc.continuousAt.eventually_ne (ha i)
  have hy : deriv Yw =ᶠ[𝓝 t] fun s =>
      (P.mark j w - B s w) * Q s + H s + scalarCorrection P s := by
    filter_upwards [P.timeOpen.mem_nhds ht, haf, hD.continuousAt.eventually_ne hd]
      with s hsT has' hds'
    have hy := hasDerivAt_Y_paired_motion P.G P.hn P.timeOpen hsT (P.smooth.of_le (by norm_num))
      P.ode (P.safe s hsT) P.rpos P.rlt P.mark P.trace P.hol P.pos P.omitZero P.exterior
      P.reflectedExterior P.insideSources hw (fun i u he => ho i (he ▸ u.property))
      (fun i u he => hor i (he ▸ u.property))
    have he := mark_eq_mark_add_slope_raw_inside P.G (P.safe s hsT) P.mark P.trace P.hol P.pos
      P.omitZero j hin (D.otherExterior j w hcl) (D.reflectedExterior j w hcl) has'
    change deriv Yw s = _
    change HasDerivAt Yw (-(pairedVelocity _ _ _ _ w) * J s w + H s +
      scalarCorrection P s) s at hy
    rw [hy.deriv]
    have hcore : -(pairedVelocity P.C P.G P.n (P.α s) w) * J s w =
        (P.mark j w - B s w) * Q s := by
      let v := pairedVelocity P.C P.G P.n (P.α s) w
      have hd' : d s w ≠ 0 := hds'
      have hc : P.mark j w - B s w = (-v) * d s w := by
        change P.mark j w - physicalMark P.C P.G P.n (P.α s) w = _
        rw [he]
        change P.mark j w - (P.mark j w + d s w * v) = _
        ring
      change (-v) * J s w = (P.mark j w - B s w) * (J s w / d s w)
      rw [hc, mul_assoc, mul_div_cancel₀ _ hd']
    rw [hcore]
  have hrim (k : σ) (z : sphere (P.C k).center (P.C k).radius) :
      S k z = iteratedDeriv q (fun s => J s z / d s z) t := by
    apply hS k _ (sphere_subset_closedBall z.property)
    intro hz
    have he := z.property
    rw [mem_sphere, hz, dist_self] at he
    exact (P.pos k).ne' he.symm
  have hproj : iteratedDeriv q H t = -(P.mark j w * S j w) :=
    iteratedDeriv_jointProject_eq_neg_local (P.safe t ht) hs hα P.G P.mark S q P.trace
      hrim P.hol hSreg P.pos P.omitZero j hin
      (D.otherExterior j w hcl) (D.reflectedExterior j w hcl)
  have hHs : ContDiffAt ℝ q H t :=
    contDiffAt_infty.mp (smooth_jointProject_lowerSpatial (P.safe t ht) hs hα P.G P.mark
      P.trace ho hor) q
  have hCs : ContDiffAt ℝ q (scalarCorrection P) t :=
    contDiffAt_infty.mp (PhysicalYCorrection.smooth_scalarCorrection (P.safe t ht) hs hα
      P.G P.mark P.trace) q
  have hBs : ContDiffAt ℝ q (fun s => B s w) t := contDiffAt_infty.mp hB q
  have hQs : ContDiffAt ℝ q Q t := contDiffAt_infty.mp hQ q
  have hms : ContDiffAt ℝ q (fun s => (P.mark j w - B s w) * Q s) t :=
    (contDiffAt_const.sub hBs).mul hQs
  have hmul :
      iteratedDeriv q (fun s => (P.mark j w - B s w) * Q s) t =
      P.mark j w * quotientJet P t q w -
        ObjectiveResidue.jetMul (fun i => markJet P.C P.G P.n P.α t i w)
          (fun i => quotientJet P t i w) q := by
    have he : (fun s => (P.mark j w - B s w) * Q s) =
        fun s => P.mark j w * Q s - B s w * Q s := by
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
end Krzyz.PhysicalRegularTransport

end
end Source_Krzyz_PhysicalRegularTransport

-- Source file: Krzyz/PhysicalCubicTransport.lean
section Source_Krzyz_PhysicalCubicTransport

noncomputable section
namespace Krzyz.PhysicalCubicTransport
open Complex Filter Set Metric AtomMotion ContourAtomMotion ContourReflection
  SpatialCoefficientSplit PhysicalCubic PhysicalStationaryY PhysicalInteriorPhase
  MixedAtomicPhase PhysicalYForcing PhysicalYFourier PhysicalObjectiveJets
  FourierDefectMotion MovingQuotientJets PhysicalFourierMixed
open scoped ContDiff Topology ComplexConjugate
variable {ι σ : Type*} [Fintype ι] [Fintype σ]
def quotient (P : PairedPath ι σ) (s : ℝ) (w : ℂ) : ℂ :=
  lowerSpatial P.n (P.α s) w / phaseDeriv P.n (P.α s) w
theorem spatial_jet_domains (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    {w : ℂ} (hw : w ≠ 0) (ha : ∀ i, site ((P.α t).1 i) ≠ w)
    (hd : phaseDeriv P.n (P.α t) w ≠ 0) :
    (∀ j, AnalyticAt ℂ (timeDeriv (quotient P) t j) w) ∧
      ContDiffAt ℝ ∞ (fun s => quotient P s w) t ∧
      ContDiffAt ℝ ∞ (fun s => phaseDeriv P.n (P.α s) w) t ∧
      ContDiffAt ℝ ∞ (fun s => physicalMark P.C P.G P.n (P.α s) w) t := by
  let E : Set ℂ := {z | z ≠ 0} ∩ ⋂ i, {z | site ((P.α t).1 i) ≠ z}
  have hE : IsOpen E := (isOpen_ne_fun continuous_id continuous_const).inter
    (isOpen_iInter_of_finite fun _ => isOpen_ne_fun continuous_const continuous_id)
  have hwE : w ∈ E := ⟨hw, mem_iInter.mpr ha⟩
  have hα := P.smooth.contDiffAt (P.timeOpen.mem_nhds ht)
  have dJ := AtomicQuotientJets.phaseDeriv_jets P.n hα hE
    (fun _ hz => mem_iInter.mp hz.2)
  have dOpen : IsOpen {z ∈ E | phaseDeriv P.n (P.α t) z ≠ 0} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hzero : timeDeriv (fun s u => phaseDeriv P.n (P.α s) u) t 0 =
        phaseDeriv P.n (P.α t) := by funext u; simp [timeDeriv]
    have hcont := (dJ.analytic 0 z hz.1).continuousAt
    rw [hzero] at hcont
    exact inter_mem (hE.mem_nhds hz.1) (hcont.eventually_ne hz.2)
  let O := {z ∈ E | phaseDeriv P.n (P.α t) z ≠ 0}
  have hwO : w ∈ O := ⟨hwE, hd⟩
  have dO := AtomicQuotientJets.phaseDeriv_jets P.n hα dOpen
    (fun _ hz => mem_iInter.mp hz.1.2)
  have nO := Yspatial_jets P.n hα dOpen (fun _ hz => hz.1.1)
  have qO := nO.mul dOpen (dO.inv dOpen (fun _ hz => hz.2))
  have bE := physical_mark_jets P.C P.G P.n hα (P.safe t ht) hE
    (fun _ hz => mem_iInter.mp hz.2)
  have he : quotient P = fun s u => Yspatial (lowerMultiplier P.n (P.α s)) u *
      (phaseDeriv P.n (P.α s) u)⁻¹ := by funext s u; exact div_eq_mul_inv _ _
  rw [he]
  exact ⟨fun j => qO.analytic j w hwO, qO.smooth w hwO, dJ.smooth w hwE, bE.smooth w hwE⟩
theorem second_Y (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T) (D : InitialDisks P t)
    (j : σ) {w : ℂ} (hin : w ∈ ball (P.C j).center (P.C j).radius)
    (hnc : w ≠ (P.C j).center) :
    timeDeriv (Y (fun s => lowerPart P.n (diskFunction (P.α s)))) t 2 w =
      -markJet P.C P.G P.n P.α t 1 w * D.V j w +
        (physicalMark P.C P.G P.n (P.α t) w)^2 * D.R j w + deriv (scalarCorrection P) t := by
  let B := physicalMark P.C P.G P.n (P.α t)
  let S i z := -B z * D.R i z
  have hSr (i : σ) : DifferentiableOn ℂ (S i) (closedBall (P.C i).center (P.C i).radius) := by
    intro z hz
    have hB := (analytic_mark_fixed P.C P.G P.n (P.α t) (D.offAtom i z hz)).differentiableAt
    exact hB.differentiableWithinAt.neg.mul (D.regularR i z hz)
  have hSt (i : σ) (z : ℂ) (hz : z ∈ closedBall (P.C i).center (P.C i).radius)
      (hn : z ≠ (P.C i).center) : S i z = PhysicalRegularTransport.quotientJet P t 1 z := by
    simpa only [PhysicalRegularTransport.quotientJet, iteratedDeriv_one] using
      (hasDerivAt_quotient_stationary P ht D i hz hn).deriv.symm
  have hcl := ball_subset_closedBall hin
  have hd := D.slopeNonzero j w hcl hnc
  have hq0 : PhysicalRegularTransport.quotientJet P t 0 w = D.V j w := by
    change lowerSpatial _ _ w / phaseDeriv _ _ w = _
    exact (div_eq_iff hd).mpr (by rw [D.stationary j w hcl, mul_comm])
  have hq1 := (hSt j w hcl hnc).symm
  have h := PhysicalRegularTransport.lower_timeJet_of_regular_quotient P ht D 1 S hSt hSr j hin hnc
  simp only [ObjectiveResidue.jetMul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self,
    iteratedDeriv_one, hq0, hq1] at h
  refine h.trans ?_
  dsimp only [markJet, S, B]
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
    (D : InitialDisks P t) (j : σ) {w : ℂ} (hin : w ∈ ball (P.C j).center (P.C j).radius)
    (hnc : w ≠ (P.C j).center) :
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
  have hR := (D.regularR j w hcl).differentiableAt
    (mem_of_superset (isOpen_ball.mem_nhds hin) ball_subset_closedBall)
  have hY : timeDeriv YF t 2 =ᶠ[𝓝 w] fun z =>
      -K z * D.V j z + B z^2 * D.R j z + deriv (scalarCorrection P) t := by
    filter_upwards [isOpen_ball.mem_nhds hin, eventually_ne_nhds hnc] with z hz hz'
    exact second_Y P ht D j hz hz'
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
  obtain ⟨_, hqs, hds, _⟩ := spatial_jet_domains P ht hw ha hd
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
    (Kz := deriv K w) (S := iteratedDeriv 2 Q t) hd (D.angularV j w hcl)
  refine hj2.trans (hmul.symm.trans ?_)
  rw [hs1, hs2, hq1, hq0]
  ring
theorem second_quotient_on_closedDisk (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    (D : InitialDisks P t) (j : σ)
    (hR : AnalyticOnNhd ℂ (D.R j) (closedBall (P.C j).center (P.C j).radius))
    {w : ℂ} (hcl : w ∈ closedBall (P.C j).center (P.C j).radius)
    (hnc : w ≠ (P.C j).center) :
    timeDeriv (quotient P) t 2 w =
      (physicalMark P.C P.G P.n (P.α t) w)^2 *
        ((I*w/(P.n:ℂ)) * deriv (D.R j) w) / phaseDeriv P.n (P.α t) w -
      markJet P.C P.G P.n P.α t 1 w * D.R j w := by
  let U := ball (P.C j).center (P.C j).radius \ {(P.C j).center}
  have hw : w ≠ 0 := fun he => P.omitZero j (he ▸ hcl)
  have ha := D.offAtom j w hcl
  have hd := D.slopeNonzero j w hcl hnc
  have hα := P.smooth.contDiffAt (P.timeOpen.mem_nhds ht)
  have hleft := ((spatial_jet_domains P ht hw ha hd).1 2).continuousAt
  have hB := (analytic_mark_fixed P.C P.G P.n (P.α t) ha).continuousAt
  have hK := (analytic_markJet P.C P.G P.n hα (P.safe t ht) 1 ha).continuousAt
  have hD : ContinuousAt (phaseDeriv P.n (P.α t)) w := by
    unfold phaseDeriv
    fun_prop (disch := first | exact sub_ne_zero.mpr (ha _) | exact pow_ne_zero _ (sub_ne_zero.mpr (ha _)))
  have hr := hR w hcl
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
  exact second_quotient_interior P ht D j hz.1 hz.2
end Krzyz.PhysicalCubicTransport

end
end Source_Krzyz_PhysicalCubicTransport

-- Source file: Krzyz/PhysicalCubicResidue.lean
section Source_Krzyz_PhysicalCubicResidue

noncomputable section
namespace Krzyz.PhysicalCubicResidue
open Complex Filter Metric Set AtomMotion ContourAtomMotion ContourReflection
open PhysicalCubic PhysicalStationaryY PhysicalObjectiveJets PhysicalYForcing
  PhysicalInteriorPhase MixedAtomicPhase FourierDefectMotion MovingQuotientJets
  FixedTraceJets DiskProjectionGerms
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
theorem timeJet_paired_eq_spatial {ι : Type*} [Fintype ι] (n : ℕ)
    (α : ℝ → Shape ι) (F : ℂ → ℂ) (t : ℝ) (q : ℕ) (w : ℂ) :
    timeDeriv (fun s z => pairedNumerator n (α s) F z / phaseDeriv n (α s) z) t q w =
      (F w * (-I / w)) * iteratedDeriv q
        (fun s => lowerSpatial n (α s) w / phaseDeriv n (α s) w) t := by
  rw [timeDeriv_pairedNumerator_div n α F t q w]
  have he : (fun s => unmarkedResponse n (α s) w) =
      fun s => (-I / w) * (lowerSpatial n (α s) w / phaseDeriv n (α s) w) := by
    funext s
    simp only [unmarkedResponse, lowerSpatial, Yspatial, sharp, div_eq_mul_inv,
      mul_inv_rev, inv_I]
    linear_combination (norm := ring_nf)
      (lowerMultiplier n (α s) w - conj (lowerMultiplier n (α s) (reflect w))) *
      (phaseDeriv n (α s) w)⁻¹ * w⁻¹ * (Complex.I_sq)
  simp only [timeDeriv, he, iteratedDeriv_const_mul_field, mul_assoc]
end Krzyz.PhysicalCubicResidue

end
end Source_Krzyz_PhysicalCubicResidue

-- Source file: Krzyz/Canonical.lean
section Source_Krzyz_Canonical

namespace Krzyz
theorem denom_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 := by
  intro he
  have hm : w = -1 := by
    calc
      w = (1 + w) - 1 := by ring
      _ = -1 := by rw [he]; simp
  simp [hm] at hw
theorem cayley_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < ((1 - w) / (1 + w)).re := by
  have hpos : 0 < 1 - Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w, mul_pos (sub_pos.mpr hw) (by linarith [norm_nonneg w] : 0 < 1 + ‖w‖)]
  have hre : ((1 - w) / (1 + w)).re = (1 - Complex.normSq w) / Complex.normSq (1 + w) := by
    rw [Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
      Complex.one_im, zero_sub, zero_add, Complex.normSq_apply]
    ring
  rw [hre]
  exact div_pos hpos (Complex.normSq_pos.mpr (denom_ne_zero hw))
theorem model_admissible {n : ℕ} (hn : 0 < n) {η ξ : ℂ} (hη : ‖η‖ = 1) (hξ : ‖ξ‖ = 1) :
    Admissible (model n η ξ) := by
  have hd {z : ℂ} (hz : z ∈ disk) : ‖ξ * z ^ n‖ < 1 := by
    rw [norm_mul, norm_pow, hξ, one_mul]
    exact pow_lt_one₀ (norm_nonneg z) (mem_disk.mp hz) hn.ne'
  constructor
  · intro z hz
    have hden := denom_ne_zero (hd hz)
    unfold model
    fun_prop (disch := exact hden)
  · intro z hz
    have hη₀ : η ≠ 0 := by
      intro h
      simp [h] at hη
    constructor
    · exact mul_ne_zero hη₀ (Complex.exp_ne_zero _)
    · rw [model, norm_mul, hη, one_mul, Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
      exact neg_neg_of_pos (cayley_re_pos (hd hz))
end Krzyz

end Source_Krzyz_Canonical

-- Source file: Krzyz/Sharpness.lean
section Source_Krzyz_Sharpness

open Filter
open scoped Topology
namespace Krzyz
theorem iteratedDeriv_monomial_comp {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    {d : ℂ} (hd : HasDerivAt F d 0) {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n (fun z : ℂ => F (z ^ n)) 0 = (n.factorial : ℂ) * d := by
  let R : ℂ → ℂ := fun w => F w - (F 0 + d * w)
  have hR : AnalyticAt ℂ R 0 := by
    dsimp [R]
    fun_prop
  have hL : HasDerivAt (fun w : ℂ => F 0 + d * w) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul d).const_add (F 0))
  have hRd : HasDerivAt R 0 0 := by
    simpa [R] using hd.fun_sub hL
  have hord : (↑(2 : ℕ) : ℕ∞) ≤ analyticOrderAt R 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR).mpr
    intro i hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · simp [R]
    · simpa using hRd.deriv
  obtain ⟨G, hG, hRG⟩ := (natCast_le_analyticOrderAt hR).mp hord
  have hp0 : (0 : ℂ) ^ n = 0 := zero_pow (Nat.ne_of_gt hn)
  have hp : AnalyticAt ℂ (fun z : ℂ => z ^ n) 0 := by fun_prop
  let S : ℂ → ℂ := fun z => R (z ^ n)
  have hS : AnalyticAt ℂ S 0 := by
    exact hR.fun_comp_of_eq hp hp0
  have ht : Tendsto (fun z : ℂ => z ^ n) (𝓝 0) (𝓝 0) := by
    simpa [hp0] using hp.continuousAt.tendsto
  have hSord : (↑(n * 2) : ℕ∞) ≤ analyticOrderAt S 0 := by
    apply (natCast_le_analyticOrderAt hS).mpr
    have hGC : AnalyticAt ℂ (fun z : ℂ => G (z ^ n)) 0 :=
      hG.fun_comp_of_eq hp hp0
    refine ⟨fun z => G (z ^ n), hGC, ?_⟩
    filter_upwards [ht.eventually hRG] with z hz
    simpa only [S, sub_zero, smul_eq_mul, pow_mul] using hz
  have hSderiv : iteratedDeriv n S 0 = 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hS).mp hSord n (by omega)
  have hsplit : (fun z : ℂ => F (z ^ n)) = fun z => F 0 + (d * z ^ n + S z) := by
    funext z
    dsimp [R, S]
    ring
  have hPow : AnalyticAt ℂ (fun z : ℂ => d * z ^ n) 0 := by fun_prop
  rw [hsplit, iteratedDeriv_const_add hn, iteratedDeriv_fun_add hPow.contDiffAt hS.contDiffAt,
    hSderiv, add_zero, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, if_pos rfl,
    mul_comm]
theorem coeff_model {n : ℕ} (hn : 0 < n) (η ξ : ℂ) :
    coeff n (model n η ξ) = η * (2 * Complex.exp (-1) * ξ) := by
  let A : ℂ → ℂ := fun w => -((1 - ξ * w) / (1 + ξ * w))
  let F : ℂ → ℂ := fun w => η * Complex.exp (A w)
  have hA0 : A 0 = -1 := by simp [A]
  have hden : (1 : ℂ) + ξ * 0 ≠ 0 := by simp
  have ha : AnalyticAt ℂ A 0 := by
    dsimp [A]
    exact ((show AnalyticAt ℂ (fun w : ℂ => 1 - ξ * w) 0 by fun_prop).div
      (show AnalyticAt ℂ (fun w : ℂ => 1 + ξ * w) 0 by fun_prop) hden).neg
  have hF : AnalyticAt ℂ F 0 := by
    dsimp [F]
    fun_prop
  have hlin : HasDerivAt (fun w : ℂ => ξ * w) ξ 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul ξ
  have ha' : HasDerivAt A (2 * ξ) 0 := by
    have h := HasDerivAt.fun_neg
      (HasDerivAt.fun_div (hlin.const_sub (1 : ℂ)) (hlin.const_add (1 : ℂ)) hden)
    have he : -((-ξ * (1 + ξ * 0) - (1 - ξ * 0) * ξ) / (1 + ξ * 0) ^ 2) = 2 * ξ := by
      simp
      ring
    simpa only [A, he] using h
  have hd : HasDerivAt F (η * (2 * Complex.exp (-1) * ξ)) 0 := by
    have he : η * (Complex.exp (A 0) * (2 * ξ)) = η * (2 * Complex.exp (-1) * ξ) := by
      rw [hA0]
      ring
    simpa only [F, he] using (ha'.cexp.const_mul η)
  change iteratedDeriv n (fun z : ℂ => F (z ^ n)) 0 / (n.factorial : ℂ) = _
  rw [iteratedDeriv_monomial_comp hF hd hn]
  have hfact : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [mul_comm, mul_div_assoc, div_self hfact, mul_one]
theorem norm_coeff_model {n : ℕ} (hn : 0 < n) {η ξ : ℂ} (hη : ‖η‖ = 1) (hξ : ‖ξ‖ = 1) :
    ‖coeff n (model n η ξ)‖ = bound := by
  have hexp : ‖Complex.exp (-1)‖ = Real.exp (-1) := by
    simpa using Complex.norm_exp_ofReal (-1)
  rw [coeff_model hn, norm_mul, norm_mul, norm_mul, hη, hξ, hexp]
  simp [bound, Real.exp_neg, div_eq_mul_inv]
theorem norm_coeff_eq_bound_of_isCanonical {n : ℕ} {f : ℂ → ℂ}
    (hn : 0 < n) (hf : IsCanonical n f) : ‖coeff n f‖ = bound := by
  obtain ⟨η, ξ, hη, hξ, heq⟩ := hf
  rw [coeff_eq_of_eqOn heq n, norm_coeff_model hn hη hξ]
end Krzyz

end Source_Krzyz_Sharpness

-- Source file: Krzyz/FirstCoefficient.lean
section Source_Krzyz_FirstCoefficient

open Set Filter
open scoped Topology
namespace Krzyz
theorem Admissible.exists_holomorphic_log {f : ℂ → ℂ} (hf : Admissible f) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g disk ∧ EqOn (Complex.exp ∘ g) f disk := by
  have hOpen : IsOpen disk := Metric.isOpen_ball
  haveI : ContractibleSpace disk :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, zero_mem_disk⟩
  have hSimply : IsSimplyConnected disk := (inferInstance : SimplyConnectedSpace disk)
  have hne : (0 : ℂ) ∉ f '' disk := by
    rintro ⟨x, hx, hfx⟩
    exact (hf.2 x hx).1 hfx
  obtain ⟨g, hg, hexp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hSimply hOpen hf.1.continuousOn hne
  refine ⟨g, ?_, hexp⟩
  intro x hx
  have hx' := hOpen.mem_nhds hx
  have hfx := (hf.1 x hx).differentiableAt hx'
  have hfx_ne := (hf.2 x hx).1
  have hgx := (hg x hx).continuousAt hx'
  have him : ContinuousAt (fun z ↦ (g z - g x).im) x :=
    Complex.continuous_im.continuousAt.comp (hgx.sub continuousAt_const)
  have hxsmall : (g x - g x).im ∈ Ioo (-Real.pi) Real.pi := by
    simpa using And.intro (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  have hsmall : ∀ᶠ z in 𝓝 x, (g z - g x).im ∈ Ioo (-Real.pi) Real.pi :=
    him (isOpen_Ioo.mem_nhds hxsmall)
  have heq : (fun z ↦ Complex.log (f z / f x) + g x) =ᶠ[𝓝 x] g := by
    filter_upwards [hx', hsmall] with z hz hgz
    have hratio : f z / f x = Complex.exp (g z - g x) := by
      rw [Complex.exp_sub]
      exact congrArg₂ (· / ·) (hexp hz).symm (hexp hx).symm
    change Complex.log (f z / f x) + g x = g z
    rw [hratio, Complex.log_exp hgz.1 hgz.2.le, sub_add_cancel]
  have hslit : f x / f x ∈ Complex.slitPlane := by
    rw [div_self hfx_ne]
    exact Complex.one_mem_slitPlane
  exact ((((hfx.div_const (f x)).clog hslit).add_const (g x)).congr_of_eventuallyEq
    heq.symm).differentiableWithinAt
theorem negative_re_cayley {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g disk) (hre : ∀ z ∈ disk, (g z).re < 0) :
    ‖deriv g 0‖ ≤ -2 * (g 0).re ∧
      ((g 0).re = -1 → ‖deriv g 0‖ = 2 →
        ∃ ξ : ℂ, ‖ξ‖ = 1 ∧
          EqOn g (fun z ↦ (g 0 + 1) - (1 - ξ * z) / (1 + ξ * z)) disk) := by
  let w := fun z ↦ (g z - g 0) / (g z + star (g 0))
  have hOpen : IsOpen disk := Metric.isOpen_ball
  have hre0 := hre 0 zero_mem_disk
  have hden (z : ℂ) (hz : z ∈ disk) : g z + star (g 0) ≠ 0 := by
    intro heq
    have hs : (g z).re + (g 0).re = 0 := by
      simpa [Complex.star_def] using congrArg Complex.re heq
    linarith [hre z hz]
  have hw0 : w 0 = 0 := by simp [w]
  have hwd : DifferentiableOn ℂ w disk := by
    exact (hg.sub (differentiableOn_const (g 0))).div
      (hg.add (differentiableOn_const (star (g 0)))) hden
  have hwmap : MapsTo w (Metric.ball 0 1) (Metric.closedBall (w 0) 1) := by
    intro z hz
    rw [hw0, Metric.mem_closedBall, dist_zero_right]
    change ‖(g z - g 0) / (g z + star (g 0))‖ ≤ 1
    rw [norm_div, div_le_one₀ (norm_pos_iff.mpr (hden z hz))]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_nonneg (neg_nonneg.mpr (hre z hz).le) (neg_nonneg.mpr hre0.le)]
  have hSchwarz := Complex.norm_deriv_le_one_of_mapsTo_ball hwd hwmap zero_lt_one
  have hg0 := (hg 0 zero_mem_disk).differentiableAt (hOpen.mem_nhds zero_mem_disk)
  have hwDeriv : HasDerivAt w (deriv g 0 / (g 0 + star (g 0))) 0 := by
    have h := (hg0.hasDerivAt.sub_const (g 0)).fun_div (hg0.hasDerivAt.add_const (star (g 0)))
      (hden 0 zero_mem_disk)
    have hs : (deriv g 0 * (g 0 + star (g 0)) - (g 0 - g 0) * deriv g 0) /
        (g 0 + star (g 0)) ^ 2 = deriv g 0 / (g 0 + star (g 0)) := by
      simp only [sub_self, zero_mul, sub_zero]
      field_simp [hden 0 zero_mem_disk]
    rwa [hs] at h
  have hsum : g 0 + star (g 0) = ((2 * (g 0).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
      ring
    · simp
  have hneg : 2 * (g 0).re < 0 := by linarith
  have hnorm : ‖g 0 + star (g 0)‖ = -2 * (g 0).re := by
    rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg]
    ring
  rw [hwDeriv.deriv, norm_div, div_le_one₀ (norm_pos_iff.mpr (hden 0 zero_mem_disk)),
    hnorm] at hSchwarz
  refine ⟨hSchwarz, ?_⟩
  intro hcenter hsharp
  have hrot : ‖deriv w 0‖ = 1 := by
    rw [hwDeriv.deriv, norm_div, hsharp, hnorm, hcenter]
    norm_num
  have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hwd hwmap
    (show (0 : ℂ) ∈ Metric.ball 0 1 from zero_mem_disk)
    (by simpa only [dslope_same, div_one] using hrot)
  refine ⟨-deriv w 0, by simpa using hrot, ?_⟩
  intro z hz
  have hlinear : w z = deriv w 0 * z := by
    simpa [hw0, smul_eq_mul, mul_comm] using haff hz
  have hwlt : ‖w z‖ < 1 := by
    simpa [hlinear, norm_mul, hrot] using (mem_disk.mp hz)
  have hne : 1 - w z ≠ 0 := by
    intro h
    have he : w z = 1 := (sub_eq_zero.mp h).symm
    simp [he] at hwlt
  have hcross : w z * (g z + star (g 0)) = g z - g 0 :=
    div_mul_cancel₀ _ (hden z hz)
  have hsum' : g 0 + star (g 0) = -2 := by rw [hsum, hcenter]; norm_num
  have hfrac : g z - g 0 = -2 * w z / (1 - w z) := by
    apply (eq_div_iff hne).2
    calc
      (g z - g 0) * (1 - w z) = (g z - g 0) - w z * (g z - g 0) := by ring
      _ = w z * (g z + star (g 0)) - w z * (g z - g 0) := by rw [hcross]
      _ = w z * (g 0 + star (g 0)) := by ring
      _ = -2 * w z := by rw [hsum']; ring
  change g z = g 0 + 1 - (1 - -deriv w 0 * z) / (1 + -deriv w 0 * z)
  calc
    g z = g 0 + -2 * w z / (1 - w z) := by rw [← hfrac]; ring
    _ = g 0 + 1 - (1 + w z) / (1 - w z) := by
      field_simp [hne]
      ring
    _ = _ := by simp [hlinear, neg_mul, sub_eq_add_neg]
theorem coeff_one_le_and_eq_imp_canonical {f : ℂ → ℂ} (hf : Admissible f) :
    ‖coeff 1 f‖ ≤ bound ∧ (‖coeff 1 f‖ = bound → IsCanonical 1 f) := by
  obtain ⟨g, hg, hexp⟩ := hf.exists_holomorphic_log
  have hre (z : ℂ) (hz : z ∈ disk) : (g z).re < 0 := by
    have h := (hf.2 z hz).2
    rw [← hexp hz, Function.comp_apply, Complex.norm_exp, ← Real.exp_zero] at h
    exact Real.exp_lt_exp.mp h
  obtain ⟨h, hRigid⟩ := negative_re_cayley hg hre
  have hOpen : IsOpen disk := Metric.isOpen_ball
  have hg0 := (hg 0 zero_mem_disk).differentiableAt (hOpen.mem_nhds zero_mem_disk)
  have he : (Complex.exp ∘ g) =ᶠ[𝓝 0] f := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨disk, hOpen.mem_nhds zero_mem_disk, hexp⟩
  have hd := ((Complex.hasDerivAt_exp (g 0)).comp 0 hg0.hasDerivAt).congr_of_eventuallyEq he.symm
  have hscale : -(g 0).re ≤ Real.exp (-(g 0).re - 1) := by
    linarith [Real.add_one_le_exp (-(g 0).re - 1)]
  have hcoeff : ‖coeff 1 f‖ = Real.exp ((g 0).re) * ‖deriv g 0‖ := by
    simp [coeff, iteratedDeriv_one, hd.deriv, Complex.norm_exp]
  have hfirst : ‖coeff 1 f‖ ≤ Real.exp ((g 0).re) * (-2 * (g 0).re) := by
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  have hlast : Real.exp ((g 0).re) * (2 * Real.exp (-(g 0).re - 1)) = bound := by
    calc
      _ = 2 * Real.exp ((g 0).re + (-(g 0).re - 1)) := by rw [Real.exp_add]; ring
      _ = bound := by
        rw [show (g 0).re + (-(g 0).re - 1) = -1 by ring, Real.exp_neg]
        simp [bound, div_eq_mul_inv]
  refine ⟨hfirst.trans ?_, ?_⟩
  · rw [← hlast]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith
  intro heq
  have hcenter : (g 0).re = -1 := by
    by_contra hn
    have hnr : -(g 0).re - 1 ≠ 0 := by
      intro hzero
      apply hn
      linarith
    have hstrict : Real.exp ((g 0).re) * (-2 * (g 0).re) < bound := by
      rw [← hlast]
      apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
      linarith [Real.add_one_lt_exp hnr]
    exact (ne_of_lt (hfirst.trans_lt hstrict)) heq
  have hsharp : ‖deriv g 0‖ = 2 := by
    rw [hcoeff, hcenter, Real.exp_neg, bound, div_eq_mul_inv, mul_comm 2] at heq
    exact mul_left_cancel₀ (inv_ne_zero (Real.exp_ne_zero 1)) heq
  obtain ⟨ξ, hξ, hshape⟩ := hRigid hcenter hsharp
  refine ⟨Complex.exp (g 0 + 1), ξ, ?_, hξ, ?_⟩
  · rw [Complex.norm_exp, Complex.add_re, Complex.one_re, hcenter]
    simp
  intro z hz
  have hez := hexp hz
  change Complex.exp (g z) = f z at hez
  rw [← hez, hshape hz]
  simp [model, sub_eq_add_neg, Complex.exp_add]
theorem coeff_one_le {f : ℂ → ℂ} (hf : Admissible f) : ‖coeff 1 f‖ ≤ bound :=
  (coeff_one_le_and_eq_imp_canonical hf).1
end Krzyz

end Source_Krzyz_FirstCoefficient

-- Source file: Krzyz/PhysicalPhaseComparator.lean
section Source_Krzyz_PhysicalPhaseComparator

noncomputable section
namespace Krzyz.PhysicalPhaseComparator
open Complex AtomMotion ContourAtomMotion ContourReflection PhysicalInteriorPhase
open scoped ContDiff
def dividedPower (l : ℕ) (z : ℂ) : ℂ := z^l / (l.factorial : ℂ)
@[simp] theorem dividedPower_zero (z : ℂ) : dividedPower 0 z = 1 := by
  simp [dividedPower]
def phaseDisplacement {ι : Type*} [Fintype ι] (α : ℝ → Shape ι)
    (t₀ t : ℝ) (w : ℂ) : ℂ :=
  -I * (exponent (α t) w - exponent (α t₀) w)
@[simp] theorem phaseDisplacement_initial {ι : Type*} [Fintype ι] (α : ℝ → Shape ι)
    (t₀ : ℝ) (w : ℂ) : phaseDisplacement α t₀ t₀ w = 0 := by simp [phaseDisplacement]
theorem hasDerivAt_phaseDisplacement {ι σ : Type*} [Fintype ι] [Fintype σ]
    (C : σ → Contour) (G : ∀ i, OnContour (C i)) (n : ℕ) {α : ℝ → Shape ι} {t₀ t : ℝ}
    (hODE : HasDerivAt α (pairedAtomVelocity C G n (α t)) t)
    {w : ℂ} (hsite : ∀ i, site ((α t).1 i) ≠ w) :
    HasDerivAt (fun s => phaseDisplacement α t₀ s w) (-physicalMark C G n (α t) w) t := by
  simpa only [phaseDisplacement, physicalMark, neg_mul] using
    ((hasDerivAt_exponent_off_sites hODE hsite).sub_const (exponent (α t₀) w)).const_mul (-I)
end Krzyz.PhysicalPhaseComparator

end
end Source_Krzyz_PhysicalPhaseComparator

-- Source file: Krzyz/ReflectedProjector.lean
section Source_Krzyz_ReflectedProjector

noncomputable section
namespace Krzyz.ReflectedProjector
open Complex Metric Set MeromorphicProjector ContourReflection
open scoped ComplexConjugate Topology Real
def sharp (Q : ℂ → ℂ) (w : ℂ) : ℂ := conj (Q (reflect w))
theorem reflect_ne_zero {w : ℂ} (hw : w ≠ 0) : reflect w ≠ 0 := by
  unfold reflect
  apply inv_ne_zero
  simpa using hw
theorem constant_principal_eq_neg_half {ι : Type*} {S : Finset ι} {c : ℂ} {r : ℝ}
    {a : ι → ℂ} {m : ι → ℕ} {v : ι → ℂ}
    (hr : 0 < r) (h0 : (0 : ℂ) ∉ closedBall c r) (ha : ∀ i ∈ S, a i ∈ ball c r) :
    constant c r (principal S a m v) = -principal S a m v 0 / 2 := by
  let P := principal S a m v
  have hlee : project c r P 0 = -constant c r P := by
    unfold project constant
    rw [← neg_div, ← neg_one_mul (∮ u in C(c, r), (2 * u)⁻¹ * P u),
      ← circleIntegral.integral_const_mul]
    congr 1
    apply circleIntegral.integral_congr hr.le
    intro u hu
    have hne : u ≠ 0 := fun e => h0 (e ▸ sphere_subset_closedBall hu)
    have hk : differentialKernel 0 u = -(2 * u)⁻¹ := by
      unfold differentialKernel
      field_simp
      ring
    dsimp only
    rw [hk, neg_one_mul, neg_mul]
  have he := (project_principal_add_regular (w := (0 : ℂ)) (m := m) (v := v)
    hr h0 ha (differentiableOn_const (0 : ℂ))).1 h0
  change project c r (fun u => P u + 0) 0 = P 0 + constant c r P at he
  simp only [add_zero] at he
  rw [hlee] at he
  change constant c r P = -P 0 / 2
  linear_combination -he / 2
def scalar (a : ℂ) : ℂ := -reflect a
def factor (a : ℂ) : ℂ := -(reflect a) ^ 2
theorem reciprocal_reflect {a w : ℂ} (ha : a ≠ 0) (hw : w ≠ 0)
    (hwa : w ≠ reflect a) :
    (w⁻¹ - conj a)⁻¹ = scalar a + factor a * (w - reflect a)⁻¹ := by
  have ha' : conj a ≠ 0 := by simpa using ha
  have hd : w⁻¹ - conj a ≠ 0 := by
    intro h
    apply hwa
    have h' := congrArg Inv.inv (sub_eq_zero.mp h)
    simpa [reflect] using h'
  have h1 : w⁻¹ - conj a = (1 - w * conj a) / w := by
    field_simp
  have h2 : w - (conj a)⁻¹ = (w * conj a - 1) / conj a := by
    field_simp
  have h3 : w * conj a - 1 ≠ 0 := by
    intro h
    apply sub_ne_zero.mpr hwa
    rw [reflect, h2, h, zero_div]
  unfold scalar factor reflect
  rw [h1, h2, inv_div, inv_div, ← neg_sub (w * conj a) 1]
  field_simp [h3]
  ring
theorem expanded_atom (d k x : ℂ) (m : ℕ) :
    (k * x + d) ^ (m + 1) = d ^ (m + 1) +
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose (m + 1) (j + 1) : ℂ) *
          d ^ (m - j) * k ^ (j + 1) * x ^ (j + 1) := by
  rw [add_pow, Finset.sum_range_succ', add_comm]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow, Nat.add_sub_add_right]
  ring
def reflectedCoeff (a : ℂ) (m : ℕ) (v : ℂ) (j : ℕ) : ℂ :=
  conj v * ((Nat.choose (m + 1) (j + 1) : ℂ) * scalar a ^ (m - j) * factor a ^ (j + 1))
def reflectedPrincipal {ι : Type*} (S : Finset ι) (a : ι → ℂ) (m : ι → ℕ) (v : ι → ℂ) (w : ℂ) : ℂ :=
  principal (S.sigma fun i => Finset.range (m i + 1))
    (fun p => reflect (a p.1)) (fun p => p.2)
    (fun p => reflectedCoeff (a p.1) (m p.1) (v p.1) p.2) w
theorem reflected_expansion {ι : Type*} (S : Finset ι) (a : ι → ℂ) (m : ι → ℕ) (v : ι → ℂ)
    (w : ℂ) :
    (∑ i ∈ S, conj (v i) * (factor (a i) * (w - reflect (a i))⁻¹ + scalar (a i)) ^ (m i + 1)) =
      conj (principal S a m v 0) + reflectedPrincipal S a m v w := by
  simp only [principal, reflectedPrincipal, Finset.sum_sigma, map_sum, map_mul, map_pow,
    zero_sub, inv_neg, map_neg, map_inv₀, scalar, reflect]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [expanded_atom, mul_add, Finset.mul_sum, add_right_inj]
  apply Finset.sum_congr rfl
  intro j _
  simp only [reflectedCoeff, factor, scalar, reflect]
  ring
theorem reflectedPrincipal_zero {ι : Type*} (S : Finset ι) (a : ι → ℂ)
    (m : ι → ℕ) (v : ι → ℂ) (ha : ∀ i ∈ S, a i ≠ 0) :
    reflectedPrincipal S a m v 0 = -conj (principal S a m v 0) := by
  have hx : (∑ i ∈ S, conj (v i) *
      (factor (a i) * (0 - reflect (a i))⁻¹ + scalar (a i)) ^ (m i + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hne := reflect_ne_zero (ha i hi)
    have he : factor (a i) * (0 - reflect (a i))⁻¹ + scalar (a i) = 0 := by
      unfold factor scalar
      field_simp
      ring
    rw [he, zero_pow (Nat.succ_ne_zero _), mul_zero]
  rw [reflected_expansion] at hx
  exact eq_neg_of_add_eq_zero_right hx
theorem sharp_principal {ι : Type*} (S : Finset ι) (a : ι → ℂ)
    (m : ι → ℕ) (v : ι → ℂ) {w : ℂ} (hw : w ≠ 0)
    (ha : ∀ i ∈ S, a i ≠ 0) (hwa : ∀ i ∈ S, w ≠ reflect (a i)) :
    sharp (principal S a m v) w = conj (principal S a m v 0) + reflectedPrincipal S a m v w := by
  rw [← reflected_expansion]
  simp only [sharp, principal, map_sum, map_mul, map_pow, map_inv₀, map_sub, reflect, conj_conj]
  apply Finset.sum_congr rfl
  intro i hi
  rw [reciprocal_reflect (ha i hi) hw (hwa i hi), add_comm (scalar _), reflect]
theorem project_eq_of_eqOn {c w : ℂ} {r : ℝ} {Q R : ℂ → ℂ}
    (hr : 0 ≤ r) (h : EqOn Q R (sphere c r)) : project c r Q w = project c r R w := by
  unfold project
  apply congrArg (fun z : ℂ => z / (2 * (π : ℂ) * I))
  exact circleIntegral.integral_congr hr (fun u hu => by rw [h hu])
theorem sharp_differentiableOn {c c' : ℂ} {r r' : ℝ} {H : ℂ → ℂ}
    (h0 : (0 : ℂ) ∉ closedBall c' r')
    (hmap : MapsTo reflect (closedBall c' r') (closedBall c r))
    (hH : AnalyticOnNhd ℂ H (closedBall c r)) :
    DifferentiableOn ℂ (sharp H) (closedBall c' r') := by
  intro w hw
  have hw0 : w ≠ 0 := fun h => h0 (h ▸ hw)
  have hg := (hH _ (hmap hw)).differentiableAt
  have hq : DifferentiableAt ℂ (conj ∘ H ∘ conj) w⁻¹ :=
    differentiableAt_conj_conj_iff.mpr (by simpa only [reflect, map_inv₀] using hg)
  have hcomp : DifferentiableAt ℂ (fun z => conj (H (conj z⁻¹))) w :=
    hq.comp w (differentiableAt_id.inv hw0)
  have he : (fun z => conj (H (conj z⁻¹))) = sharp H := by
    funext z
    simp [sharp, reflect]
  rw [he] at hcomp
  exact hcomp.differentiableWithinAt
theorem project_sharp_eq_sharp_project {ι : Type*} {S : Finset ι}
    {c c' w : ℂ} {r r' : ℝ} {a : ι → ℂ} {m : ι → ℕ} {v : ι → ℂ}
    {Q H : ℂ → ℂ}
    (hr : 0 < r) (hr' : 0 < r')
    (h0 : (0 : ℂ) ∉ closedBall c r) (h0' : (0 : ℂ) ∉ closedBall c' r')
    (ha : ∀ i ∈ S, a i ∈ ball c r) (ha' : ∀ i ∈ S, reflect (a i) ∈ ball c' r')
    (hmap : MapsTo reflect (closedBall c' r') (closedBall c r))
    (hH : AnalyticOnNhd ℂ H (closedBall c r))
    (hQ : ∀ z ∈ closedBall c r, (∀ i ∈ S, z ≠ a i) → Q z = principal S a m v z + H z)
    (hw : w ∉ closedBall c' r') (hwr : reflect w ∉ closedBall c r) (hw0 : w ≠ 0) :
    project c' r' (sharp Q) w = sharp (project c r Q) w := by
  let P := principal S a m v
  let R := reflectedPrincipal S a m v
  let H' (z : ℂ) := conj (P 0) + sharp H z
  have ha0 (i : ι) (hi : i ∈ S) : a i ≠ 0 := fun he => h0 (he ▸ ball_subset_closedBall (ha i hi))
  have haσ : ∀ p ∈ S.sigma (fun i => Finset.range (m i + 1)),
      reflect (a p.1) ∈ ball c' r' := fun p hp => ha' _ (Finset.mem_sigma.mp hp).1
  have hwA (i : ι) (hi : i ∈ S) : w ≠ reflect (a i) :=
    fun he => hw (he ▸ ball_subset_closedBall (ha' i hi))
  have hshape : EqOn Q (fun z => P z + H z) (sphere c r) := by
    intro z hz
    exact hQ z (sphere_subset_closedBall hz) (fun i hi he => (ne_of_lt (ha i hi)) (he ▸ hz))
  have hshape' : EqOn (sharp Q) (fun z => R z + H' z) (sphere c' r') := by
    intro z hz
    have hz0 : z ≠ 0 := fun he => h0' (he ▸ sphere_subset_closedBall hz)
    have hzA (i : ι) (hi : i ∈ S) : z ≠ reflect (a i) :=
      fun he => (ne_of_lt (ha' i hi)) (he ▸ hz)
    have hza (i : ι) (hi : i ∈ S) : reflect z ≠ a i := by
      intro he
      have he' := congrArg reflect he
      exact hzA i hi (by simpa [reflect] using he')
    change conj (Q (reflect z)) = _
    rw [hQ _ (hmap (sphere_subset_closedBall hz)) hza, map_add]
    change sharp P z + sharp H z = R z + H' z
    rw [sharp_principal S a m v hz0 ha0 hzA]
    unfold H'
    ring
  have hH' : DifferentiableOn ℂ H' (closedBall c' r') :=
    (differentiableOn_const _).add (sharp_differentiableOn h0' hmap hH)
  have htarget := (project_principal_add_regular (w := w) (m := fun p => p.2)
    (v := fun p => reflectedCoeff (a p.1) (m p.1) (v p.1) p.2) hr' h0' haσ hH').1 hw
  have hsource := (project_principal_add_regular (w := reflect w) (m := m) (v := v)
    hr h0 ha hH.differentiableOn).1 hwr
  change project c' r' (fun z => R z + H' z) w = R w + constant c' r' R at htarget
  change project c r (fun z => P z + H z) (reflect w) = P (reflect w) + constant c r P at hsource
  change project c' r' (sharp Q) w = conj (project c r Q (reflect w))
  rw [project_eq_of_eqOn hr'.le hshape', htarget, project_eq_of_eqOn hr.le hshape, hsource]
  have hC : constant c r P = -P 0 / 2 := constant_principal_eq_neg_half hr h0 ha
  have hC' : constant c' r' R = -R 0 / 2 := constant_principal_eq_neg_half hr' h0' haσ
  have hR0 : R 0 = -conj (P 0) := reflectedPrincipal_zero S a m v ha0
  rw [hC, hC', hR0, map_add, map_div₀, map_neg, map_ofNat]
  change _ = sharp P w + _
  rw [sharp_principal S a m v hw0 ha0 hwA]
  ring
def reflectedCenter (c : ℂ) (r : ℝ) : ℂ := c / ((‖c‖ ^ 2 - r ^ 2 : ℝ) : ℂ)
def reflectedRadius (c : ℂ) (r : ℝ) : ℝ := r / (‖c‖ ^ 2 - r ^ 2)
theorem reflect_distance_identity {c w : ℂ} {r : ℝ} (hw : w ≠ 0)
    (hd : ‖c‖ ^ 2 - r ^ 2 ≠ 0) :
    ‖reflect w - c‖ ^ 2 - r ^ 2 =
      (‖c‖ ^ 2 - r ^ 2) / ‖w‖ ^ 2 *
        (‖w - reflectedCenter c r‖ ^ 2 - reflectedRadius c r ^ 2) := by
  have hw' : normSq w ≠ 0 := (normSq_pos.mpr hw).ne'
  have hd' : normSq c - r ^ 2 ≠ 0 := by simpa only [normSq_eq_norm_sq] using hd
  simp only [reflectedCenter, reflectedRadius, ← normSq_eq_norm_sq, reflect,
    normSq_apply, sub_re, sub_im, inv_re, inv_im, conj_re, conj_im,
    neg_neg, neg_mul_neg, div_ofReal_re, div_ofReal_im]
  simp only [normSq_apply] at hw' hd'
  generalize hX : w.re * w.re + w.im * w.im = X at *
  generalize hD : c.re * c.re + c.im * c.im - r ^ 2 = D at *
  field_simp [hw', hd']
  rw [← hX, ← hD]
  ring
theorem reflect_mem_closedBall_iff {c w : ℂ} {r : ℝ} (hr : 0 ≤ r) (hc : r < ‖c‖)
    (hw : w ≠ 0) :
    reflect w ∈ closedBall c r ↔ w ∈ closedBall (reflectedCenter c r) (reflectedRadius c r) := by
  have hd : 0 < ‖c‖ ^ 2 - r ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hr (norm_nonneg _)).mpr hc)
  have hrr : 0 ≤ reflectedRadius c r := div_nonneg hr hd.le
  have hpos : 0 < (‖c‖ ^ 2 - r ^ 2) / ‖w‖ ^ 2 :=
    div_pos hd (pow_pos (norm_pos_iff.mpr hw) _)
  simp only [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr,
    ← sq_le_sq₀ (norm_nonneg _) hrr]
  calc
    _ ↔ ‖reflect w - c‖ ^ 2 - r ^ 2 ≤ 0 := sub_nonpos.symm
    _ ↔ ‖w - reflectedCenter c r‖ ^ 2 - reflectedRadius c r ^ 2 ≤ 0 := by
      rw [reflect_distance_identity hw hd.ne']
      simpa only [mul_zero] using
        (mul_le_mul_iff_of_pos_left hpos :
          (‖c‖ ^ 2 - r ^ 2) / ‖w‖ ^ 2 * _ ≤ (‖c‖ ^ 2 - r ^ 2) / ‖w‖ ^ 2 * 0 ↔ _)
    _ ↔ _ := sub_nonpos
theorem reflect_mem_ball_iff {c w : ℂ} {r : ℝ} (hr : 0 ≤ r) (hc : r < ‖c‖)
    (hw : w ≠ 0) :
    reflect w ∈ ball c r ↔ w ∈ ball (reflectedCenter c r) (reflectedRadius c r) := by
  have hd : 0 < ‖c‖ ^ 2 - r ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hr (norm_nonneg _)).mpr hc)
  have hrr : 0 ≤ reflectedRadius c r := div_nonneg hr hd.le
  have hpos : 0 < (‖c‖ ^ 2 - r ^ 2) / ‖w‖ ^ 2 :=
    div_pos hd (pow_pos (norm_pos_iff.mpr hw) _)
  simp only [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr,
    ← sq_lt_sq₀ (norm_nonneg _) hrr]
  calc
    _ ↔ ‖reflect w - c‖ ^ 2 - r ^ 2 < 0 := sub_neg.symm
    _ ↔ ‖w - reflectedCenter c r‖ ^ 2 - reflectedRadius c r ^ 2 < 0 := by
      rw [reflect_distance_identity hw hd.ne']
      simpa only [mul_zero] using
        (mul_lt_mul_iff_of_pos_left hpos :
          (‖c‖ ^ 2 - r ^ 2) / ‖w‖ ^ 2 * _ < (‖c‖ ^ 2 - r ^ 2) / ‖w‖ ^ 2 * 0 ↔ _)
    _ ↔ _ := sub_neg
theorem project_sharp_reflectedBall {ι : Type*} {S : Finset ι} {c w : ℂ}
    {r : ℝ} {a : ι → ℂ} {m : ι → ℕ} {v : ι → ℂ} {Q H : ℂ → ℂ}
    (hr : 0 < r) (hc : r < ‖c‖) (ha : ∀ i ∈ S, a i ∈ ball c r)
    (hH : AnalyticOnNhd ℂ H (closedBall c r))
    (hQ : ∀ z ∈ closedBall c r, (∀ i ∈ S, z ≠ a i) → Q z = principal S a m v z + H z)
    (hw : w ∉ closedBall (reflectedCenter c r) (reflectedRadius c r)) (hw0 : w ≠ 0) :
    project (reflectedCenter c r) (reflectedRadius c r) (sharp Q) w = sharp (project c r Q) w := by
  have hd : 0 < ‖c‖ ^ 2 - r ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hr.le (norm_nonneg _)).mpr hc)
  have h0 : (0 : ℂ) ∉ closedBall c r := by
    simpa [mem_closedBall, dist_eq_norm] using hc.not_ge
  have h0' : (0 : ℂ) ∉ closedBall (reflectedCenter c r) (reflectedRadius c r) := by
    have hc' : reflectedRadius c r < ‖reflectedCenter c r‖ := by
      rw [reflectedRadius, reflectedCenter, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      exact div_lt_div_of_pos_right hc hd
    simpa [mem_closedBall, dist_eq_norm] using hc'.not_ge
  have ha' : ∀ i ∈ S, reflect (a i) ∈ ball (reflectedCenter c r) (reflectedRadius c r) := by
    intro i hi
    have hne : a i ≠ 0 := fun he => h0 (he ▸ ball_subset_closedBall (ha i hi))
    apply (reflect_mem_ball_iff hr.le hc (reflect_ne_zero hne)).mp
    simpa [reflect] using ha i hi
  have hmap : MapsTo reflect (closedBall (reflectedCenter c r) (reflectedRadius c r)) (closedBall c r) :=
    fun _ hz => (reflect_mem_closedBall_iff hr.le hc (fun he => h0' (he ▸ hz))).mpr hz
  exact project_sharp_eq_sharp_project hr (div_pos hr hd) h0 h0' ha ha' hmap hH hQ hw
    (fun hz => hw ((reflect_mem_closedBall_iff hr.le hc hw0).mp hz)) hw0
theorem project_sharp_quotient_reflectedBall {c w : ℂ} {r : ℝ}
    {G d : ℂ → ℂ} (hr : 0 < r) (hc : r < ‖c‖)
    (S : Finset ℂ) (m : ℂ → ℕ) (hS : ∀ z ∈ S, z ∈ ball c r)
    (hG : AnalyticOnNhd ℂ G (closedBall c r)) (hd : AnalyticOnNhd ℂ d (closedBall c r))
    (hm : ∀ z ∈ S, analyticOrderAt d z = m z) (hpositive : ∀ z ∈ S, 0 < m z)
    (hn : ∀ z ∈ closedBall c r, z ∉ S → d z ≠ 0)
    (hw : w ∉ closedBall (reflectedCenter c r) (reflectedRadius c r)) (hw0 : w ≠ 0) :
    project (reflectedCenter c r) (reflectedRadius c r) (sharp (fun z => G z / d z)) w =
      sharp (project c r fun z => G z / d z) w := by
  obtain ⟨B, R, hR, he⟩ := PoleDecomposition.finite_quotient_decomposition S m
    (fun z hz => ball_subset_closedBall (hS z hz)) hG hd hm hn
  let T := (Finset.univ : Finset S).sigma fun z => Finset.range (m z)
  let a (p : Sigma fun _ : S => ℕ) : ℂ := p.1
  let j (p : Sigma fun _ : S => ℕ) : ℕ := m p.1 - 1 - p.2
  let v (p : Sigma fun _ : S => ℕ) : ℂ := B p.1 p.2
  have hT : ∀ p ∈ T, a p ∈ ball c r := fun p _ => hS _ p.1.prop
  have hQ : ∀ z ∈ closedBall c r, (∀ p ∈ T, z ≠ a p) →
      G z / d z = principal T a j v z + R z := by
    intro z hz hzT
    by_cases hzS : z ∈ S
    · exact (hzT ⟨⟨z, hzS⟩, 0⟩ (by simp [T, hpositive z hzS]) rfl).elim
    · rw [he z hzS]
      unfold principal T a j v
      rw [Finset.sum_sigma]
  exact project_sharp_reflectedBall hr hc hT hR hQ hw hw0
end Krzyz.ReflectedProjector

end
end Source_Krzyz_ReflectedProjector

-- Source file: Krzyz/PhysicalAdmissiblePath.lean
section Source_Krzyz_PhysicalAdmissiblePath

noncomputable section
namespace Krzyz.PhysicalAdmissiblePath
open Complex Set Metric AtomMotion ContourAtomMotion ContourReflection PhysicalCubic
open scoped ContDiff
theorem exists_path {ι σ : Type*} [Fintype ι] [Nonempty ι] [Fintype σ]
    (n : ℕ) (hn : n ≠ 0) (C : σ → Contour) (G : ∀ k, OnContour (C k))
    (mark : σ → ℂ → ℂ)
    (trace : ∀ k (u : sphere (C k).center (C k).radius), mark k u = G k u)
    (hol : ∀ k, DifferentiableOn ℂ (mark k) (closedBall (C k).center (C k).radius))
    (pos : ∀ k, 0 < (C k).radius)
    (omitZero : ∀ k, (0 : ℂ) ∉ closedBall (C k).center (C k).radius)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (ext : ∀ w ∈ sphere (0 : ℂ) r, ∀ k, w ∉ closedBall (C k).center (C k).radius)
    (refext : ∀ w ∈ sphere (0 : ℂ) r, ∀ k,
      reflect w ∉ closedBall (C k).center (C k).radius)
    (separated : ∀ k θ, θ ∈ Icc 0 (2 * Real.pi) →
      r < ‖(ActualCoefficientVariation.sourcePoint (C k) θ : ℂ)‖ ∧
      r < ‖reflect (ActualCoefficientVariation.sourcePoint (C k) θ)‖)
    (p : Shape ι) (safe : Safe C n p) (mass : ∀ i, 0 < p.2 i)
    (distinct : Function.Injective fun i => site (p.1 i)) :
    ∃ P : PairedPath ι σ, P.n = n ∧ P.C = C ∧ P.mark = mark ∧ P.α 0 = p ∧
      0 ∈ P.T ∧ (∀ s ∈ P.T, Admissible (diskFunction (P.α s))) ∧
      (∀ s ∈ P.T, (∀ i, 0 < (P.α s).2 i) ∧
        Function.Injective (fun i => site ((P.α s).1 i))) := by
  obtain ⟨α, h0, ε, hε, hs, hode⟩ := exists_paired_motion G safe mass distinct
  let T := Ioo (-ε) ε ∩ α ⁻¹' {z | Safe C n z}
  have ho : IsOpen T := hs.continuousOn.isOpen_inter_preimage isOpen_Ioo (isOpen_safe C n)
  let P : PairedPath ι σ :=
    { n := n, hn := hn, C := C, G := G, mark := mark, trace := trace, hol := hol,
      pos := pos, omitZero := omitZero, α := α, T := T, timeOpen := ho,
      smooth := hs.mono inter_subset_left, ode := fun s h => (hode s h.1).1,
      safe := fun _ h => h.2, r := r, rpos := hr, rlt := hr', exterior := ext,
      reflectedExterior := refext, insideSources := separated }
  refine ⟨P, rfl, rfl, rfl, h0, ⟨⟨neg_lt_zero.mpr hε, hε⟩, ?_⟩,
    fun s h => (hode s h.1).2.2.2, fun s h => ⟨(hode s h.1).2.1, (hode s h.1).2.2.1⟩⟩
  change Safe C n (α 0)
  rwa [h0]
end Krzyz.PhysicalAdmissiblePath

end
end Source_Krzyz_PhysicalAdmissiblePath

-- Source file: Krzyz/PhaseSpatial.lean
section Source_Krzyz_PhaseSpatial

noncomputable section
namespace Krzyz.PhaseSpatial
open RamifiedJets
abbrev Germ := LaurentSeries ℂ
theorem algebraMap_germ (r : ℝ) :
    algebraMap ℝ Germ r = HahnSeries.single (0 : ℤ) (r : ℂ) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply]
  rfl
def regular : Subalgebra ℝ Germ where
  carrier := {F | ∀ i : ℤ, i < 0 → F.coeff i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro F G hf hg i hi
    simp [HahnSeries.coeff_add, hf i hi, hg i hi]
  one_mem' := by
    intro i hi
    exact HahnSeries.coeff_single_of_ne hi.ne
  mul_mem' := by
    intro F G hf hg i hi
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ab hab
    obtain ⟨_, _, he⟩ := Finset.mem_antidiagonal.mp hab
    by_cases ha : ab.1 < 0
    · rw [hf ab.1 ha, zero_mul]
    · rw [hg ab.2 (by omega), mul_zero]
  algebraMap_mem' := by
    intro r i hi
    rw [algebraMap_germ]
    exact HahnSeries.coeff_single_of_ne hi.ne
@[simp] theorem mem_regular (F : Germ) :
    F ∈ regular ↔ ∀ i : ℤ, i < 0 → F.coeff i = 0 := Iff.rfl
def euler (F : Germ) : Germ := HahnSeries.single (1 : ℤ) 1 * LaurentSeries.derivative ℂ F
theorem coeff_euler (F : Germ) (i : ℤ) : (euler F).coeff i = (i : ℂ) * F.coeff i := by
  simp [euler, HahnSeries.coeff_single_mul, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul]
theorem support_euler (F : Germ) : (euler F).support ⊆ F.support := by
  intro i hi hz
  exact hi (by rw [coeff_euler, hz, mul_zero])
theorem euler_mul (F G : Germ) : euler (F * G) = euler F * G + F * euler G := by
  ext i
  rw [coeff_euler, HahnSeries.coeff_mul, HahnSeries.coeff_add,
    HahnSeries.coeff_mul_left' F.isPWO_support (support_euler F),
    HahnSeries.coeff_mul_right' G.isPWO_support (support_euler G),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ab hab
  obtain ⟨_, _, he⟩ := Finset.mem_antidiagonal.mp hab
  rw [← he, Int.cast_add, coeff_euler, coeff_euler]
  ring
theorem phase_eq_euler (m : ℕ) (F : Germ) :
    phaseDeriv m F = HahnSeries.single (-(m : ℤ) - 1) 1 * euler F := by
  rw [euler, ← mul_assoc, HahnSeries.single_mul_single, one_mul, sub_add_cancel]
  rfl
theorem phase_mul (m : ℕ) (F G : Germ) :
    phaseDeriv m (F * G) = F * phaseDeriv m G + G * phaseDeriv m F := by
  simp only [phase_eq_euler, euler_mul]
  ring
def phaseD (m : ℕ) : Derivation ℝ Germ Germ where
  toFun := phaseDeriv m
  map_add' F G := by unfold phaseDeriv; rw [map_add, mul_add]
  map_smul' c F := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    rw [phase_mul, algebraMap_germ]
    have hz : phaseDeriv m (HahnSeries.single 0 (c : ℂ)) = 0 := by
      simp [phaseDeriv, LaurentSeries.derivative_apply]
    rw [hz, mul_zero, add_zero]
    ext i
    simp [HahnSeries.coeff_smul, Complex.real_smul]
  map_one_eq_zero' := by
    change phaseDeriv m (1 : Germ) = 0
    have h := phase_mul m (1 : Germ) 1
    apply add_left_cancel (a := phaseDeriv m 1)
    simpa only [one_mul, add_zero] using h.symm
  leibniz' F G := phase_mul m F G
@[simp] theorem phaseD_apply (m : ℕ) (F : Germ) : phaseD m F = phaseDeriv m F := rfl
end Krzyz.PhaseSpatial

end
end Source_Krzyz_PhaseSpatial

-- Source file: Krzyz/AnalyticLaurent.lean
section Source_Krzyz_AnalyticLaurent

noncomputable section
namespace Krzyz.AnalyticLaurent
open FixedContour Filter
open scoped Topology
def powerTaylor (F : ℂ → ℂ) (c : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun j => iteratedDeriv j F c / (j.factorial : ℂ)
theorem powerTaylor_mul {F J : ℂ → ℂ} {c : ℂ} (hF : AnalyticAt ℂ F c)
    (hJ : AnalyticAt ℂ J c) : powerTaylor (fun w => F w * J w) c = powerTaylor F c * powerTaylor J c := by
  ext j
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [powerTaylor, PowerSeries.coeff_mk]
  rw [iteratedDeriv_fun_mul (hF.contDiffAt) (hJ.contDiffAt), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_choose ℂ (by simpa using Finset.mem_range.mp hi)]
  have hn (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hn]
theorem formalTaylor_mul {F J : ℂ → ℂ} {c : ℂ} (hF : AnalyticAt ℂ F c)
    (hJ : AnalyticAt ℂ J c) : formalTaylor (fun w => F w * J w) c =
      formalTaylor F c * formalTaylor J c := by
  change HahnSeries.ofPowerSeries ℤ ℂ (powerTaylor _ _) = _
  rw [powerTaylor_mul hF hJ, map_mul]
  rfl
theorem formalTaylor_congr {F J : ℂ → ℂ} {c : ℂ} (h : F =ᶠ[𝓝 c] J) :
    formalTaylor F c = formalTaylor J c := by
  unfold formalTaylor
  congr 1
  ext j
  simp only [PowerSeries.coeff_mk]
  rw [h.iteratedDeriv_eq j]
theorem negative_coeff (F : ℂ → ℂ) (c : ℂ) {i : ℤ} (hi : i < 0) :
    (formalTaylor F c).coeff i = 0 := by
  rw [formalTaylor, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨j, hj⟩
  change (j : ℤ) = i at hj
  omega
theorem formalTaylor_regular (F : ℂ → ℂ) (c : ℂ) : formalTaylor F c ∈ PhaseSpatial.regular :=
  fun _ hi => negative_coeff F c hi
theorem formalTaylor_deriv (F : ℂ → ℂ) (c : ℂ) :
    formalTaylor (deriv F) c = LaurentSeries.derivative ℂ (formalTaylor F c) := by
  ext i
  have hcoeff : (LaurentSeries.derivative ℂ (formalTaylor F c)).coeff i =
      ((i+1 : ℤ) : ℂ) * (formalTaylor F c).coeff (i+1) := by
    simp [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul]
  rw [hcoeff]
  by_cases hi : 0 ≤ i
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [show (j : ℤ)+1 = ((j+1:ℕ):ℤ) by omega]
    simp only [formalTaylor, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk,
      ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Int.cast_natCast]
    field_simp
  · rw [negative_coeff _ _ (by omega)]
    rcases lt_or_eq_of_le (show i+1 ≤ 0 by omega) with hn | hz
    · rw [negative_coeff _ _ hn, mul_zero]
    · rw [hz, Int.cast_zero, zero_mul]
end Krzyz.AnalyticLaurent

end
end Source_Krzyz_AnalyticLaurent

-- Source file: Krzyz/RamifiedChart.lean
section Source_Krzyz_RamifiedChart

noncomputable section
namespace Krzyz.RamifiedChart
open Filter FixedContour AnalyticLaurent
open scoped Topology
theorem unit_root {p : ℕ} (hp : 0 < p) {F : ℂ → ℂ} {c : ℂ}
    (hF : AnalyticAt ℂ F c) (h0 : F c ≠ 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H c ∧ H c ≠ 0 ∧ ∀ᶠ z in 𝓝 c, (H z)^p = F z := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (F c) hp
  have hb0 : b ≠ 0 := by
    intro h
    apply h0
    rw [← hb, h, zero_pow hp.ne']
  let P := fun z : ℂ => z^p
  have ha : AnalyticAt ℂ P b := analyticAt_id.pow p
  have hder : deriv P b ≠ 0 := by
    rw [(hasDerivAt_pow p b).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (pow_ne_zero _ hb0)
  let invP := ha.hasStrictDerivAt.localInverse P _ b hder
  have hi : AnalyticAt ℂ invP (F c) := by rw [← hb]; exact ha.analyticAt_localInverse hder
  have hright : ∀ᶠ y in 𝓝 (F c), (invP y)^p = y := by
    rw [← hb]
    exact ha.hasStrictDerivAt.eventually_right_inverse hder
  have he : ∀ᶠ z in 𝓝 c, (invP (F z))^p = F z := hF.continuousAt hright
  refine ⟨invP ∘ F, hi.comp hF, ?_, he⟩
  intro hz
  have hz' : invP (F c) = 0 := hz
  have hec : (invP (F c))^p = F c :=
    mem_of_mem_nhds (s := {z : ℂ | (invP (F z))^p = F z}) he
  exact h0 (by simpa only [hz', zero_pow hp.ne'] using hec.symm)
theorem phase_chart {φ : ℂ → ℂ} {s : ℂ} {m : ℕ} (hφ : AnalyticAt ℂ φ s)
    (hm : analyticOrderAt (deriv φ) s = m) :
    ∃ ζ invζ : ℂ → ℂ, AnalyticAt ℂ ζ s ∧ ζ s = 0 ∧ deriv ζ s ≠ 0 ∧
      AnalyticAt ℂ invζ 0 ∧ invζ 0 = s ∧
      (∀ᶠ w in 𝓝 s, invζ (ζ w) = w) ∧ (∀ᶠ x in 𝓝 (0:ℂ), ζ (invζ x) = x) ∧
      (∀ᶠ w in 𝓝 s, φ w - φ s = (ζ w)^(m+1)/(m+1:ℕ)) := by
  let p := m+1
  have hp : 0 < p := Nat.zero_lt_succ _
  have hp0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have horder : analyticOrderAt (fun w => φ w - φ s) s = p := by
    rw [← hφ.analyticOrderAt_deriv_add_one, hm]
    simp [p]
  have hdiff : AnalyticAt ℂ (fun w => φ w - φ s) s := hφ.sub analyticAt_const
  obtain ⟨g,hg,hg0,hfactor⟩ := hdiff.analyticOrderAt_eq_natCast.mp horder
  obtain ⟨u,hu,hu0,he⟩ :=
    unit_root hp (F := fun w => (p:ℂ)*g w) (analyticAt_const.mul hg) (mul_ne_zero hp0 hg0)
  let ζ := fun w : ℂ => (w-s)*u w
  have hζ : AnalyticAt ℂ ζ s := (analyticAt_id.sub analyticAt_const).mul hu
  have hζ0 : ζ s = 0 := by simp [ζ]
  have hζ' : deriv ζ s ≠ 0 := by
    have h := (((hasDerivAt_id s).sub_const s).fun_mul hu.differentiableAt.hasDerivAt).deriv
    have he : deriv (fun w => (w-s)*u w) s = u s := by simpa [id] using h
    exact he.trans_ne hu0
  let invζ := hζ.hasStrictDerivAt.localInverse _ _ _ hζ'
  have hl : ∀ᶠ w in 𝓝 s, invζ (ζ w) = w := hζ.hasStrictDerivAt.eventually_left_inverse hζ'
  refine ⟨ζ, invζ, hζ, hζ0, hζ', ?_, ?_, hl, ?_, ?_⟩
  · rw [← hζ0]; exact hζ.analyticAt_localInverse hζ'
  · have hs : invζ (ζ s) = s := mem_of_mem_nhds (s := {w : ℂ | invζ (ζ w) = w}) hl
    simpa only [hζ0] using hs
  · rw [← hζ0]; exact hζ.hasStrictDerivAt.eventually_right_inverse hζ'
  · filter_upwards [hfactor, he] with w hw hew
    change φ w - φ s = ((w-s)*u w)^p / (p:ℂ)
    rw [mul_pow, hew, eq_div_iff hp0]
    rw [hw, smul_eq_mul]
    ring
end Krzyz.RamifiedChart

end
end Source_Krzyz_RamifiedChart

-- Source file: Krzyz/MiddleBlock.lean
section Source_Krzyz_MiddleBlock

noncomputable section
namespace Krzyz
namespace MiddleBlock
open MeasureTheory Set
def weight (ℓ s d : ℝ) : ℝ :=
  Real.sqrt d * Real.sqrt (1 - d / ℓ) / (ℓ * (1 - s) + 2 * s * d)
theorem denominator_pos {ℓ s d : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) : 0 < ℓ * (1 - s) + 2 * s * d := by
  rcases lt_or_eq_of_le hs with hs' | rfl
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hℓ.le (sub_nonneg.mpr hs1))
      (mul_pos (mul_pos (by norm_num) hs') hd)
  · simpa using hℓ
theorem weight_pos {ℓ s d : ℝ} (hd : 0 < d) (hdℓ : d < ℓ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < weight ℓ s d := by
  have hℓ := lt_trans hd hdℓ
  exact div_pos (mul_pos (Real.sqrt_pos.mpr hd)
    (Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one hℓ).mpr hdℓ))))
    (denominator_pos hℓ hd hs hs1)
theorem hasDerivAt_weight {ℓ s d : ℝ} (hd : 0 < d) (hdℓ : d < ℓ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    HasDerivAt (weight ℓ s) (weight ℓ s d *
      (1 / (2 * d) - 1 / (2 * (ℓ - d)) - 2 * s / (ℓ * (1 - s) + 2 * s * d))) d := by
  have hℓ := lt_trans hd hdℓ
  have ht : 0 < 1 - d / ℓ := sub_pos.mpr ((div_lt_one hℓ).mpr hdℓ)
  have hden := denominator_pos hℓ hd hs hs1
  have hleft : HasDerivAt Real.sqrt (Real.sqrt d * (1 / (2 * d))) d := by
    apply (Real.hasDerivAt_sqrt hd.ne').congr_deriv
    field_simp [hd.ne', (Real.sqrt_pos.mpr hd).ne']
    nlinarith [Real.sq_sqrt hd.le]
  have hsquare : ℓ * Real.sqrt (1 - d / ℓ) ^ 2 = ℓ - d := by
    rw [Real.sq_sqrt ht.le]
    field_simp
  have hright : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x / ℓ))
      (Real.sqrt (1 - d / ℓ) * (-(1 / (2 * (ℓ - d))))) d := by
    have h := (((hasDerivAt_id d).div_const ℓ).const_sub (1 : ℝ)).sqrt ht.ne'
    apply h.congr_deriv
    dsimp only [id_eq]
    have frac {v u L : ℝ} (hv : 0 < v) (hu : 0 < u) (hL : 0 < L)
        (hsq : L * v ^ 2 = u) :
        -(1 / L) / (2 * v) = v * -(1 / (2 * u)) := by
      field_simp [hv.ne', hu.ne', hL.ne']
      nlinarith only [hsq]
    exact frac (Real.sqrt_pos.mpr ht) (sub_pos.mpr hdℓ) hℓ hsquare
  have hden' : HasDerivAt (fun x : ℝ => ℓ * (1 - s) + 2 * s * x) (2 * s) d := by
    simpa using (((hasDerivAt_id d).const_mul (2 * s)).const_add (ℓ * (1 - s)))
  apply ((hleft.fun_mul hright).fun_div hden' hden.ne').congr_deriv
  unfold weight
  have quot (u v a b k K : ℝ) (hK : K ≠ 0) :
      ((u * a * v + u * (v * -b)) * K - u * v * k) / K ^ 2 =
        (u * v / K) * (a - b - k / K) := by
    field_simp
    ring
  exact quot _ _ _ _ _ _ hden.ne'
theorem log_slope_bound {ℓ s d : ℝ} (hd : 0 < d) (hdℓ : d < ℓ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    |1 / (2 * d) - 1 / (2 * (ℓ - d)) - 2 * s / (ℓ * (1 - s) + 2 * s * d)| ≤
      (1 / d + 1 / (ℓ - d)) / 2 := by
  have hℓ := lt_trans hd hdℓ
  have hden := denominator_pos hℓ hd hs hs1
  have hk0 : 0 ≤ 2 * s / (ℓ * (1 - s) + 2 * s * d) := by positivity
  have hk1 : 2 * s / (ℓ * (1 - s) + 2 * s * d) ≤ 1 / d := by
    rw [div_le_div_iff₀ hden hd]
    linarith [mul_nonneg hℓ.le (sub_nonneg.mpr hs1)]
  have hp : 0 < 1 / (ℓ - d) := one_div_pos.mpr (sub_pos.mpr hdℓ)
  rw [one_div_mul_eq_div_two d, one_div_mul_eq_div_two (ℓ - d)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩
where
  one_div_mul_eq_div_two (x : ℝ) : 1 / (2 * x) = (1 / x) / 2 := by ring
theorem abs_deriv_weight_le {ℓ s d : ℝ} (hd : 0 < d) (hdℓ : d < ℓ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    |deriv (weight ℓ s) d| ≤ weight ℓ s d * (1 / d + 1 / (ℓ - d)) / 2 := by
  rw [(hasDerivAt_weight hd hdℓ hs hs1).deriv, abs_mul, abs_of_pos (weight_pos hd hdℓ hs hs1)]
  calc
    _ ≤ weight ℓ s d * ((1 / d + 1 / (ℓ - d)) / 2) :=
      mul_le_mul_of_nonneg_left (log_slope_bound hd hdℓ hs hs1) (weight_pos hd hdℓ hs hs1).le
    _ = _ := by ring
theorem middle_integral_bound {a b : ℝ} (hab : a ≤ b)
    {B P W W' M Q : ℝ → ℝ}
    (hBder : ∀ x ∈ uIcc a b, HasDerivAt B (P x) x)
    (hWder : ∀ x ∈ uIcc a b, HasDerivAt W (W' x) x)
    (hP : ContinuousOn P (uIcc a b)) (hW' : ContinuousOn W' (uIcc a b))
    (hM : ContinuousOn M (uIcc a b)) (hQ : ContinuousOn Q (uIcc a b))
    (ha : B a = 0) (hb : B b = 0)
    (hprimitive : ∀ x ∈ Icc a b, |B x| ≤ 543 / 1000)
    (hweight : ∀ x ∈ Icc a b, 0 ≤ W x)
    (hslope : ∀ x ∈ Icc a b, |W' x| ≤ W x * Q x / 2)
    (hmissing : ∀ x ∈ Icc a b, (7 / 25) * Q x ≤ M x) :
    (∫ x in a..b, (P x - M x) * W x) ≤
      -(17 / 2000) * ∫ x in a..b, W x * Q x := by
  have hB : ContinuousOn B (uIcc a b) := fun x hx => (hBder x hx).continuousAt.continuousWithinAt
  have hW : ContinuousOn W (uIcc a b) := fun x hx => (hWder x hx).continuousAt.continuousWithinAt
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hWder hBder
    (hW'.intervalIntegrable (μ := volume)) (hP.intervalIntegrable (μ := volume))
  simp only [ha, hb, mul_zero, sub_zero, zero_sub] at parts
  have comparison : (∫ x in a..b, -(W' x * B x) - M x * W x) ≤
      ∫ x in a..b, -(17 / 2000 : ℝ) * (W x * Q x) := by
    apply intervalIntegral.integral_mono_on hab
      (((hW'.mul hB).neg.sub (hM.mul hW)).intervalIntegrable)
      ((continuousOn_const.mul (hW.mul hQ)).intervalIntegrable)
    intro x hx
    have hAbs : -(W' x * B x) ≤ (543 / 1000) * (W x * Q x / 2) := calc
      -(W' x * B x) ≤ |W' x * B x| := neg_le_abs _
      _ = |B x| * |W' x| := by rw [abs_mul, mul_comm]
      _ ≤ (543 / 1000) * (W x * Q x / 2) :=
        mul_le_mul (hprimitive x hx) (hslope x hx) (abs_nonneg _) (by norm_num)
    have hm := mul_le_mul_of_nonneg_right (hmissing x hx) (hweight x hx)
    change -(W' x * B x) - M x * W x ≤ -(17 / 2000) * (W x * Q x)
    linarith only [hAbs, hm]
  have iP : IntervalIntegrable (fun x => P x * W x) volume a b := (hP.mul hW).intervalIntegrable
  have iM : IntervalIntegrable (fun x => M x * W x) volume a b := (hM.mul hW).intervalIntegrable
  have iB : IntervalIntegrable (fun x => -(W' x * B x)) volume a b :=
    (hW'.mul hB).neg.intervalIntegrable
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub iP iM]
  have first : (∫ x in a..b, P x * W x) = -(∫ x in a..b, W' x * B x) := by
    rw [show (fun x => P x * W x) = (fun x => W x * P x) from funext fun x => mul_comm _ _]
    exact parts
  rw [first]
  rw [intervalIntegral.integral_sub iB iM, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul] at comparison
  exact comparison
end MiddleBlock
end Krzyz

end
end Source_Krzyz_MiddleBlock
