module

public import Krzyz.Stationarity

/-! # Boundary parametrization, support and Poisson kernels -/

@[expose] public section

set_option maxHeartbeats 1600000

noncomputable section Replay_BoundaryCapMap
open Filter Set Complex Krzyz.AtomMotion
open scoped BigOperators Topology
namespace Krzyz.BoundaryCapMap
def rotation (c : ℝ) : ℂ := Complex.exp (-((c : ℂ) * I))
def sector (c : ℝ) : Set ℂ := {w | rotation c * w ∈ slitPlane}
def rotatedLog (c : ℝ) (w : ℂ) : ℂ :=
  Complex.log (rotation c * w) + (c : ℂ) * I
theorem isOpen_sector (c : ℝ) : IsOpen (sector c) :=
  isOpen_slitPlane.preimage (continuous_const.mul continuous_id)
theorem sector_ne_zero {c : ℝ} {w : ℂ} (hw : w ∈ sector c) : w ≠ 0 := by
  intro he
  have hn := slitPlane_ne_zero hw
  rw [he, mul_zero] at hn
  exact hn rfl
theorem exp_rotatedLog {c : ℝ} {w : ℂ} (hw : w ∈ sector c) :
    Complex.exp (rotatedLog c w) = w := by
  rw [rotatedLog, exp_add, exp_log (slitPlane_ne_zero hw), rotation]
  calc
    _ = (Complex.exp (-((c : ℂ) * I)) * Complex.exp ((c : ℂ) * I)) * w := by ring
    _ = _ := by rw [← exp_add, neg_add_cancel, exp_zero, one_mul]
theorem rotate_polar (c x θ : ℝ) :
    rotation c * Complex.exp ((x : ℂ) + (θ : ℂ) * I) =
      Complex.exp ((x : ℂ) + ((θ - c : ℝ) : ℂ) * I) := by
  rw [rotation, ← exp_add, ofReal_sub]
  congr 1
  ring
theorem sector_and_rotatedLog_of_angle {a b x θ : ℝ}
    (hwidth : b - a < 2 * Real.pi) (ha : a ≤ θ) (hb : θ ≤ b) :
    Complex.exp ((x : ℂ) + (θ : ℂ) * I) ∈ sector ((a + b) / 2) ∧
      rotatedLog ((a + b) / 2) (Complex.exp ((x : ℂ) + (θ : ℂ) * I)) =
        (x : ℂ) + (θ : ℂ) * I := by
  let c := (a + b) / 2
  let z : ℂ := (x : ℂ) + ((θ - c : ℝ) : ℂ) * I
  have him : z.im = θ - c := by simp [z]
  have hlo : -Real.pi < z.im := by rw [him]; dsimp [c]; linarith
  have hhi : z.im < Real.pi := by rw [him]; dsimp [c]; linarith
  have hslit : Complex.exp z ∈ slitPlane :=
    Complex.expOpenPartialHomeomorph.map_source (x := z) ⟨hlo, hhi⟩
  constructor
  · change rotation c * Complex.exp ((x : ℂ) + (θ : ℂ) * I) ∈ slitPlane
    rw [rotate_polar]
    exact hslit
  · change Complex.log (rotation c * Complex.exp ((x : ℂ) + (θ : ℂ) * I)) + (c : ℂ) * I = _
    rw [rotate_polar, show Complex.log (Complex.exp z) = z from log_exp hlo hhi.le]
    dsimp [z]
    push_cast
    ring
theorem hasDerivAt_rotatedLog {c : ℝ} {w : ℂ} (hw : w ∈ sector c) :
    HasDerivAt (rotatedLog c) w⁻¹ w := by
  have hmul : HasDerivAt (fun z : ℂ => rotation c * z) (rotation c) w := by
    have hid : HasDerivAt (fun z : ℂ => z) 1 w := hasDerivAt_id w
    simpa only [mul_one] using hid.const_mul (rotation c)
  have h := (hmul.clog hw).add_const ((c : ℂ) * I)
  have hrot : rotation c ≠ 0 := exp_ne_zero _
  exact h.congr_deriv (div_mul_cancel_left₀ hrot w)
theorem analyticOnNhd_rotatedLog (c : ℝ) : AnalyticOnNhd ℂ (rotatedLog c) (sector c) := by
  have hdiff : DifferentiableOn ℂ (rotatedLog c) (sector c) :=
    fun _ hw => (hasDerivAt_rotatedLog hw).differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd (isOpen_sector c)
def coordinate {ι : Type*} [Fintype ι] (c : ℝ) (n : ℕ) (p : Shape ι) (w : ℂ) : ℂ :=
  (n : ℂ) * rotatedLog c w + exponent p w
theorem exp_coordinate_div {ι : Type*} [Fintype ι] (n : ℕ) (hn : 0 < n)
    (p : Shape ι) {c : ℝ} {w : ℂ} (hw : w ∈ sector c) :
    Complex.exp (coordinate c n p w / (n : ℂ)) =
      w * Complex.exp (exponent p w / (n : ℂ)) := by
  rw [coordinate, add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
    exp_add, exp_rotatedLog hw]
theorem coordinate_re_pos_iff {ι : Type*} [Fintype ι] (n : ℕ) (hn : 0 < n)
    (p : Shape ι) {c : ℝ} {w : ℂ} (hw : w ∈ sector c) :
    0 < (coordinate c n p w).re ↔ 1 < ‖w * Complex.exp (exponent p w / (n : ℂ))‖ := by
  rw [← exp_coordinate_div n hn p hw, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp,
    ← Complex.ofReal_natCast, Complex.div_ofReal_re]
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · exact fun h => div_pos h hq
  · intro h
    simpa only [zero_mul] using (lt_div_iff₀ hq).mp h
theorem hasDerivAt_exponent_spatial {ι : Type*} [Fintype ι]
    (p : Shape ι) {w : ℂ} (hsite : ∀ i, site (p.1 i) ≠ w) :
    HasDerivAt (exponent p)
      (∑ i, 2 * (p.2 i : ℂ) * site (p.1 i) / (site (p.1 i) - w)^2) w := by
  unfold exponent
  apply HasDerivAt.fun_sum
  intro i _
  let a := site (p.1 i)
  have hnum := (hasDerivAt_const w a).fun_add (hasDerivAt_id w)
  have hden := (hasDerivAt_const w a).fun_sub (hasDerivAt_id w)
  have h := (hnum.fun_div hden (sub_ne_zero.mpr (hsite i))).const_mul (p.2 i : ℂ)
  change HasDerivAt (fun z : ℂ => (p.2 i : ℂ) * ((a + z) / (a - z)))
    (2 * (p.2 i : ℂ) * a / (a - w)^2) w
  refine h.congr_deriv ?_
  simp [div_eq_mul_inv]
  ring
theorem hasDerivAt_coordinate {ι : Type*} [Fintype ι] (n : ℕ) (hn : 0 < n)
    (p : Shape ι) {c : ℝ} {w : ℂ} (hw : w ∈ sector c) (hsite : ∀ i, site (p.1 i) ≠ w) :
    HasDerivAt (coordinate c n p) ((n : ℂ) / w * ContourAtomMotion.phaseDeriv n p w) w := by
  have h := ((hasDerivAt_rotatedLog hw).const_mul (n : ℂ)).fun_add
    (hasDerivAt_exponent_spatial p hsite)
  refine h.congr_deriv ?_
  unfold ContourAtomMotion.phaseDeriv
  field_simp [sector_ne_zero hw, Nat.cast_ne_zero.mpr hn.ne']
theorem tendsto_pole_mul_coordinate {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Shape ι) (i : ι) {c : ℝ}
    (hsector : site (p.1 i) ∈ sector c)
    (hdistinct : ∀ j, j ≠ i → site (p.1 j) ≠ site (p.1 i)) :
    Tendsto (fun w => (site (p.1 i) - w) * coordinate c n p w) (𝓝[≠] site (p.1 i))
      (𝓝 (2 * (p.2 i : ℂ) * site (p.1 i))) := by
  classical
  let a := site (p.1 i)
  let R := fun w : ℂ => (n : ℂ) * rotatedLog c w +
    ∑ j ∈ Finset.univ.erase i, (p.2 j : ℂ) * kernel (p.1 j) w
  have hreg : ContinuousAt R a := by
    apply ((hasDerivAt_rotatedLog hsector).continuousAt.const_mul (n : ℂ)).add
    apply DifferentiableAt.continuousAt (𝕜 := ℂ)
    apply DifferentiableAt.fun_sum
    intro j hj
    have hne : site (p.1 j) - a ≠ 0 :=
      sub_ne_zero.mpr (hdistinct j (Finset.mem_erase.mp hj).1)
    unfold kernel
    exact (((differentiableAt_const _).add differentiableAt_id).div
      ((differentiableAt_const _).sub differentiableAt_id) hne).const_mul _
  let f := fun w : ℂ => (a - w) * R w + (p.2 i : ℂ) * (a + w)
  have hcont : ContinuousAt f a :=
    ((continuousAt_const.sub continuousAt_id).mul hreg).add
      ((continuousAt_const.add continuousAt_id).const_mul _)
  have hvalue : f a = 2 * (p.2 i : ℂ) * a := by
    simp only [f, sub_self, zero_mul, zero_add]
    ring
  rw [← hvalue]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hne : a - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  have hsplit : exponent p w =
      (∑ j ∈ Finset.univ.erase i, (p.2 j : ℂ) * kernel (p.1 j) w) +
        (p.2 i : ℂ) * kernel (p.1 i) w :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  change f w = (a - w) * coordinate c n p w
  rw [coordinate, hsplit]
  have hterm : (a - w) * ((p.2 i : ℂ) * kernel (p.1 i) w) =
      (p.2 i : ℂ) * (a + w) := by
    change (a - w) * ((p.2 i : ℂ) * ((a + w) / (a - w))) = _
    rw [mul_left_comm, mul_comm (a - w), div_mul_cancel₀ _ hne]
  dsimp only [f, R]
  simp only [mul_add, hterm, add_assoc]
theorem tendsto_norm_coordinate_at_site {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Shape ι) (i : ι) {c : ℝ}
    (hsector : site (p.1 i) ∈ sector c)
    (hdistinct : ∀ j, j ≠ i → site (p.1 j) ≠ site (p.1 i))
    (hpositive : 0 < p.2 i) :
    Tendsto (fun w => ‖coordinate c n p w‖) (𝓝[≠] site (p.1 i)) atTop := by
  let a := site (p.1 i)
  let residue : ℂ := 2 * (p.2 i : ℂ) * a
  have ha : a ≠ 0 := exp_ne_zero _
  have hres : 0 < ‖residue‖ := norm_pos_iff.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hpositive.ne')) ha)
  have hlarge := (tendsto_pole_mul_coordinate n p i hsector hdistinct).norm.eventually
    (Ioi_mem_nhds (half_lt_self hres))
  apply Filter.tendsto_atTop.mpr
  intro M
  let K := max 1 M
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hdist : Tendsto (fun w : ℂ => ‖a - w‖) (𝓝[≠] a) (𝓝 0) := by
    have h : ContinuousAt (fun w : ℂ => ‖a - w‖) a :=
      (continuousAt_const.sub continuousAt_id).norm
    simpa only [sub_self, norm_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hlarge, hdist.eventually (Iio_mem_nhds (div_pos (half_pos hres) hK))]
    with w hprod hsmall
  change ‖residue‖ / 2 < ‖(a - w) * coordinate c n p w‖ at hprod
  change ‖a - w‖ < ‖residue‖ / 2 / K at hsmall
  rw [norm_mul (a - w) (coordinate c n p w)] at hprod
  by_contra! h
  have hle : ‖a - w‖ * ‖coordinate c n p w‖ ≤ ‖a - w‖ * K :=
    mul_le_mul_of_nonneg_left (h.le.trans (le_max_right _ _)) (norm_nonneg _)
  exact (not_lt_of_ge (hle.trans ((lt_div_iff₀ hK).mp hsmall).le)) hprod
end Krzyz.BoundaryCapMap
end Replay_BoundaryCapMap
noncomputable section Replay_BoundaryCapProper
open Filter Set Complex Krzyz.AtomMotion
open scoped Topology
namespace Krzyz.BoundaryCapMap
theorem coordinate_re_eq_zero_iff {ι : Type*} [Fintype ι] (n : ℕ) (hn : 0 < n)
    (p : Shape ι) {c : ℝ} {w : ℂ} (hw : w ∈ sector c) :
    (coordinate c n p w).re = 0 ↔ ‖w * Complex.exp (exponent p w / (n : ℂ))‖ = 1 := by
  rw [← exp_coordinate_div n hn p hw, Complex.norm_exp, Real.exp_eq_one_iff,
    ← Complex.ofReal_natCast, Complex.div_ofReal_re]
  rw [div_eq_iff (Nat.cast_ne_zero.mpr hn.ne'), zero_mul]
theorem isCompact_cap_preimage {ι : Type*} [Fintype ι] (n : ℕ) (hn : 0 < n)
    (p : Shape ι) (i : ι) {c : ℝ} {D K : Set ℂ}
    (hcap : D ⊆ disk) (hsector : closure D ⊆ sector c)
    (hpole : site (p.1 i) ∈ closure D) (hpositive : 0 < p.2 i)
    (hsole : ∀ j, j ≠ i → site (p.1 j) ∉ closure D)
    (hboundary : ∀ w ∈ closure D \ D, w ≠ site (p.1 i) →
      ‖w * Complex.exp (exponent p w / (n : ℂ))‖ = 1)
    (hK : IsCompact K) (hKright : K ⊆ {v : ℂ | 0 < v.re}) :
    IsCompact (D ∩ coordinate c n p ⁻¹' K) := by
  let P := D ∩ coordinate c n p ⁻¹' K
  have hP : P ⊆ D := inter_subset_left
  have hbounded : Bornology.IsBounded P :=
    Metric.isBounded_ball.subset (hP.trans hcap)
  have ha : site (p.1 i) ∉ D := by
    intro h
    have hnorm := mem_disk.mp (hcap h)
    rw [norm_site] at hnorm
    exact lt_irrefl 1 hnorm
  have hdistinct (j : ι) (hj : j ≠ i) : site (p.1 j) ≠ site (p.1 i) := by
    intro he
    exact hsole j hj (he.symm ▸ hpole)
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨isClosed_of_closure_subset ?_, hbounded⟩
  intro w hw
  have hclosure : w ∈ closure D := closure_mono hP hw
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hw
  have huD (k : ℕ) : u k ∈ D := hP (hu k)
  have huK (k : ℕ) : coordinate c n p (u k) ∈ K := (hu k).2
  have hne : w ≠ site (p.1 i) := by
    intro he
    have hoff : Tendsto u atTop (𝓝[≠] site (p.1 i)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨he ▸ hlim, Eventually.of_forall fun k => ?_⟩
      change u k ≠ site (p.1 i)
      exact fun hk => ha (hk ▸ huD k)
    have hnorm := (tendsto_norm_coordinate_at_site n p i (hsector hpole) hdistinct hpositive).comp hoff
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp hnorm (R + 1)).exists
    have hle := hR (coordinate c n p (u k)) (huK k)
    change R + 1 ≤ ‖coordinate c n p (u k)‖ at hk
    linarith
  have hsites (j : ι) : site (p.1 j) ≠ w := by
    by_cases hj : j = i
    · subst j
      exact hne.symm
    · exact fun he => hsole j hj (he.symm ▸ hclosure)
  have hc := (hasDerivAt_coordinate n hn p (hsector hclosure) hsites).continuousAt
  have hKw : coordinate c n p w ∈ K :=
    hK.isClosed.mem_of_tendsto (hc.tendsto.comp hlim) (Eventually.of_forall huK)
  refine ⟨?_, hKw⟩
  by_contra hwD
  have hzero := (coordinate_re_eq_zero_iff n hn p (hsector hclosure)).mpr
    (hboundary w ⟨hclosure, hwD⟩ hne)
  have hright : 0 < (coordinate c n p w).re := hKright hKw
  rw [hzero] at hright
  exact lt_irrefl 0 hright
end Krzyz.BoundaryCapMap
end Replay_BoundaryCapProper
noncomputable section Replay_BoundaryRadial
open Filter Set
open scoped BigOperators Topology
namespace Krzyz.BoundaryRadial
def kernel (c s : ℝ) : ℝ := Real.sinh s / (s * (Real.cosh s - c))
def kernelSlope (c s : ℝ) : ℝ :=
  (s * (1 - c * Real.cosh s) - Real.sinh s * (Real.cosh s - c)) /
    (s * (Real.cosh s - c)) ^ 2
theorem cosh_sub_pos {c s : ℝ} (hc : c ≤ 1) (hs : 0 < s) :
    0 < Real.cosh s - c :=
  sub_pos.mpr (hc.trans_lt (Real.one_lt_cosh.mpr hs.ne'))
theorem hasDerivAt_kernel {c s : ℝ} (hc : c ≤ 1) (hs : 0 < s) :
    HasDerivAt (kernel c) (kernelSlope c s) s := by
  have hquot :=
    (Real.hasDerivAt_sinh s).fun_div
      ((hasDerivAt_id s).fun_mul ((Real.hasDerivAt_cosh s).sub_const c))
      (mul_ne_zero hs.ne' (cosh_sub_pos hc hs).ne')
  have hnum :
      Real.cosh s * (s * (Real.cosh s - c)) -
          Real.sinh s * (1 * (Real.cosh s - c) + s * Real.sinh s) =
        s * (1 - c * Real.cosh s) - Real.sinh s * (Real.cosh s - c) := by
    calc
      _ = s * (Real.cosh s ^ 2 - Real.sinh s ^ 2 - c * Real.cosh s) -
          Real.sinh s * (Real.cosh s - c) := by ring
      _ = _ := by rw [Real.cosh_sq_sub_sinh_sq]
  change HasDerivAt (fun y : ℝ => Real.sinh y / (y * (Real.cosh y - c))) (kernelSlope c s) s
  simpa only [kernelSlope, id_eq, hnum] using hquot
theorem kernelSlope_neg {c s : ℝ} (hl : -1 ≤ c) (hc : c ≤ 1) (hs : 0 < s) :
    kernelSlope c s < 0 := by
  have hcosh : 0 < Real.cosh s - c := cosh_sub_pos hc hs
  have hcompare : 1 - c * Real.cosh s ≤ Real.cosh s - c := by
    have hprod := mul_nonneg (show 0 ≤ 1 + c by linarith)
      (sub_nonneg.mpr (Real.one_le_cosh s))
    nlinarith only [hprod]
  have hlt : s * (1 - c * Real.cosh s) < Real.sinh s * (Real.cosh s - c) :=
    (mul_le_mul_of_nonneg_left hcompare hs.le).trans_lt
      (mul_lt_mul_of_pos_right (Real.self_lt_sinh_iff.mpr hs) hcosh)
  exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (pow_pos (mul_pos hs hcosh) _)
theorem strictAntiOn_kernel {c : ℝ} (hl : -1 ≤ c) (hc : c ≤ 1) :
    StrictAntiOn (kernel c) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro s hs
    exact (hasDerivAt_kernel hc hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    rw [(hasDerivAt_kernel hc hs).deriv]
    exact kernelSlope_neg hl hc hs
def level {ι : Type*} [Fintype ι] (q : ℝ) (weight cosine : ι → ℝ) (s : ℝ) : ℝ :=
  s * (1 - (∑ i, weight i * kernel (cosine i) s) / q)
theorem level_eq_sub {ι : Type*} [Fintype ι] (q : ℝ) (weight cosine : ι → ℝ)
    (hc : ∀ i, cosine i ≤ 1) {s : ℝ} (hs : 0 < s) :
    level q weight cosine s =
      s - (∑ i, weight i * (Real.sinh s / (Real.cosh s - cosine i))) / q := by
  have hsum : s * (∑ i, weight i * kernel (cosine i) s) =
      ∑ i, weight i * (Real.sinh s / (Real.cosh s - cosine i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold kernel
    field_simp [hs.ne', (cosh_sub_pos (hc i) hs).ne']
  rw [level, mul_sub, mul_one, ← mul_div_assoc, hsum]
theorem hasDerivAt_level {ι : Type*} [Fintype ι] (q : ℝ) (weight cosine : ι → ℝ)
    (hc : ∀ i, cosine i ≤ 1) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (level q weight cosine)
      ((1 - (∑ i, weight i * kernel (cosine i) s) / q) -
        s * ((∑ i, weight i * kernelSlope (cosine i) s) / q)) s := by
  have hsum : HasDerivAt (fun x => ∑ i, weight i * kernel (cosine i) x)
      (∑ i, weight i * kernelSlope (cosine i) s) s :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_kernel (hc i) hs).const_mul (weight i)
  have hprod := (hasDerivAt_id s).fun_mul ((hsum.div_const q).const_sub 1)
  change HasDerivAt (fun x : ℝ => x * (1 - (∑ i, weight i * kernel (cosine i) x) / q)) _ s
  simpa only [id_eq, one_mul, mul_neg, sub_eq_add_neg] using hprod
theorem deriv_level_pos {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q)
    (weight cosine : ι → ℝ) (hl : ∀ i, -1 ≤ cosine i) (hc : ∀ i, cosine i ≤ 1)
    (hw : ∀ i, 0 ≤ weight i) (hwpos : ∃ i, 0 < weight i)
    {s : ℝ} (hs : 0 < s) (hlevel : 0 ≤ level q weight cosine s) :
    0 < deriv (level q weight cosine) s := by
  have hfactor : 0 ≤ 1 - (∑ i, weight i * kernel (cosine i) s) / q :=
    (mul_nonneg_iff_of_pos_left hs).mp hlevel
  have hsum : (∑ i, weight i * kernelSlope (cosine i) s) < 0 := by
    apply Finset.sum_neg'
    · intro i _
      exact mul_nonpos_of_nonneg_of_nonpos (hw i) (kernelSlope_neg (hl i) (hc i) hs).le
    · obtain ⟨i, hi⟩ := hwpos
      exact ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg hi (kernelSlope_neg (hl i) (hc i) hs)⟩
  rw [(hasDerivAt_level q weight cosine hc hs).deriv]
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg hs (div_neg_of_neg_of_pos hsum hq)).trans_le hfactor)
theorem level_lt_of_nonneg {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q)
    (weight cosine : ι → ℝ) (hl : ∀ i, -1 ≤ cosine i) (hc : ∀ i, cosine i ≤ 1)
    (hw : ∀ i, 0 ≤ weight i) (hwpos : ∃ i, 0 < weight i)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (hlevel : 0 ≤ level q weight cosine s) :
    level q weight cosine s < level q weight cosine t := by
  have hsum : (∑ i, weight i * kernel (cosine i) t) <
      ∑ i, weight i * kernel (cosine i) s := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left
        (strictAntiOn_kernel (hl i) (hc i) hs (hs.trans hst) hst).le (hw i)
    · obtain ⟨i, hi⟩ := hwpos
      exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left
        (strictAntiOn_kernel (hl i) (hc i) hs (hs.trans hst) hst) hi⟩
  have hfactor : 0 ≤ 1 - (∑ i, weight i * kernel (cosine i) s) / q :=
    (mul_nonneg_iff_of_pos_left hs).mp hlevel
  have hincrease : 1 - (∑ i, weight i * kernel (cosine i) s) / q <
      1 - (∑ i, weight i * kernel (cosine i) t) / q :=
    sub_lt_sub_left (div_lt_div_of_pos_right hsum hq) 1
  exact (mul_lt_mul_of_pos_left hincrease hs).trans_le
    (mul_le_mul_of_nonneg_right hst.le (hfactor.trans hincrease.le))
theorem quotient_upper {c s : ℝ} (hc : c ≤ 1) (hs : 1 ≤ s) :
    Real.sinh s / (Real.cosh s - c) ≤ Real.cosh 1 / (Real.cosh 1 - 1) := by
  have hcosh := cosh_sub_pos hc (zero_lt_one.trans_le hs)
  have hcosh_one := cosh_sub_pos (c := 1) le_rfl zero_lt_one
  have hmono : Real.cosh 1 ≤ Real.cosh s :=
    Real.cosh_strictMonoOn.monotoneOn (mem_Ici.mpr zero_le_one)
      (mem_Ici.mpr (zero_le_one.trans hs)) hs
  calc
    _ ≤ Real.cosh s / (Real.cosh s - c) :=
      div_le_div_of_nonneg_right (Real.sinh_lt_cosh s).le hcosh.le
    _ ≤ _ := (div_le_div_iff₀ hcosh hcosh_one).mpr (by
      have hprod := mul_le_mul_of_nonneg_right hc (Real.cosh_pos 1).le
      nlinarith only [hmono, hprod])
theorem existsUnique_pos_level {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q)
    (weight cosine : ι → ℝ) (hl : ∀ i, -1 ≤ cosine i) (hc : ∀ i, cosine i ≤ 1)
    (hw : ∀ i, 0 ≤ weight i) (hwpos : ∃ i, 0 < weight i)
    {k : ℝ} (hk : 0 < k) :
    ∃! s : ℝ, 0 < s ∧ level q weight cosine s = k := by
  let a : ℝ := k / 2
  let B : ℝ := (∑ i, weight i * (Real.cosh 1 / (Real.cosh 1 - 1))) / q
  let b := k + B + 1
  have hB : 0 ≤ B := div_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw i)
      (div_nonneg (Real.cosh_pos 1).le (sub_nonneg.mpr (Real.one_le_cosh 1)))) hq.le
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have halow : level q weight cosine a ≤ k := by
    rw [level_eq_sub q weight cosine hc ha]
    have hsum : 0 ≤ (∑ i, weight i * (Real.sinh a / (Real.cosh a - cosine i))) / q :=
      div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i)
        (div_nonneg (Real.sinh_nonneg_iff.mpr ha.le) (cosh_sub_pos (hc i) ha).le)) hq.le
    dsimp only [a] at hsum ⊢
    linarith
  have hbhigh : k ≤ level q weight cosine b := by
    rw [level_eq_sub q weight cosine hc (zero_lt_one.trans_le hb)]
    have hsum : (∑ i, weight i * (Real.sinh b / (Real.cosh b - cosine i))) / q ≤ B :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (quotient_upper (hc i) hb) (hw i)) hq.le
    dsimp only [b] at hsum ⊢
    linarith
  have hcont : ContinuousOn (level q weight cosine) (Icc a b) := by
    intro x hx
    exact (hasDerivAt_level q weight cosine hc (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hval⟩ := intermediate_value_Icc hab hcont ⟨halow, hbhigh⟩
  have hs0 : 0 < s := ha.trans_le hs.1
  refine ⟨s, ⟨hs0, hval⟩, ?_⟩
  rintro r ⟨hr, hrk⟩
  rcases lt_trichotomy r s with hrs | hrs | hsr
  · have hlt := level_lt_of_nonneg hq weight cosine hl hc hw hwpos hr hrs (by simpa only [hrk] using hk.le)
    rw [hrk, hval] at hlt
    exact (lt_irrefl k hlt).elim
  · exact hrs
  · have hlt := level_lt_of_nonneg hq weight cosine hl hc hw hwpos hs0 hsr (by simpa only [hval] using hk.le)
    rw [hval, hrk] at hlt
    exact (lt_irrefl k hlt).elim
theorem tendsto_kernel_zero_right {c : ℝ} (hc : c < 1) :
    Tendsto (kernel c) (𝓝[>] (0 : ℝ)) (𝓝 (1 / (1 - c))) := by
  have hsinh : Tendsto (fun s : ℝ => Real.sinh s / s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [zero_add, Real.sinh_zero, Real.cosh_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]
      using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  have hcont : ContinuousAt (fun s : ℝ => Real.cosh s - c) 0 :=
    (Real.continuous_cosh.sub continuous_const).continuousAt
  have hcosh : Tendsto (fun s : ℝ => Real.cosh s - c) (𝓝[>] (0 : ℝ)) (𝓝 (1 - c)) := by
    simpa only [Real.cosh_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : kernel c = fun s => (Real.sinh s / s) / (Real.cosh s - c) := by
    funext s
    rw [kernel, div_div]
  rw [heq]
  exact hsinh.div hcosh (sub_ne_zero.mpr hc.ne')
theorem kernel_lt_boundaryValue {c s : ℝ} (hl : -1 ≤ c) (hc : c < 1)
    (hs : 0 < s) : kernel c s < 1 / (1 - c) := by
  have hhalf : 0 < s / 2 := by linarith
  have hanti := strictAntiOn_kernel hl hc.le
  have hcompare : kernel c (s / 2) ≤ 1 / (1 - c) := by
    apply ge_of_tendsto (tendsto_kernel_zero_right hc)
    have hleft : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < s / 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds hhalf)
    filter_upwards [self_mem_nhdsWithin, hleft] with x hx hxhalf
    exact (hanti hx hhalf hxhalf).le
  exact (hanti hhalf hs (by linarith)).trans_le hcompare
theorem exists_pos_zero_level_iff {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q)
    (weight cosine : ι → ℝ) (hl : ∀ i, -1 ≤ cosine i) (hc : ∀ i, cosine i < 1)
    (hw : ∀ i, 0 ≤ weight i) (hwpos : ∃ i, 0 < weight i) :
    (∃ s : ℝ, 0 < s ∧ level q weight cosine s = 0) ↔
      q < ∑ i, weight i / (1 - cosine i) := by
  constructor
  · rintro ⟨s, hs, hz⟩
    have hfactor : 1 - (∑ i, weight i * kernel (cosine i) s) / q = 0 :=
      (mul_eq_zero.mp hz).resolve_left hs.ne'
    have hsum : (∑ i, weight i * kernel (cosine i) s) = q := by
      simpa only [one_mul] using
        (div_eq_iff hq.ne').mp (sub_eq_zero.mp hfactor).symm
    rw [← hsum]
    apply Finset.sum_lt_sum
    · intro i _
      simpa only [← mul_div_assoc, mul_one] using
        mul_le_mul_of_nonneg_left (kernel_lt_boundaryValue (hl i) (hc i) hs).le (hw i)
    · obtain ⟨i, hi⟩ := hwpos
      refine ⟨i, Finset.mem_univ i, ?_⟩
      simpa only [← mul_div_assoc, mul_one] using
        mul_lt_mul_of_pos_left (kernel_lt_boundaryValue (hl i) (hc i) hs) hi
  · intro hboundary
    have ht : Tendsto (fun s : ℝ => ∑ i, weight i * kernel (cosine i) s)
        (𝓝[>] (0 : ℝ)) (𝓝 (∑ i, weight i / (1 - cosine i))) := by
      apply tendsto_finsetSum
      intro i _
      simpa only [← mul_div_assoc, mul_one] using
        tendsto_const_nhds.mul (tendsto_kernel_zero_right (hc i))
    have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    obtain ⟨a, ha, hasum⟩ := (hpos.and (ht.eventually (Ioi_mem_nhds hboundary))).exists
    have halow : level q weight cosine a < 0 := by
      have hdiv : 1 < (∑ i, weight i * kernel (cosine i) a) / q :=
        (lt_div_iff₀ hq).mpr (by simpa only [one_mul] using hasum)
      exact mul_neg_of_pos_of_neg ha (sub_neg.mpr hdiv)
    have hc' : ∀ i, cosine i ≤ 1 := fun i => (hc i).le
    obtain ⟨b, ⟨hb, hbval⟩, _⟩ :=
      existsUnique_pos_level hq weight cosine hl hc' hw hwpos (k := 1) zero_lt_one
    have hbpos : 0 < level q weight cosine b := by rw [hbval]; exact zero_lt_one
    have hab : a ≤ b := by
      by_contra! h
      have hlt := level_lt_of_nonneg hq weight cosine hl hc' hw hwpos hb h hbpos.le
      exact (not_lt_of_ge hbpos.le) (hlt.trans halow)
    have hcont : ContinuousOn (level q weight cosine) (Icc a b) := by
      intro s hs
      exact (hasDerivAt_level q weight cosine hc' (ha.trans_le hs.1)).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hval⟩ := intermediate_value_Icc hab hcont ⟨halow.le, hbpos.le⟩
    exact ⟨s, ha.trans_le hs.1, hval⟩
end Krzyz.BoundaryRadial
end Replay_BoundaryRadial
noncomputable section Replay_BoundaryRadialMap
open Set
open scoped BigOperators ComplexConjugate Topology
namespace Krzyz.BoundaryRadial
def point (u : ℂ) (s : ℝ) : ℂ := (Real.exp (-s) : ℂ) * u
def atomCosine (u : ℂ) (angle : ℝ) : ℝ := (AtomMotion.site angle * conj u).re
def diskMap {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι) (z : ℂ) : ℂ :=
  z * Complex.exp (AtomMotion.exponent p z / (q : ℂ))
theorem norm_point {u : ℂ} (hu : ‖u‖ = 1) (s : ℝ) :
    ‖point u s‖ = Real.exp (-s) := by
  rw [point, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), hu, mul_one]
theorem atomCosine_bounds {u : ℂ} (hu : ‖u‖ = 1) (angle : ℝ) :
    -1 ≤ atomCosine u angle ∧ atomCosine u angle ≤ 1 := by
  have h := Complex.abs_re_le_norm (AtomMotion.site angle * conj u)
  rw [Complex.norm_mul, AtomMotion.norm_site, Complex.norm_conj, hu, one_mul] at h
  exact abs_le.mp h
theorem re_atomKernel_along_ray {u : ℂ} (hu : ‖u‖ = 1) (angle s : ℝ) :
    (AtomMotion.kernel angle (point u s)).re =
      Real.sinh s / (Real.cosh s - atomCosine u angle) := by
  let r := Real.exp (-s)
  let a := AtomMotion.site angle
  let z := point u s
  let c := atomCosine u angle
  have hr : 0 < r := Real.exp_pos _
  have hasq : Complex.normSq a = 1 := by
    rw [Complex.normSq_eq_norm_sq, show a = AtomMotion.site angle from rfl,
      AtomMotion.norm_site, one_pow]
  have hzsq : Complex.normSq z = r ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, show z = point u s from rfl, norm_point hu]
  have hprod : (a * conj z).re = r * c := by
    change (a * conj ((r : ℂ) * u)).re = r * (a * conj u).re
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul]
  have hformula : (AtomMotion.kernel angle z).re =
      (Complex.normSq a - Complex.normSq z) / Complex.normSq (a - z) := by
    unfold AtomMotion.kernel
    change ((a + z) / (a - z)).re = _
    rw [Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.normSq_apply]
    ring
  have hexp : Real.exp s * r = 1 := by
    change Real.exp s * Real.exp (-s) = 1
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hnum : 1 - r ^ 2 = 2 * r * Real.sinh s := by
    rw [Real.sinh_eq]
    change 1 - r ^ 2 = 2 * r * ((Real.exp s - r) / 2)
    nlinarith only [hexp]
  have hden : 1 + r ^ 2 - 2 * (r * c) = 2 * r * (Real.cosh s - c) := by
    rw [Real.cosh_eq]
    change 1 + r ^ 2 - 2 * (r * c) = 2 * r * ((Real.exp s + r) / 2 - c)
    nlinarith only [hexp]
  change (AtomMotion.kernel angle z).re = Real.sinh s / (Real.cosh s - c)
  rw [hformula, Complex.normSq_sub, hasq, hzsq, hprod, hnum, hden]
  exact mul_div_mul_left _ _ (mul_pos zero_lt_two hr).ne'
theorem norm_diskMap_along_ray {ι : Type*} [Fintype ι] {u : ℂ} (hu : ‖u‖ = 1)
    (q : ℝ) (p : AtomMotion.Shape ι) {s : ℝ} (hs : 0 < s) :
    ‖diskMap q p (point u s)‖ =
      Real.exp (-level q p.2 (fun i => atomCosine u (p.1 i)) s) := by
  have hexponent : (AtomMotion.exponent p (point u s)).re =
      ∑ i, p.2 i * (Real.sinh s / (Real.cosh s - atomCosine u (p.1 i))) := by
    simp only [AtomMotion.exponent, Complex.re_sum, Complex.re_ofReal_mul,
      re_atomKernel_along_ray hu]
  rw [diskMap, Complex.norm_mul, norm_point hu, Complex.norm_exp, Complex.div_ofReal_re,
    hexponent, ← Real.exp_add,
    level_eq_sub q p.2 _ (fun i => (atomCosine_bounds hu (p.1 i)).2) hs]
  congr 1
  ring
theorem exists_pos_norm_one_iff_away_from_atoms {ι : Type*} [Fintype ι] [Nonempty ι]
    {u : ℂ} (hu : ‖u‖ = 1) {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι)
    (hp : ∀ i, 0 < p.2 i) (haway : ∀ i, u ≠ AtomMotion.site (p.1 i)) :
    (∃ s : ℝ, 0 < s ∧ ‖diskMap q p (point u s)‖ = 1) ↔
      q < ∑ i, 2 * p.2 i / ‖AtomMotion.site (p.1 i) - u‖ ^ 2 := by
  let cosine := fun i => atomCosine u (p.1 i)
  have hsq (i : ι) : ‖AtomMotion.site (p.1 i) - u‖ ^ 2 = 2 * (1 - cosine i) := by
    have hsiteSq : Complex.normSq (AtomMotion.site (p.1 i)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, AtomMotion.norm_site, one_pow]
    have huSq : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, hsiteSq, huSq]
    change 1 + 1 - 2 * cosine i = 2 * (1 - cosine i)
    ring
  have hcosine (i : ι) : cosine i < 1 := by
    have hpos : 0 < ‖AtomMotion.site (p.1 i) - u‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (haway i).symm)) _
    rw [hsq] at hpos
    linarith
  have hsum : (∑ i, 2 * p.2 i / ‖AtomMotion.site (p.1 i) - u‖ ^ 2) =
      ∑ i, p.2 i / (1 - cosine i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hsq, mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [hsum, ← exists_pos_zero_level_iff hq p.2 cosine
    (fun j => (atomCosine_bounds hu (p.1 j)).1) hcosine (fun j => (hp j).le) ⟨i, hp i⟩]
  constructor
  · rintro ⟨s, hs, hnorm⟩
    rw [norm_diskMap_along_ray hu q p hs, ← Real.exp_zero] at hnorm
    exact ⟨s, hs, neg_eq_zero.mp (Real.exp_injective hnorm)⟩
  · rintro ⟨s, hs, hzero⟩
    refine ⟨s, hs, ?_⟩
    rw [norm_diskMap_along_ray hu q p hs]
    change Real.exp (-level q p.2 cosine s) = 1
    rw [hzero, neg_zero, Real.exp_zero]
end Krzyz.BoundaryRadial
end Replay_BoundaryRadialMap
noncomputable section Replay_BoundaryAngle
namespace Krzyz.BoundaryAngle
open scoped Topology
open ContinuousLinearMap
theorem hasDerivAt_angle_on_level {Y F : ℝ × ℝ → ℝ} {s : ℝ → ℝ}
    {θ ds p q : ℝ} (hs : HasDerivAt s ds θ) (hq : 0 < q)
    (hF : HasFDerivAt F (p • fst ℝ ℝ ℝ + q • snd ℝ ℝ ℝ) (θ, s θ))
    (hY : HasFDerivAt Y (q • fst ℝ ℝ ℝ - p • snd ℝ ℝ ℝ) (θ, s θ))
    (hlevel : ∀ᶠ t in 𝓝 θ, F (t, s t) = F (θ, s θ)) :
    HasDerivAt (fun t => Y (t, s t)) (q + p ^ 2 / q) θ := by
  have hpath : HasDerivAt (fun t => (t, s t)) (1, ds) θ := (hasDerivAt_id' θ).prodMk hs
  have hF' : HasDerivAt (fun t => F (t, s t)) (p + q * ds) θ := by
    simpa [Function.comp_def] using hF.comp_hasDerivAt θ hpath
  have hzero : HasDerivAt (fun t => F (t, s t)) 0 θ :=
    (hasDerivAt_const θ (F (θ, s θ))).congr_of_eventuallyEq hlevel
  have hz := hF'.unique hzero
  have hd : ds = -p / q := by
    apply (eq_div_iff hq.ne').mpr
    linarith only [hz, mul_comm q ds]
  have hY' : HasDerivAt (fun t => Y (t, s t)) (q - p * ds) θ := by
    simpa [Function.comp_def] using hY.comp_hasDerivAt θ hpath
  have hvalue : q - p * ds = q + p ^ 2 / q := by
    rw [hd]
    ring
  simpa only [hvalue] using hY'
theorem angle_speed_pos {p q : ℝ} (hq : 0 < q) : 0 < q + p ^ 2 / q :=
  add_pos_of_pos_of_nonneg hq (div_nonneg (sq_nonneg p) hq.le)
end Krzyz.BoundaryAngle
end Replay_BoundaryAngle
noncomputable section Replay_BoundaryLift
open Filter Set
open scoped Topology
open ContinuousLinearMap
namespace Krzyz.BoundaryLift
def lift {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι) (w : ℂ) : ℂ :=
  w - Complex.I * (AtomMotion.exponent p (Complex.exp (Complex.I * w)) / (q : ℂ))
def angle {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι) (v : ℝ × ℝ) : ℝ :=
  (lift q p (Complex.equivRealProdCLM.symm v)).re
def radial {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι) (v : ℝ × ℝ) : ℝ :=
  (lift q p (Complex.equivRealProdCLM.symm v)).im
theorem exp_I_mul_lift {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι) (w : ℂ) :
    Complex.exp (Complex.I * lift q p w) = BoundaryRadial.diskMap q p (Complex.exp (Complex.I * w)) := by
  rw [lift, mul_sub, ← mul_assoc, Complex.I_mul_I, neg_one_mul, sub_neg_eq_add,
    Complex.exp_add, BoundaryRadial.diskMap]
theorem exp_I_mul_coordinate (θ s : ℝ) :
    Complex.exp (Complex.I * Complex.equivRealProdCLM.symm (θ, s)) =
      BoundaryRadial.point (AtomMotion.site θ) s := by
  have hexp :
      Complex.I * Complex.equivRealProdCLM.symm (θ, s) =
        ((-s : ℝ) : ℂ) + (θ : ℂ) * Complex.I := by
    rw [Complex.equivRealProdCLM_symm_apply]
    change Complex.I * ((θ : ℂ) + (s : ℂ) * Complex.I) = _
    calc
      _ = (θ : ℂ) * Complex.I + (s : ℂ) * (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I, Complex.ofReal_neg]; ring
  rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, BoundaryRadial.point, AtomMotion.site]
theorem lift_add_two_pi {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι) (w : ℂ) :
    lift q p (w + ((2 * Real.pi : ℝ) : ℂ)) = lift q p w + ((2 * Real.pi : ℝ) : ℂ) := by
  have hmul : Complex.I * (w + ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.I * w + 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  have hperiod : Complex.exp (Complex.I * (w + ((2 * Real.pi : ℝ) : ℂ))) =
      Complex.exp (Complex.I * w) := by
    rw [hmul]
    exact Complex.exp_periodic (Complex.I * w)
  simp only [lift, hperiod]
  ring
theorem angle_radial_add_two_pi {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι)
    (θ s : ℝ) :
    angle q p (θ + 2 * Real.pi, s) = angle q p (θ, s) + 2 * Real.pi ∧
      radial q p (θ + 2 * Real.pi, s) = radial q p (θ, s) := by
  have hcoord : Complex.equivRealProdCLM.symm (θ + 2 * Real.pi, s) =
      Complex.equivRealProdCLM.symm (θ, s) + ((2 * Real.pi : ℝ) : ℂ) := by
    simp only [Complex.equivRealProdCLM_symm_apply, Complex.ofReal_add]
    ring
  constructor
  · simp only [angle, hcoord, lift_add_two_pi, Complex.add_re, Complex.ofReal_re]
  · simp only [radial, hcoord, lift_add_two_pi, Complex.add_im, Complex.ofReal_im, add_zero]
theorem radial_eq_level {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι)
    (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    radial q p (θ, s) =
      BoundaryRadial.level q p.2 (fun i => BoundaryRadial.atomCosine (AtomMotion.site θ) (p.1 i)) s := by
  have hnorm :
      Real.exp (-radial q p (θ, s)) =
        ‖BoundaryRadial.diskMap q p (BoundaryRadial.point (AtomMotion.site θ) s)‖ := by
    rw [radial, ← exp_I_mul_coordinate θ s, ← exp_I_mul_lift q p, Complex.norm_exp, Complex.I_mul_re]
  rw [BoundaryRadial.norm_diskMap_along_ray (AtomMotion.norm_site θ) q p hs] at hnorm
  exact neg_inj.mp (Real.exp_injective hnorm)
theorem differentiableAt_lift {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι)
    {w : ℂ} (hw : 0 < w.im) : DifferentiableAt ℂ (lift q p) w := by
  have hnorm : ‖Complex.exp (Complex.I * w)‖ < 1 := by
    rw [Complex.norm_exp, Complex.I_mul_re, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hw
  have hden (i : ι) : AtomMotion.site (p.1 i) - Complex.exp (Complex.I * w) ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, AtomMotion.norm_site] at hnorm
    exact lt_irrefl 1 hnorm
  have hH : DifferentiableAt ℂ (AtomMotion.exponent p) (Complex.exp (Complex.I * w)) := by
    unfold AtomMotion.exponent
    apply DifferentiableAt.fun_sum
    intro i _
    unfold AtomMotion.kernel
    exact (differentiableAt_const _).mul
      (((differentiableAt_const _).add differentiableAt_id).div
        ((differentiableAt_const _).sub differentiableAt_id) (hden i))
  have hExp : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (Complex.I * z)) w :=
    Complex.differentiableAt_exp.comp w ((differentiableAt_const _).mul differentiableAt_id)
  unfold lift
  exact differentiableAt_id.sub
    ((differentiableAt_const _).mul ((hH.comp w hExp).div_const (q : ℂ)))
theorem hasFDerivAt_angle_radial {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι)
    (v : ℝ × ℝ) (hv : 0 < v.2) :
    let d := deriv (lift q p) (Complex.equivRealProdCLM.symm v)
    HasFDerivAt (angle q p) (d.re • fst ℝ ℝ ℝ - d.im • snd ℝ ℝ ℝ) v ∧
      HasFDerivAt (radial q p) (d.im • fst ℝ ℝ ℝ + d.re • snd ℝ ℝ ℝ) v := by
  dsimp only
  let coord : (ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  let d := deriv (lift q p) (coord v)
  have him : (coord v).im = v.2 := by
    change (Complex.equivRealProdCLM.symm v).im = v.2
    rw [Complex.equivRealProdCLM_symm_apply]
    simp
  have hw : 0 < (coord v).im := by rw [him]; exact hv
  have hd : HasDerivAt (lift q p) d (coord v) :=
    (differentiableAt_lift q p hw).hasDerivAt
  have hcoord : HasFDerivAt (fun u : ℝ × ℝ => lift q p (coord u))
      ((d • (1 : ℂ →L[ℝ] ℂ)).comp coord) v :=
    hd.complexToReal_fderiv.comp v coord.hasFDerivAt
  constructor
  · have hRe := Complex.reCLM.hasFDerivAt.comp v hcoord
    have heq : Complex.reCLM.comp ((d • (1 : ℂ →L[ℝ] ℂ)).comp coord) =
        d.re • fst ℝ ℝ ℝ - d.im • snd ℝ ℝ ℝ := by
      apply DFunLike.ext
      intro u
      change (d * Complex.equivRealProdCLM.symm u).re = d.re * u.1 - d.im * u.2
      rw [Complex.equivRealProdCLM_symm_apply]
      simp [Complex.mul_re, Complex.mul_im]
    rw [heq] at hRe
    exact hRe
  · have hIm := Complex.imCLM.hasFDerivAt.comp v hcoord
    have heq : Complex.imCLM.comp ((d • (1 : ℂ →L[ℝ] ℂ)).comp coord) =
        d.im • fst ℝ ℝ ℝ + d.re • snd ℝ ℝ ℝ := by
      apply DFunLike.ext
      intro u
      change (d * Complex.equivRealProdCLM.symm u).im = d.im * u.1 + d.re * u.2
      rw [Complex.equivRealProdCLM_symm_apply]
      simp [Complex.mul_re, Complex.mul_im, add_comm]
    rw [heq] at hIm
    exact hIm
theorem re_deriv_lift_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    (θ : ℝ) {s : ℝ} (hs : 0 < s) (hval : 0 ≤ radial q p (θ, s)) :
    0 < (deriv (lift q p) (Complex.equivRealProdCLM.symm (θ, s))).re := by
  let d := deriv (lift q p) (Complex.equivRealProdCLM.symm (θ, s))
  have hF : HasFDerivAt (radial q p) (d.im • fst ℝ ℝ ℝ + d.re • snd ℝ ℝ ℝ) (θ, s) :=
    (hasFDerivAt_angle_radial q p (θ, s) hs).2
  have hpath : HasDerivAt (fun t : ℝ => (θ, t)) (0, 1) s :=
    (hasDerivAt_const s θ).prodMk (hasDerivAt_id' s)
  have hradial : HasDerivAt (fun t : ℝ => radial q p (θ, t)) d.re s := by
    simpa [Function.comp_def] using hF.comp_hasDerivAt s hpath
  let cosine := fun i => BoundaryRadial.atomCosine (AtomMotion.site θ) (p.1 i)
  have heq : (fun t : ℝ => radial q p (θ, t)) =ᶠ[𝓝 s] BoundaryRadial.level q p.2 cosine := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact radial_eq_level q p θ ht
  have hlevel : 0 ≤ BoundaryRadial.level q p.2 cosine s :=
    hval.trans_eq (radial_eq_level q p θ hs)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hpos := BoundaryRadial.deriv_level_pos hq p.2 cosine
    (fun j => (BoundaryRadial.atomCosine_bounds (AtomMotion.norm_site θ) (p.1 j)).1)
    (fun j => (BoundaryRadial.atomCosine_bounds (AtomMotion.norm_site θ) (p.1 j)).2)
    (fun j => (hp j).le) ⟨i, hp i⟩ hs hlevel
  change 0 < d.re
  rw [← hradial.deriv, heq.deriv_eq]
  exact hpos
theorem exists_pos_angle_speed {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {s : ℝ → ℝ} {θ ds : ℝ} (hs : HasDerivAt s ds θ)
    (hspos : 0 < s θ) (hval : 0 ≤ radial q p (θ, s θ))
    (hlevel : ∀ᶠ t in 𝓝 θ, radial q p (t, s t) = radial q p (θ, s θ)) :
    ∃ speed : ℝ, 0 < speed ∧ HasDerivAt (fun t => angle q p (t, s t)) speed θ := by
  let d := deriv (lift q p) (Complex.equivRealProdCLM.symm (θ, s θ))
  have hpos : 0 < d.re := re_deriv_lift_pos hq p hp θ hspos hval
  have hY : HasFDerivAt (angle q p) (d.re • fst ℝ ℝ ℝ - d.im • snd ℝ ℝ ℝ) (θ, s θ) :=
    (hasFDerivAt_angle_radial q p (θ, s θ) hspos).1
  have hF : HasFDerivAt (radial q p) (d.im • fst ℝ ℝ ℝ + d.re • snd ℝ ℝ ℝ) (θ, s θ) :=
    (hasFDerivAt_angle_radial q p (θ, s θ) hspos).2
  exact ⟨d.re + d.im ^ 2 / d.re, BoundaryAngle.angle_speed_pos hpos,
    BoundaryAngle.hasDerivAt_angle_on_level hs hpos hF hY hlevel⟩
end Krzyz.BoundaryLift
end Replay_BoundaryLift
noncomputable section Replay_BoundaryGraph
open Filter Set ContinuousLinearMap
open scoped ContDiff Topology
namespace Krzyz.BoundaryLift
theorem contDiffAt_radial {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι)
    (v : ℝ × ℝ) (hv : 0 < v.2) : ContDiffAt ℝ 1 (radial q p) v := by
  let coord : (ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  let upper : Set ℂ := {w | 0 < w.im}
  have hopen : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im
  have hdiff : DifferentiableOn ℂ (lift q p) upper := by
    intro w hw
    exact (differentiableAt_lift q p hw).differentiableWithinAt
  have hmem : coord v ∈ upper := by
    change 0 < (Complex.equivRealProdCLM.symm v).im
    rw [Complex.equivRealProdCLM_symm_apply]
    simpa using hv
  have hcomplex : ContDiffAt ℂ 1 (lift q p) (coord v) :=
    (hdiff.analyticAt (hopen.mem_nhds hmem)).contDiffAt
  have hreal : ContDiffAt ℝ 1 (lift q p) (coord v) := hcomplex.restrict_scalars ℝ
  exact Complex.imCLM.contDiff.contDiffAt.comp v (hreal.comp v coord.contDiff.contDiffAt)
theorem exists_local_level_graph {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    (θ : ℝ) {s : ℝ} (hs : 0 < s) (hval : 0 ≤ radial q p (θ, s)) :
    ∃ σ : ℝ → ℝ, σ θ = s ∧ DifferentiableAt ℝ σ θ ∧
      (∀ᶠ t in 𝓝 θ, 0 < σ t ∧ radial q p (t, σ t) = radial q p (θ, s)) := by
  let d := deriv (lift q p) (Complex.equivRealProdCLM.symm (θ, s))
  have hpos : 0 < d.re := re_deriv_lift_pos hq p hp θ hs hval
  have hF : HasFDerivAt (radial q p) (d.im • fst ℝ ℝ ℝ + d.re • snd ℝ ℝ ℝ) (θ, s) :=
    (hasFDerivAt_angle_radial q p (θ, s) hs).2
  have hvertical : (fderiv ℝ (radial q p) (θ, s)).comp (inr ℝ ℝ ℝ) =
      d.re • ContinuousLinearMap.id ℝ ℝ := by
    rw [hF.fderiv]
    apply DFunLike.ext
    intro x
    change d.im * 0 + d.re * x = d.re * x
    rw [mul_zero, zero_add]
  have hinv : ((fderiv ℝ (radial q p) (θ, s)).comp (inr ℝ ℝ ℝ)).IsInvertible := by
    rw [hvertical]
    refine IsInvertible.of_inverse (g := d.re⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · apply DFunLike.ext
      intro x
      change d.re * (d.re⁻¹ * x) = x
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    · apply DFunLike.ext
      intro x
      change d.re⁻¹ * (d.re * x) = x
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hcdf := contDiffAt_radial q p (θ, s) hs
  let σ := hcdf.implicitFunction one_ne_zero hinv
  have hσ : σ θ = s := hcdf.implicitFunction_apply_self one_ne_zero hinv
  have hdiff : DifferentiableAt ℝ σ θ :=
    (hcdf.contDiffAt_implicitFunction one_ne_zero hinv).differentiableAt_one
  have hnear : ∀ᶠ t in 𝓝 θ, radial q p (t, σ t) = radial q p (θ, s) :=
    hcdf.eventually_apply_implicitFunction one_ne_zero hinv
  have hσpos : 0 < σ θ := by rw [hσ]; exact hs
  have hnearpos : ∀ᶠ t in 𝓝 θ, 0 < σ t :=
    hdiff.continuousAt.tendsto.eventually (Ioi_mem_nhds hσpos)
  exact ⟨σ, hσ, hdiff, hnearpos.and hnear⟩
theorem existsUnique_pos_radial_level {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {k : ℝ} (hk : 0 < k) (θ : ℝ) : ∃! s : ℝ, 0 < s ∧ radial q p (θ, s) = k := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let cosine := fun j => BoundaryRadial.atomCosine (AtomMotion.site θ) (p.1 j)
  obtain ⟨s, ⟨hs, hval⟩, hunique⟩ :=
    BoundaryRadial.existsUnique_pos_level hq p.2 cosine
      (fun j => (BoundaryRadial.atomCosine_bounds (AtomMotion.norm_site θ) (p.1 j)).1)
      (fun j => (BoundaryRadial.atomCosine_bounds (AtomMotion.norm_site θ) (p.1 j)).2)
      (fun j => (hp j).le) ⟨i, hp i⟩ hk
  refine ⟨s, ⟨hs, (radial_eq_level q p θ hs).trans hval⟩, ?_⟩
  rintro t ⟨ht, hval'⟩
  exact hunique t ⟨ht, (radial_eq_level q p θ ht).symm.trans hval'⟩
def positiveRadius {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {k : ℝ} (hk : 0 < k) (θ : ℝ) : ℝ :=
  Classical.choose (existsUnique_pos_radial_level hq p hp hk θ).exists
theorem positiveRadius_spec {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {k : ℝ} (hk : 0 < k) (θ : ℝ) :
    0 < positiveRadius hq p hp hk θ ∧ radial q p (θ, positiveRadius hq p hp hk θ) = k :=
  Classical.choose_spec (existsUnique_pos_radial_level hq p hp hk θ).exists
theorem differentiableAt_positiveRadius {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {k : ℝ} (hk : 0 < k) (θ : ℝ) : DifferentiableAt ℝ (positiveRadius hq p hp hk) θ := by
  have hspec := positiveRadius_spec hq p hp hk θ
  have hnonneg : 0 ≤ radial q p (θ, positiveRadius hq p hp hk θ) := hk.le.trans hspec.2.ge
  obtain ⟨σ, _, hdiff, hnear⟩ := exists_local_level_graph hq p hp θ hspec.1 hnonneg
  have heq : positiveRadius hq p hp hk =ᶠ[𝓝 θ] σ := by
    filter_upwards [hnear] with t ht
    exact (existsUnique_pos_radial_level hq p hp hk t).unique (positiveRadius_spec hq p hp hk t)
      ⟨ht.1, ht.2.trans hspec.2⟩
  exact (hdiff.hasDerivAt.congr_of_eventuallyEq heq).differentiableAt
theorem deriv_angle_on_positiveLevel_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {k : ℝ} (hk : 0 < k) (θ : ℝ) :
    0 < deriv (fun t => angle q p (t, positiveRadius hq p hp hk t)) θ := by
  have hspec := positiveRadius_spec hq p hp hk θ
  have hnonneg : 0 ≤ radial q p (θ, positiveRadius hq p hp hk θ) := hk.le.trans hspec.2.ge
  have hlevel : ∀ᶠ t in 𝓝 θ, radial q p (t, positiveRadius hq p hp hk t) =
      radial q p (θ, positiveRadius hq p hp hk θ) :=
    Eventually.of_forall fun t => (positiveRadius_spec hq p hp hk t).2.trans hspec.2.symm
  obtain ⟨speed, hpos, hderiv⟩ := exists_pos_angle_speed hq p hp
    (differentiableAt_positiveRadius hq p hp hk θ).hasDerivAt hspec.1 hnonneg hlevel
  rw [hderiv.deriv]
  exact hpos
theorem strictMono_angle_on_positiveLevel {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {k : ℝ} (hk : 0 < k) : StrictMono (fun θ => angle q p (θ, positiveRadius hq p hp hk θ)) :=
  strictMono_of_deriv_pos (deriv_angle_on_positiveLevel_pos hq p hp hk)
theorem continuous_angle_on_positiveLevel {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {k : ℝ} (hk : 0 < k) : Continuous (fun θ => angle q p (θ, positiveRadius hq p hp hk θ)) :=
  continuous_iff_continuousAt.mpr fun θ =>
    (differentiableAt_of_deriv_ne_zero (deriv_angle_on_positiveLevel_pos hq p hp hk θ).ne').continuousAt
theorem periodic_positiveRadius {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {k : ℝ} (hk : 0 < k) : Function.Periodic (positiveRadius hq p hp hk) (2 * Real.pi) := by
  intro θ
  have hspec := positiveRadius_spec hq p hp hk θ
  have hshift := (angle_radial_add_two_pi q p θ (positiveRadius hq p hp hk θ)).2
  exact (existsUnique_pos_radial_level hq p hp hk (θ + 2 * Real.pi)).unique
    (positiveRadius_spec hq p hp hk (θ + 2 * Real.pi))
    ⟨hspec.1, hshift.trans hspec.2⟩
theorem angle_on_positiveLevel_add_two_pi {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {k : ℝ} (hk : 0 < k) (θ : ℝ) :
    angle q p (θ + 2 * Real.pi, positiveRadius hq p hp hk (θ + 2 * Real.pi)) =
      angle q p (θ, positiveRadius hq p hp hk θ) + 2 * Real.pi := by
  rw [periodic_positiveRadius hq p hp hk θ]
  exact (angle_radial_add_two_pi q p θ (positiveRadius hq p hp hk θ)).1
end Krzyz.BoundaryLift
end Replay_BoundaryGraph
noncomputable section Replay_BoundaryClosed
open Filter Set
open scoped BigOperators Topology
namespace Krzyz.BoundaryClosed
open BoundaryLift
variable {ι : Type*} [Fintype ι] {q : ℝ}
theorem radial_lt_of_nonneg [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    (θ : ℝ) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) (hval : 0 ≤ radial q p (θ, s)) :
    radial q p (θ, s) < radial q p (θ, t) := by
  let cosine := fun i => BoundaryRadial.atomCosine (AtomMotion.site θ) (p.1 i)
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [radial_eq_level q p θ hs] at hval
  rw [radial_eq_level q p θ hs, radial_eq_level q p θ (hs.trans hst)]
  exact BoundaryRadial.level_lt_of_nonneg hq p.2 cosine
    (fun j => (BoundaryRadial.atomCosine_bounds (AtomMotion.norm_site θ) (p.1 j)).1)
    (fun j => (BoundaryRadial.atomCosine_bounds (AtomMotion.norm_site θ) (p.1 j)).2)
    (fun j => (hp j).le) ⟨i, hp i⟩ hs hst hval
theorem same_pos_radial_zero [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    (θ : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hszero : radial q p (θ, s) = 0) (htzero : radial q p (θ, t) = 0) : s = t := by
  rcases lt_trichotomy s t with hst | heq | hts
  · have h := radial_lt_of_nonneg hq p hp θ hs hst hszero.ge
    rw [hszero, htzero] at h
    exact (lt_irrefl 0 h).elim
  · exact heq
  · have h := radial_lt_of_nonneg hq p hp θ ht hts htzero.ge
    rw [hszero, htzero] at h
    exact (lt_irrefl 0 h).elim
theorem exists_pos_radial_zero_of_neg [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    (θ : ℝ) {s : ℝ} (hs : 0 < s)
    (hneg : radial q p (θ, s) < 0) :
    ∃ t : ℝ, 0 < t ∧ radial q p (θ, t) = 0 := by
  let t := positiveRadius hq p hp zero_lt_one θ
  have ht : 0 < t ∧ radial q p (θ, t) = 1 := positiveRadius_spec hq p hp zero_lt_one θ
  have hnonneg : 0 ≤ radial q p (θ, t) := by rw [ht.2]; exact zero_le_one
  have hst : s ≤ t := by
    by_contra! hts
    have h := radial_lt_of_nonneg hq p hp θ ht.1 hts hnonneg
    exact (not_lt_of_ge hnonneg) (h.trans hneg)
  have hcont : ContinuousOn (fun r => radial q p (θ, r)) (Icc s t) := by
    intro r hr
    have hpair : ContinuousAt (fun u : ℝ => (θ, u)) r :=
      continuousAt_const.prodMk continuousAt_id
    exact ((contDiffAt_radial q p (θ, r) (hs.trans_le hr.1)).continuousAt.comp hpair).continuousWithinAt
  obtain ⟨r, hr, hzero⟩ := intermediate_value_Icc hst hcont ⟨hneg.le, hnonneg⟩
  exact ⟨r, hs.trans_le hr.1, hzero⟩
def zeroRadius (q : ℝ) (p : AtomMotion.Shape ι) (θ : ℝ) : ℝ := by
  classical
  exact if h : ∃ s : ℝ, 0 < s ∧ radial q p (θ, s) = 0 then Classical.choose h else 0
theorem zeroRadius_cases (q : ℝ) (p : AtomMotion.Shape ι) (θ : ℝ) :
    (zeroRadius q p θ = 0 ∧ ∀ s : ℝ, 0 < s → radial q p (θ, s) ≠ 0) ∨
    (0 < zeroRadius q p θ ∧ radial q p (θ, zeroRadius q p θ) = 0) := by
  classical
  by_cases h : ∃ s : ℝ, 0 < s ∧ radial q p (θ, s) = 0
  · simp only [zeroRadius, dif_pos h]
    exact Or.inr (Classical.choose_spec h)
  · simp only [zeroRadius, dif_neg h]
    exact Or.inl ⟨trivial, fun s hs hv => h ⟨s, hs, hv⟩⟩
theorem zeroRadius_nonneg (q : ℝ) (p : AtomMotion.Shape ι) (θ : ℝ) :
    0 ≤ zeroRadius q p θ := by
  rcases zeroRadius_cases q p θ with ⟨hzero, _⟩ | ⟨hpos, _⟩
  · rw [hzero]
  · exact hpos.le
theorem radial_zero_iff_eq_zeroRadius [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    radial q p (θ, s) = 0 ↔ s = zeroRadius q p θ := by
  rcases zeroRadius_cases q p θ with ⟨hzero, hnoroot⟩ | ⟨hpos, hroot⟩
  · rw [hzero]
    exact ⟨fun h => (hnoroot s hs h).elim, fun h => (hs.ne' h).elim⟩
  · refine ⟨fun h => same_pos_radial_zero hq p hp θ hs hpos h hroot, ?_⟩
    intro h
    rw [h]
    exact hroot
theorem radial_pos_iff_zeroRadius_lt [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < radial q p (θ, s) ↔ zeroRadius q p θ < s := by
  rcases zeroRadius_cases q p θ with ⟨hzero, hnoroot⟩ | ⟨hpos, hroot⟩
  · rw [hzero]
    refine ⟨fun _ => hs, fun _ => ?_⟩
    by_contra! h
    rcases h.eq_or_lt with heq | hlt
    · exact hnoroot s hs heq
    · obtain ⟨r, hr, hroot⟩ := exists_pos_radial_zero_of_neg hq p hp θ hs hlt
      exact hnoroot r hr hroot
  · constructor
    · intro hpos'
      by_contra! h
      rcases h.eq_or_lt with heq | hlt
      · rw [heq, hroot] at hpos'
        exact lt_irrefl 0 hpos'
      · have h := radial_lt_of_nonneg hq p hp θ hs hlt hpos'.le
        rw [hroot] at h
        exact (not_lt_of_ge hpos'.le) h
    · intro h
      have hlt := radial_lt_of_nonneg hq p hp θ hpos h hroot.ge
      rwa [hroot] at hlt
theorem radial_neg_iff_lt_zeroRadius [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    radial q p (θ, s) < 0 ↔ s < zeroRadius q p θ := by
  have hzero := radial_zero_iff_eq_zeroRadius hq p hp θ hs
  have hpos := radial_pos_iff_zeroRadius_lt hq p hp θ hs
  constructor
  · intro hn
    by_contra! h
    rcases h.eq_or_lt with heq | hlt
    · exact hn.ne (hzero.mpr heq.symm)
    · exact (not_lt_of_ge (hpos.mpr hlt).le) hn
  · intro hlt
    by_contra! h
    rcases h.eq_or_lt with heq | hgt
    · exact hlt.ne (hzero.mp heq.symm)
    · exact (not_lt_of_ge (hpos.mp hgt).le) hlt
theorem zeroRadius_pos_at_atom [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    (θ : ℝ) (i : ι) (hsite : AtomMotion.site θ = AtomMotion.site (p.1 i)) :
    0 < zeroRadius q p θ := by
  let cosine := fun j => BoundaryRadial.atomCosine (AtomMotion.site θ) (p.1 j)
  have hci : cosine i = 1 := by
    dsimp only [cosine, BoundaryRadial.atomCosine]
    rw [hsite, Complex.mul_conj, Complex.normSq_eq_norm_sq, AtomMotion.norm_site, one_pow,
      Complex.ofReal_re]
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_cosh.continuousAt (x := (0 : ℝ))) (p.2 i / q) (div_pos (hp i) hq)
  let s := δ / 2
  have hs : 0 < s := half_pos hδ
  have hsclose : dist s (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]
    exact half_lt_self hδ
  have hsmall := hclose hsclose
  rw [Real.dist_eq, Real.cosh_zero, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh s))] at hsmall
  have hcosh : 1 < Real.cosh s := Real.one_lt_cosh.mpr hs.ne'
  have hden : 0 < Real.cosh s - 1 := sub_pos.mpr hcosh
  have hlarge : q < p.2 i * BoundaryRadial.kernel (cosine i) s := by
    rw [hci, BoundaryRadial.kernel, ← mul_div_assoc]
    apply (lt_div_iff₀ (mul_pos hs hden)).mpr
    have hmul : q * (Real.cosh s - 1) < p.2 i := by
      simpa only [mul_comm] using (lt_div_iff₀ hq).mp hsmall
    calc
      q * (s * (Real.cosh s - 1)) = (q * (Real.cosh s - 1)) * s := by ring
      _ < p.2 i * s := mul_lt_mul_of_pos_right hmul hs
      _ < p.2 i * Real.sinh s := mul_lt_mul_of_pos_left (Real.self_lt_sinh_iff.mpr hs) (hp i)
  have hn (j : ι) : 0 ≤ p.2 j * BoundaryRadial.kernel (cosine j) s := by
    have hcos : cosine j < Real.cosh s :=
      (BoundaryRadial.atomCosine_bounds (AtomMotion.norm_site θ) (p.1 j)).2.trans_lt hcosh
    exact mul_nonneg (hp j).le (div_nonneg (Real.sinh_pos_iff.mpr hs).le
      (mul_pos hs (sub_pos.mpr hcos)).le)
  have hsum : q < ∑ j, p.2 j * BoundaryRadial.kernel (cosine j) s :=
    hlarge.trans_le (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i))
  have hnegative : radial q p (θ, s) < 0 := by
    rw [radial_eq_level q p θ hs, BoundaryRadial.level]
    exact mul_neg_of_pos_of_neg hs (sub_neg.mpr
      ((lt_div_iff₀ hq).mpr (by simpa only [one_mul] using hsum)))
  exact hs.trans ((radial_neg_iff_lt_zeroRadius hq p hp θ hs).mp hnegative)
theorem zeroRadius_pos_iff_away_from_atoms [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ)
    (haway : ∀ i, AtomMotion.site θ ≠ AtomMotion.site (p.1 i)) :
    0 < zeroRadius q p θ ↔
      q < ∑ i, 2 * p.2 i / ‖AtomMotion.site (p.1 i) - AtomMotion.site θ‖ ^ 2 := by
  rw [← BoundaryRadial.exists_pos_norm_one_iff_away_from_atoms
    (AtomMotion.norm_site θ) hq p hp haway]
  constructor
  · intro hpos
    refine ⟨zeroRadius q p θ, hpos, ?_⟩
    have hzero := (radial_zero_iff_eq_zeroRadius hq p hp θ hpos).mpr rfl
    rw [radial_eq_level q p θ hpos] at hzero
    rw [BoundaryRadial.norm_diskMap_along_ray (AtomMotion.norm_site θ) q p hpos,
      hzero, neg_zero, Real.exp_zero]
  · rintro ⟨s, hs, hnorm⟩
    rw [BoundaryRadial.norm_diskMap_along_ray (AtomMotion.norm_site θ) q p hs, ← Real.exp_zero] at hnorm
    have hzero : radial q p (θ, s) = 0 := by
      rw [radial_eq_level q p θ hs]
      exact neg_eq_zero.mp (Real.exp_injective hnorm)
    have heq := (radial_zero_iff_eq_zeroRadius hq p hp θ hs).mp hzero
    rwa [← heq]
theorem continuousAt_radial_angle (p : AtomMotion.Shape ι) (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    ContinuousAt (fun t => radial q p (t, s)) θ := by
  have hpair : ContinuousAt (fun t : ℝ => (t, s)) θ := continuousAt_id.prodMk continuousAt_const
  exact ContinuousAt.comp_of_eq (f := fun t : ℝ => (t, s)) (g := radial q p)
    (contDiffAt_radial q p (θ, s) hs).continuousAt hpair rfl
theorem continuous_zeroRadius [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    Continuous (zeroRadius q p) := by
  refine continuous_iff_continuousAt.mpr fun θ => Metric.continuousAt_iff'.mpr ?_
  intro ε hε
  let upper := zeroRadius q p θ + ε / 2
  let lower := zeroRadius q p θ - ε / 2
  have hupper : 0 < upper := by dsimp only [upper]; linarith [zeroRadius_nonneg q p θ]
  have hsign : 0 < radial q p (θ, upper) :=
    (radial_pos_iff_zeroRadius_lt hq p hp θ hupper).mpr (by dsimp only [upper]; linarith)
  have hevent_upper : ∀ᶠ t in 𝓝 θ, zeroRadius q p t < upper :=
    ((continuousAt_radial_angle (q := q) p θ hupper).tendsto.eventually
      (Ioi_mem_nhds hsign)).mono fun t h => (radial_pos_iff_zeroRadius_lt hq p hp t hupper).mp h
  have hevent_lower : ∀ᶠ t in 𝓝 θ, zeroRadius q p θ - ε < zeroRadius q p t := by
    by_cases hlower : 0 < lower
    · have hsign' : radial q p (θ, lower) < 0 :=
        (radial_neg_iff_lt_zeroRadius hq p hp θ hlower).mpr (by dsimp only [lower]; linarith)
      filter_upwards [(continuousAt_radial_angle (q := q) p θ hlower).tendsto.eventually
        (Iio_mem_nhds hsign')] with t ht
      have h := (radial_neg_iff_lt_zeroRadius hq p hp t hlower).mp ht
      dsimp only [lower] at h
      linarith
    · refine Eventually.of_forall fun t => ?_
      dsimp only [lower] at hlower
      linarith [zeroRadius_nonneg q p t]
  filter_upwards [hevent_upper, hevent_lower] with t htup htlo
  rw [Real.dist_eq, abs_lt]
  dsimp only [upper] at htup
  exact ⟨by linarith, by linarith⟩
theorem positiveRadius_lt_of_lt_radial [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ) {s k : ℝ}
    (hs : 0 < s) (hk : 0 < k) (hks : k < radial q p (θ, s)) :
    positiveRadius hq p hp hk θ < s := by
  have hspec := positiveRadius_spec hq p hp hk θ
  by_contra! h
  rcases h.eq_or_lt with heq | hlt
  · rw [← heq] at hspec
    exact hks.ne hspec.2.symm
  · have hmono := radial_lt_of_nonneg hq p hp θ hs hlt (hk.trans hks).le
    rw [hspec.2] at hmono
    exact (not_lt_of_ge hks.le) hmono
theorem eventually_posLevel_near_zeroRadius [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ t in 𝓝 θ, ∀ {k : ℝ} (hk : 0 < k), k < η →
      |positiveRadius hq p hp hk t - zeroRadius q p θ| < ε := by
  let upper := zeroRadius q p θ + ε / 2
  have hupper : 0 < upper := by dsimp only [upper]; linarith [zeroRadius_nonneg q p θ]
  have hsign : 0 < radial q p (θ, upper) :=
    (radial_pos_iff_zeroRadius_lt hq p hp θ hupper).mpr (by dsimp only [upper]; linarith)
  let η := radial q p (θ, upper) / 2
  have heta : 0 < η := half_pos hsign
  have heta_lt : η < radial q p (θ, upper) := half_lt_self hsign
  have hnear_upper : ∀ᶠ t in 𝓝 θ, η < radial q p (t, upper) :=
    (continuousAt_radial_angle (q := q) p θ hupper).tendsto.eventually (Ioi_mem_nhds heta_lt)
  have hnear_lower :
      ∀ᶠ t in 𝓝 θ, zeroRadius q p θ - ε < zeroRadius q p t := by
    have hcont : ContinuousAt (zeroRadius q p) θ := (continuous_zeroRadius hq p hp).continuousAt
    exact hcont.tendsto.eventually (Ioi_mem_nhds (by linarith : zeroRadius q p θ - ε < zeroRadius q p θ))
  refine ⟨η, heta, ?_⟩
  filter_upwards [hnear_upper, hnear_lower] with t htup htlo
  intro k hk hketa
  have hspec := positiveRadius_spec hq p hp hk t
  have hsource := (radial_pos_iff_zeroRadius_lt hq p hp t hspec.1).mp (by rwa [hspec.2])
  have htarget := positiveRadius_lt_of_lt_radial hq p hp t hupper hk (hketa.trans htup)
  rw [abs_lt]
  dsimp only [upper] at htarget
  exact ⟨by linarith, by linarith⟩
theorem tendsto_positiveRadius [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {α : Type*} {l : Filter α} (θ k : α → ℝ)
    (hk : ∀ i, 0 < k i) {θ₀ : ℝ} (hθ : Tendsto θ l (𝓝 θ₀))
    (hkzero : Tendsto k l (𝓝 0)) :
    Tendsto (fun i => positiveRadius hq p hp (hk i) (θ i)) l (𝓝 (zeroRadius q p θ₀)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η, heta, hnear⟩ := eventually_posLevel_near_zeroRadius hq p hp θ₀ hε
  filter_upwards [hθ.eventually hnear, hkzero.eventually (Iio_mem_nhds heta)] with i hi hilow
  rw [Real.dist_eq]
  exact hi (hk i) hilow
end Krzyz.BoundaryClosed
end Replay_BoundaryClosed
noncomputable section Replay_BoundaryInverse
open Filter Set
open scoped Topology
namespace Krzyz.BoundaryInverse
open BoundaryLift
theorem angle_int_shift {g : ℝ → ℝ} {T : ℝ}
    (hshift : ∀ x, g (x + T) = g x + T) (x : ℝ) (m : ℤ) :
    g (x + (m : ℝ) * T) = g x + (m : ℝ) * T := by
  have hperiod : Function.Periodic (fun t => g t - t) T := by
    intro t
    change g (t + T) - (t + T) = g t - t
    rw [hshift]
    ring
  have heq := hperiod.int_mul m x
  change g (x + (m : ℝ) * T) - (x + (m : ℝ) * T) = g x - x at heq
  linarith only [heq]
theorem angle_surjective {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg : Continuous g) (hshift : ∀ x, g (x + T) = g x + T) : Function.Surjective g := by
  intro y
  let m : ℤ := ⌊(y - g 0) / T⌋
  let a : ℝ := (m : ℝ) * T
  have hlo : (m : ℝ) ≤ (y - g 0) / T := Int.floor_le _
  have hhi : (y - g 0) / T < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have ha : g a = g 0 + a := by
    simpa only [zero_add] using angle_int_shift hshift 0 m
  have hb : g (a + T) = g 0 + a + T := by rw [hshift, ha]
  have hlow : g a ≤ y := by
    have h := (le_div_iff₀ hT).mp hlo
    change a ≤ y - g 0 at h
    rw [ha]
    linarith only [h]
  have hhigh : y ≤ g (a + T) := by
    have h : y - g 0 < a + T := by
      simpa only [add_mul, one_mul] using (div_lt_iff₀ hT).mp hhi
    rw [hb]
    linarith only [h]
  have hab : a ≤ a + T := by linarith only [hT]
  obtain ⟨x, _, heq⟩ := intermediate_value_Icc hab hg.continuousOn ⟨hlow, hhigh⟩
  exact ⟨x, heq⟩
theorem periodic_site : Function.Periodic AtomMotion.site (2 * Real.pi) := by
  intro θ
  unfold AtomMotion.site
  rw [Complex.ofReal_add, add_mul]
  have hperiod : (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    rfl
  rw [hperiod]
  exact Complex.exp_periodic ((θ : ℂ) * Complex.I)
theorem source_angle_eq_mod_period {g : ℝ → ℝ} (hmono : StrictMono g)
    (hshift : ∀ x, g (x + 2 * Real.pi) = g x + 2 * Real.pi)
    {a b : ℝ} (h : AtomMotion.site (g a) = AtomMotion.site (g b)) :
    ∃ m : ℤ, a = b + (m : ℝ) * (2 * Real.pi) := by
  unfold AtomMotion.site at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hcast : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hcast, ← add_mul, ← Complex.ofReal_add] at hm
  have hangle : g a = g b + (m : ℝ) * (2 * Real.pi) := by
    simpa only [Complex.mul_I_im, Complex.ofReal_re] using congrArg Complex.im hm
  refine ⟨m, hmono.injective ?_⟩
  rw [angle_int_shift hshift b m]
  exact hangle
theorem diskMap_point_eq_point {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι)
    (θ s : ℝ) :
    BoundaryRadial.diskMap q p (BoundaryRadial.point (AtomMotion.site θ) s) =
      BoundaryRadial.point (AtomMotion.site (angle q p (θ, s))) (radial q p (θ, s)) := by
  have hcoord : Complex.equivRealProdCLM.symm (angle q p (θ, s), radial q p (θ, s)) =
      lift q p (Complex.equivRealProdCLM.symm (θ, s)) := by
    rw [Complex.equivRealProdCLM_symm_apply]
    exact Complex.re_add_im _
  rw [← exp_I_mul_coordinate θ s, ← exp_I_mul_lift q p, ← hcoord, exp_I_mul_coordinate]
def levelDomain {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι) (k : ℝ) : Set ℂ :=
  {z | ‖z‖ < 1 ∧ ‖BoundaryRadial.diskMap q p z‖ = Real.exp (-k)}
def levelCircle (k : ℝ) : Set ℂ := {z | ‖z‖ = Real.exp (-k)}
def levelPoint {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {k : ℝ} (hk : 0 < k) (θ : ℝ) : ℂ :=
  BoundaryRadial.point (AtomMotion.site θ) (positiveRadius hq p hp hk θ)
theorem diskMap_levelPoint {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {k : ℝ} (hk : 0 < k) (θ : ℝ) :
    BoundaryRadial.diskMap q p (levelPoint hq p hp hk θ) =
      BoundaryRadial.point (AtomMotion.site (angle q p (θ, positiveRadius hq p hp hk θ))) k := by
  rw [levelPoint, diskMap_point_eq_point, (positiveRadius_spec hq p hp hk θ).2]
theorem levelPoint_mem {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {k : ℝ} (hk : 0 < k) (θ : ℝ) : levelPoint hq p hp hk θ ∈ levelDomain q p k := by
  constructor
  · rw [levelPoint, BoundaryRadial.norm_point (AtomMotion.norm_site θ), Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (positiveRadius_spec hq p hp hk θ).1
  · rw [diskMap_levelPoint, BoundaryRadial.norm_point (AtomMotion.norm_site _)]
theorem levelPoint_arg_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : z ∈ levelDomain q p k) :
    levelPoint hq p hp hk z.arg = z := by
  have hne : z ≠ 0 := by
    intro h
    have hm := hz.2
    rw [h, BoundaryRadial.diskMap, zero_mul, norm_zero] at hm
    exact (Real.exp_pos (-k)).ne' hm.symm
  let s := -Real.log ‖z‖
  have hs : 0 < s := neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hne) hz.1)
  have hpolar : BoundaryRadial.point (AtomMotion.site z.arg) s = z := by
    unfold BoundaryRadial.point AtomMotion.site s
    rw [neg_neg, Real.exp_log (norm_pos_iff.mpr hne)]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hmod : ‖BoundaryRadial.diskMap q p (BoundaryRadial.point (AtomMotion.site z.arg) s)‖ =
      Real.exp (-k) := by rw [hpolar]; exact hz.2
  have hvalue : radial q p (z.arg, s) = k := by
    rw [diskMap_point_eq_point, BoundaryRadial.norm_point (AtomMotion.norm_site _)] at hmod
    exact neg_inj.mp (Real.exp_injective hmod)
  have hradius : positiveRadius hq p hp hk z.arg = s :=
    (existsUnique_pos_radial_level hq p hp hk z.arg).unique
      (positiveRadius_spec hq p hp hk z.arg) ⟨hs, hvalue⟩
  rw [levelPoint, hradius, hpolar]
theorem bijOn_diskMap_positiveLevel {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {k : ℝ} (hk : 0 < k) : Set.BijOn (BoundaryRadial.diskMap q p)
      (levelDomain q p k) (levelCircle k) := by
  let g := fun θ => angle q p (θ, positiveRadius hq p hp hk θ)
  have hshift : ∀ θ, g (θ + 2 * Real.pi) = g θ + 2 * Real.pi :=
    angle_on_positiveLevel_add_two_pi hq p hp hk
  refine ⟨fun _ hz => hz.2, ?_, ?_⟩
  · intro a ha b hb hab
    have hapolar := levelPoint_arg_eq hq p hp hk ha
    have hbpolar := levelPoint_arg_eq hq p hp hk hb
    have him : BoundaryRadial.point (AtomMotion.site (g a.arg)) k =
        BoundaryRadial.point (AtomMotion.site (g b.arg)) k := by
      calc
        _ = BoundaryRadial.diskMap q p (levelPoint hq p hp hk a.arg) :=
          (diskMap_levelPoint hq p hp hk a.arg).symm
        _ = BoundaryRadial.diskMap q p (levelPoint hq p hp hk b.arg) := by
          rw [hapolar, hbpolar]
          exact hab
        _ = _ := diskMap_levelPoint hq p hp hk b.arg
    unfold BoundaryRadial.point at him
    have hsite : AtomMotion.site (g a.arg) = AtomMotion.site (g b.arg) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-k)).ne') him
    obtain ⟨m, hm⟩ :=
      source_angle_eq_mod_period (strictMono_angle_on_positiveLevel hq p hp hk) hshift hsite
    rw [← hapolar, ← hbpolar, hm]
    simp only [levelPoint]
    rw [(periodic_site.int_mul m) b.arg, ((periodic_positiveRadius hq p hp hk).int_mul m) b.arg]
  · intro z hz
    have hsurj : Function.Surjective g := angle_surjective (mul_pos two_pos Real.pi_pos)
      (continuous_angle_on_positiveLevel hq p hp hk) hshift
    obtain ⟨θ, hθ⟩ := hsurj z.arg
    refine ⟨levelPoint hq p hp hk θ, levelPoint_mem hq p hp hk θ, ?_⟩
    rw [diskMap_levelPoint]
    change BoundaryRadial.point (AtomMotion.site (g θ)) k = z
    rw [hθ]
    unfold BoundaryRadial.point AtomMotion.site
    rw [← (show ‖z‖ = Real.exp (-k) from hz)]
    exact Complex.norm_mul_exp_arg_mul_I z
def domain {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι) : Set ℂ :=
  {z | z ∈ disk ∧ BoundaryRadial.diskMap q p z ∈ disk}
theorem diskMap_eq_zero_iff {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι)
    (z : ℂ) : BoundaryRadial.diskMap q p z = 0 ↔ z = 0 := by
  rw [BoundaryRadial.diskMap, mul_eq_zero]
  simp only [Complex.exp_ne_zero, or_false]
theorem bijOn_diskMap {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    Set.BijOn (BoundaryRadial.diskMap q p) (domain q p) disk := by
  refine ⟨fun _ hz => hz.2, ?_, ?_⟩
  · intro a ha b hb hab
    by_cases hzero : BoundaryRadial.diskMap q p a = 0
    · exact ((diskMap_eq_zero_iff q p a).mp hzero).trans
        ((diskMap_eq_zero_iff q p b).mp (hab.symm.trans hzero)).symm
    · let k := -Real.log ‖BoundaryRadial.diskMap q p a‖
      have hk : 0 < k := neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hzero) (mem_disk.mp ha.2))
      have hm : Real.exp (-k) = ‖BoundaryRadial.diskMap q p a‖ := by
        unfold k
        rw [neg_neg, Real.exp_log (norm_pos_iff.mpr hzero)]
      refine (bijOn_diskMap_positiveLevel hq p hp hk).injOn
        ⟨mem_disk.mp ha.1, hm.symm⟩ ⟨mem_disk.mp hb.1, ?_⟩ hab
      exact (congrArg norm hab).symm.trans hm.symm
  · intro z hz
    by_cases hzero : z = 0
    · have hJ0 := (diskMap_eq_zero_iff q p 0).mpr rfl
      have hmem : BoundaryRadial.diskMap q p 0 ∈ disk := by rw [hJ0]; exact zero_mem_disk
      exact ⟨0, ⟨zero_mem_disk, hmem⟩, hJ0.trans hzero.symm⟩
    · let k := -Real.log ‖z‖
      have hk : 0 < k := neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hzero) (mem_disk.mp hz))
      have hm : Real.exp (-k) = ‖z‖ := by
        unfold k
        rw [neg_neg, Real.exp_log (norm_pos_iff.mpr hzero)]
      obtain ⟨w, hw, hEq⟩ := (bijOn_diskMap_positiveLevel hq p hp hk).surjOn
        (show z ∈ levelCircle k from hm.symm)
      have hmem : BoundaryRadial.diskMap q p w ∈ disk := by rw [hEq]; exact hz
      exact ⟨w, ⟨mem_disk.mpr hw.1, hmem⟩, hEq⟩
theorem differentiableAt_diskMap_factor {ι : Type*} [Fintype ι]
    (q : ℝ) (p : AtomMotion.Shape ι) {z : ℂ} (hz : z ∈ disk) :
    DifferentiableAt ℂ (fun w => Complex.exp (AtomMotion.exponent p w / (q : ℂ))) z := by
  have hH : DifferentiableAt ℂ (AtomMotion.exponent p) z := by
    unfold AtomMotion.exponent
    apply DifferentiableAt.fun_sum
    intro i _
    have hden : AtomMotion.site (p.1 i) - z ≠ 0 := by
      intro h
      have hnorm := mem_disk.mp hz
      rw [← sub_eq_zero.mp h, AtomMotion.norm_site] at hnorm
      exact lt_irrefl 1 hnorm
    unfold AtomMotion.kernel
    exact (differentiableAt_const _).mul
      (((differentiableAt_const _).add differentiableAt_id).div
        ((differentiableAt_const _).sub differentiableAt_id) hden)
  exact (hH.div_const (q : ℂ)).cexp
theorem differentiableAt_diskMap {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι)
    {z : ℂ} (hz : z ∈ disk) : DifferentiableAt ℂ (BoundaryRadial.diskMap q p) z := by
  change DifferentiableAt ℂ (fun w => w * Complex.exp (AtomMotion.exponent p w / (q : ℂ))) z
  exact differentiableAt_id.mul (differentiableAt_diskMap_factor q p hz)
theorem deriv_diskMap_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {w : ℂ} (hw : w ∈ domain q p) : deriv (BoundaryRadial.diskMap q p) w ≠ 0 := by
  by_cases hwzero : w = 0
  · subst w
    have hfactor := (differentiableAt_diskMap_factor q p zero_mem_disk).hasDerivAt
    have hprod : HasDerivAt (BoundaryRadial.diskMap q p)
        (Complex.exp (AtomMotion.exponent p 0 / (q : ℂ))) 0 := by
      change HasDerivAt (fun z : ℂ => z * Complex.exp (AtomMotion.exponent p z / (q : ℂ))) _ 0
      simpa only [one_mul, zero_mul, add_zero] using (hasDerivAt_id' (0 : ℂ)).fun_mul hfactor
    rw [hprod.deriv]
    exact Complex.exp_ne_zero _
  · let θ := w.arg
    let s := -Real.log ‖w‖
    let z := Complex.equivRealProdCLM.symm (θ, s)
    have hs : 0 < s := neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hwzero) (mem_disk.mp hw.1))
    have hz : 0 < z.im := by
      change 0 < (Complex.equivRealProdCLM.symm (θ, s)).im
      rw [Complex.equivRealProdCLM_symm_apply]
      simpa using hs
    have hpolar : Complex.exp (Complex.I * z) = w := by
      change Complex.exp (Complex.I * Complex.equivRealProdCLM.symm (θ, s)) = w
      rw [exp_I_mul_coordinate]
      unfold BoundaryRadial.point AtomMotion.site θ s
      rw [neg_neg, Real.exp_log (norm_pos_iff.mpr hwzero)]
      exact Complex.norm_mul_exp_arg_mul_I w
    have hnorm : ‖BoundaryRadial.diskMap q p w‖ = Real.exp (-radial q p (θ, s)) := by
      rw [← hpolar, ← exp_I_mul_lift q p z, Complex.norm_exp, Complex.I_mul_re, radial]
    have hrad : 0 ≤ radial q p (θ, s) := by
      have himage := mem_disk.mp hw.2
      rw [hnorm, Real.exp_lt_one_iff] at himage
      exact (neg_lt_zero.mp himage).le
    let d := deriv (lift q p) z
    have hdpos : 0 < d.re := re_deriv_lift_pos hq p hp θ hs hrad
    have hdne : d ≠ 0 := by
      intro h
      have heq : d.re = 0 := by rw [h, Complex.zero_re]
      exact hdpos.ne' heq
    intro hzero
    have houter : HasDerivAt (BoundaryRadial.diskMap q p) 0 (Complex.exp (Complex.I * z)) := by
      rw [hpolar]
      have hJ := (differentiableAt_diskMap q p hw.1).hasDerivAt
      rwa [hzero] at hJ
    have hinner : HasDerivAt (fun v : ℂ => Complex.exp (Complex.I * v))
        (Complex.exp (Complex.I * z) * Complex.I) z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul Complex.I).cexp
    have hzeroComp : HasDerivAt (fun v : ℂ => BoundaryRadial.diskMap q p (Complex.exp (Complex.I * v)))
        0 z := by
      simpa only [Function.comp_def, zero_mul] using houter.comp z hinner
    have hzeroLift : HasDerivAt (fun v : ℂ => Complex.exp (Complex.I * lift q p v)) 0 z :=
      hzeroComp.congr_of_eventuallyEq (Eventually.of_forall (exp_I_mul_lift q p))
    have hderivLift : HasDerivAt (fun v : ℂ => Complex.exp (Complex.I * lift q p v))
        (Complex.exp (Complex.I * lift q p z) * (Complex.I * d)) z :=
      ((differentiableAt_lift q p hz).hasDerivAt.const_mul Complex.I).cexp
    exact (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero Complex.I_ne_zero hdne))
      (hderivLift.unique hzeroLift)
def diskInverse {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ disk then Classical.choose ((bijOn_diskMap hq p hp).surjOn hz) else 0
theorem diskInverse_spec {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {z : ℂ} (hz : z ∈ disk) :
    diskInverse hq p hp z ∈ domain q p ∧ BoundaryRadial.diskMap q p (diskInverse hq p hp z) = z := by
  classical
  unfold diskInverse
  rw [dif_pos hz]
  exact Classical.choose_spec ((bijOn_diskMap hq p hp).surjOn hz)
theorem diskInverse_diskMap {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {z : ℂ} (hz : z ∈ domain q p) : diskInverse hq p hp (BoundaryRadial.diskMap q p z) = z := by
  have hinv := diskInverse_spec hq p hp hz.2
  exact (bijOn_diskMap hq p hp).injOn hinv.1 hz hinv.2
theorem differentiableOn_diskInverse {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    DifferentiableOn ℂ (diskInverse hq p hp) disk := by
  intro z hz
  let w := diskInverse hq p hp z
  obtain ⟨hw, hwz⟩ := diskInverse_spec hq p hp hz
  have hD : IsOpen disk := Metric.isOpen_ball
  have hloc : ∀ᶠ u in 𝓝 w, u ∈ domain q p := by
    have hu : ∀ᶠ u in 𝓝 w, u ∈ disk := hD.mem_nhds hw.1
    have himage : ∀ᶠ u in 𝓝 w, BoundaryRadial.diskMap q p u ∈ disk :=
      (differentiableAt_diskMap q p hw.1).continuousAt.tendsto.eventually (hD.mem_nhds hw.2)
    exact hu.and himage
  have hleft : ∀ᶠ u in 𝓝 w, diskInverse hq p hp (BoundaryRadial.diskMap q p u) = u :=
    hloc.mono fun _ hu => diskInverse_diskMap hq p hp hu
  have hdiff : DifferentiableOn ℂ (BoundaryRadial.diskMap q p) disk :=
    fun _ hu => (differentiableAt_diskMap q p hu).differentiableWithinAt
  have hcdf : ContDiffAt ℂ 1 (BoundaryRadial.diskMap q p) w :=
    (hdiff.analyticAt (hD.mem_nhds hw.1)).contDiffAt
  have hstrict : HasStrictDerivAt (BoundaryRadial.diskMap q p) (deriv (BoundaryRadial.diskMap q p) w) w := by
    simpa only [fderiv_eq_smul_deriv, one_smul] using
      (hcdf.hasStrictFDerivAt one_ne_zero).hasStrictDerivAt
  have hinv : HasStrictDerivAt (diskInverse hq p hp) (deriv (BoundaryRadial.diskMap q p) w)⁻¹ z := by
    rw [← hwz]
    exact hstrict.to_local_left_inverse (deriv_diskMap_ne_zero hq p hp hw) hleft
  exact (HasStrictDerivAt.hasDerivAt hinv).differentiableAt.differentiableWithinAt
end Krzyz.BoundaryInverse
end Replay_BoundaryInverse
noncomputable section Replay_BoundaryClosedAngle
open Filter Set
open scoped Topology
namespace Krzyz.BoundaryClosed
open BoundaryLift
variable {ι : Type*} [Fintype ι] {q : ℝ}
def boundaryPoint (q : ℝ) (p : AtomMotion.Shape ι) (θ : ℝ) : ℂ :=
  BoundaryRadial.point (AtomMotion.site θ) (zeroRadius q p θ)
def boundaryAngle (q : ℝ) (p : AtomMotion.Shape ι) (θ : ℝ) : ℝ :=
  angle q p (θ, zeroRadius q p θ)
theorem boundaryPoint_ne_site [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    (θ : ℝ) (i : ι) : boundaryPoint q p θ ≠ AtomMotion.site (p.1 i) := by
  intro heq
  have hn := congrArg norm heq
  rw [boundaryPoint, BoundaryRadial.norm_point (AtomMotion.norm_site θ), AtomMotion.norm_site,
    ← Real.exp_zero] at hn
  have hz : zeroRadius q p θ = 0 := neg_eq_zero.mp (Real.exp_injective hn)
  have hsite : AtomMotion.site θ = AtomMotion.site (p.1 i) := by
    simpa only [boundaryPoint, hz, BoundaryRadial.point, neg_zero, Real.exp_zero,
      Complex.ofReal_one, one_mul] using heq
  exact (zeroRadius_pos_at_atom hq p hp θ i hsite).ne' hz
theorem analyticAt_lift_of_away_from_sites (q : ℝ) (p : AtomMotion.Shape ι)
    {z : ℂ} (haway : ∀ i, Complex.exp (Complex.I * z) ≠ AtomMotion.site (p.1 i)) :
    AnalyticAt ℂ (lift q p) z := by
  have hH : AnalyticAt ℂ (AtomMotion.exponent p) (Complex.exp (Complex.I * z)) := by
    unfold AtomMotion.exponent
    apply Finset.analyticAt_fun_sum
    intro i _
    unfold AtomMotion.kernel
    exact analyticAt_const.mul
      ((analyticAt_const.add analyticAt_id).div
        (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr (haway i).symm))
  have hexp : AnalyticAt ℂ (fun w : ℂ => Complex.exp (Complex.I * w)) z :=
    (analyticAt_const.mul analyticAt_id).cexp'
  have hcomp : AnalyticAt ℂ (fun w : ℂ => AtomMotion.exponent p (Complex.exp (Complex.I * w))) z :=
    AnalyticAt.comp (f := fun w : ℂ => Complex.exp (Complex.I * w))
      (g := AtomMotion.exponent p) hH hexp
  unfold lift
  exact analyticAt_id.sub (analyticAt_const.mul hcomp.div_const)
theorem analyticAt_lift_at_boundary [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ) :
    AnalyticAt ℂ (lift q p) (Complex.equivRealProdCLM.symm (θ, zeroRadius q p θ)) := by
  apply analyticAt_lift_of_away_from_sites
  intro i
  rw [exp_I_mul_coordinate, ← boundaryPoint]
  exact boundaryPoint_ne_site hq p hp θ i
theorem continuousAt_lift_coordinates_at_boundary [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ) :
    ContinuousAt (fun v : ℝ × ℝ => lift q p (Complex.equivRealProdCLM.symm v))
      (θ, zeroRadius q p θ) :=
  ContinuousAt.comp_of_eq (analyticAt_lift_at_boundary hq p hp θ).continuousAt
    Complex.equivRealProdCLM.symm.continuous.continuousAt rfl
def positiveLevels (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
theorem positiveLevels_pos (m : ℕ) : 0 < positiveLevels m := by
  unfold positiveLevels
  exact one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
theorem tendsto_positiveLevels : Tendsto positiveLevels atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
theorem tendsto_lift_from_positiveLevels [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ) :
    Tendsto (fun m => lift q p
      (Complex.equivRealProdCLM.symm (θ, positiveRadius hq p hp (positiveLevels_pos m) θ)))
      atTop (𝓝 (lift q p (Complex.equivRealProdCLM.symm (θ, zeroRadius q p θ)))) := by
  have hr := tendsto_positiveRadius hq p hp (fun _ : ℕ => θ) positiveLevels
    positiveLevels_pos tendsto_const_nhds tendsto_positiveLevels
  exact (continuousAt_lift_coordinates_at_boundary hq p hp θ).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds hr)
theorem radial_at_zeroRadius [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ) :
    radial q p (θ, zeroRadius q p θ) = 0 := by
  have hrad : Tendsto
      (fun m => radial q p (θ, positiveRadius hq p hp (positiveLevels_pos m) θ))
      atTop (𝓝 (radial q p (θ, zeroRadius q p θ))) :=
    Complex.continuous_im.continuousAt.tendsto.comp (tendsto_lift_from_positiveLevels hq p hp θ)
  have hlim : Tendsto positiveLevels atTop (𝓝 (radial q p (θ, zeroRadius q p θ))) := by
    refine hrad.congr fun m => ?_
    exact (positiveRadius_spec hq p hp (positiveLevels_pos m) θ).2
  exact tendsto_nhds_unique hlim tendsto_positiveLevels
theorem periodic_zeroRadius [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    Function.Periodic (zeroRadius q p) (2 * Real.pi) := by
  intro θ
  by_cases h : 0 < zeroRadius q p θ
  · have hval := radial_at_zeroRadius hq p hp θ
    have hshift := (angle_radial_add_two_pi q p θ (zeroRadius q p θ)).2
    exact ((radial_zero_iff_eq_zeroRadius hq p hp (θ + 2 * Real.pi) h).mp
      (hshift.trans hval)).symm
  · have hzero : zeroRadius q p θ = 0 :=
      le_antisymm (not_lt.mp h) (zeroRadius_nonneg q p θ)
    have hshiftzero : zeroRadius q p (θ + 2 * Real.pi) = 0 := by
      by_contra h'
      have hpos : 0 < zeroRadius q p (θ + 2 * Real.pi) :=
        lt_of_le_of_ne (zeroRadius_nonneg q p _) (Ne.symm h')
      have hval := radial_at_zeroRadius hq p hp (θ + 2 * Real.pi)
      have hshift := (angle_radial_add_two_pi q p θ (zeroRadius q p (θ + 2 * Real.pi))).2
      have hroot := (radial_zero_iff_eq_zeroRadius hq p hp θ hpos).mp (hshift.symm.trans hval)
      exact h' (hroot.trans hzero)
    exact hshiftzero.trans hzero.symm
theorem boundaryAngle_add_two_pi [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ) :
    boundaryAngle q p (θ + 2 * Real.pi) = boundaryAngle q p θ + 2 * Real.pi := by
  unfold boundaryAngle
  rw [periodic_zeroRadius hq p hp θ]
  exact (angle_radial_add_two_pi q p θ (zeroRadius q p θ)).1
theorem continuous_boundaryAngle [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    Continuous (boundaryAngle q p) := by
  refine continuous_iff_continuousAt.mpr fun θ => ?_
  have hpairs : ContinuousAt (fun t => (t, zeroRadius q p t)) θ :=
    continuousAt_id.prodMk (continuous_zeroRadius hq p hp).continuousAt
  have hcomp := ContinuousAt.comp_of_eq
    (continuousAt_lift_coordinates_at_boundary hq p hp θ) hpairs rfl
  have hreal : ContinuousAt Complex.re
      (lift q p (Complex.equivRealProdCLM.symm (θ, zeroRadius q p θ))) :=
    Complex.continuous_re.continuousAt
  exact ContinuousAt.comp_of_eq (g := Complex.re)
    (f := fun t : ℝ => lift q p (Complex.equivRealProdCLM.symm (t, zeroRadius q p t)))
    hreal hcomp rfl
theorem continuous_boundaryPoint [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    Continuous (boundaryPoint q p) := by
  have hsite : Continuous AtomMotion.site := by
    unfold AtomMotion.site
    exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hr : Continuous (fun t => (Real.exp (-zeroRadius q p t) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_zeroRadius hq p hp).neg)
  exact hr.mul hsite
theorem diskMap_boundaryPoint [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ) :
    BoundaryRadial.diskMap q p (boundaryPoint q p θ) = AtomMotion.site (boundaryAngle q p θ) := by
  rw [boundaryPoint, BoundaryInverse.diskMap_point_eq_point q p θ (zeroRadius q p θ),
    radial_at_zeroRadius hq p hp θ]
  simp only [BoundaryRadial.point, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, boundaryAngle]
theorem monotone_boundaryAngle [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    Monotone (boundaryAngle q p) := by
  intro a b hab
  have hlim (θ : ℝ) : Tendsto
      (fun m => angle q p (θ, positiveRadius hq p hp (positiveLevels_pos m) θ))
      atTop (𝓝 (boundaryAngle q p θ)) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_lift_from_positiveLevels hq p hp θ)
  exact le_of_tendsto_of_tendsto' (hlim a) (hlim b) fun m =>
    (strictMono_angle_on_positiveLevel hq p hp (positiveLevels_pos m)).monotone hab
theorem deriv_boundaryAngle_pos_at_inward_point [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    (θ : ℝ) (hpos : 0 < zeroRadius q p θ) : 0 < deriv (boundaryAngle q p) θ := by
  have hrad := radial_at_zeroRadius hq p hp θ
  obtain ⟨σ, _, hdiff, hnear⟩ := exists_local_level_graph hq p hp θ hpos hrad.ge
  have heq : zeroRadius q p =ᶠ[𝓝 θ] σ := by
    filter_upwards [hnear] with t ht
    exact ((radial_zero_iff_eq_zeroRadius hq p hp t ht.1).mp (ht.2.trans hrad)).symm
  have hderiv := hdiff.hasDerivAt.congr_of_eventuallyEq heq
  have hlevel : ∀ᶠ t in 𝓝 θ, radial q p (t, zeroRadius q p t) =
      radial q p (θ, zeroRadius q p θ) :=
    Eventually.of_forall fun t => (radial_at_zeroRadius hq p hp t).trans hrad.symm
  obtain ⟨speed, hspeed, hangle⟩ := exists_pos_angle_speed hq p hp hderiv hpos hrad.ge hlevel
  change 0 < deriv (fun t => angle q p (t, zeroRadius q p t)) θ
  rw [hangle.deriv]
  exact hspeed
theorem coordinate_real_axis (t : ℝ) :
    Complex.equivRealProdCLM.symm (t, 0) = (t : ℂ) := by
  rw [Complex.equivRealProdCLM_symm_apply]
  simp
theorem not_flat_on_source_circle [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {a b y : ℝ} (hab : a < b)
    (hzero : ∀ t ∈ Ioo a b, zeroRadius q p t = 0)
    (hflat : ∀ t ∈ Ioo a b, boundaryAngle q p t = y) : False := by
  obtain ⟨t, hat, htb⟩ := exists_between hab
  let c := (b - t) / 2
  have hc : 0 < c := half_pos (sub_pos.mpr htb)
  let seq := fun m : ℕ => t + c * positiveLevels m
  have hseq (m : ℕ) : seq m ∈ Ioo a b := by
    have hpos : 0 < c * positiveLevels m := mul_pos hc (positiveLevels_pos m)
    have hle : positiveLevels m ≤ 1 := by
      unfold positiveLevels
      have hden : 0 < (m : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
      exact (div_le_one₀ hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hmul : c * positiveLevels m ≤ c := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hc.le
    constructor
    · change a < t + c * positiveLevels m
      linarith only [hat, hpos]
    · change t + c * positiveLevels m < b
      have hmiddle : t + c < b := by
        dsimp only [c]
        linarith only [htb]
      exact (add_le_add_right hmul t).trans_lt hmiddle
  have htend : Tendsto seq atTop (𝓝 t) := by
    have hmul : Tendsto (fun m => c * positiveLevels m) atTop (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul tendsto_positiveLevels
    simpa only [seq, mul_zero, add_zero] using (tendsto_const_nhds (x := t)).add hmul
  have htend' : Tendsto (fun m => (seq m : ℂ)) atTop (𝓝[≠] (t : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(Complex.continuous_ofReal.tendsto t).comp htend, Eventually.of_forall fun m => ?_⟩
    change (seq m : ℂ) ≠ (t : ℂ)
    intro heq
    have hre : seq m = t := by simpa only [Complex.ofReal_re] using congrArg Complex.re heq
    have hpos : 0 < c * positiveLevels m := mul_pos hc (positiveLevels_pos m)
    dsimp only [seq] at hre
    linarith only [hre, hpos]
  have hfreq : ∃ᶠ z in 𝓝[≠] (t : ℂ), lift q p z = (y : ℂ) := by
    apply htend'.frequently
    apply (Eventually.of_forall fun m => ?_).frequently
    apply Complex.ext
    · simpa only [boundaryAngle, hzero (seq m) (hseq m), angle, coordinate_real_axis,
        Complex.ofReal_re] using hflat (seq m) (hseq m)
    · simpa only [hzero (seq m) (hseq m), radial, coordinate_real_axis, Complex.ofReal_im] using
        radial_at_zeroRadius hq p hp (seq m)
  have htzero := hzero t ⟨hat, htb⟩
  have ha := analyticAt_lift_at_boundary hq p hp t
  rw [htzero, coordinate_real_axis] at ha
  have hloc : ∀ᶠ z in 𝓝 (t : ℂ), lift q p z = (y : ℂ) :=
    (ha.frequently_eq_iff_eventually_eq analyticAt_const).mp hfreq
  have hv : Tendsto (fun m => Complex.equivRealProdCLM.symm (t, positiveLevels m))
      atTop (𝓝 (t : ℂ)) := by
    rw [← coordinate_real_axis t]
    exact (Complex.equivRealProdCLM.symm.continuous.tendsto (t, 0)).comp
      (tendsto_const_nhds.prodMk_nhds tendsto_positiveLevels)
  obtain ⟨m, hm⟩ := (hv.eventually hloc).exists
  have hrad : radial q p (t, positiveLevels m) = 0 := by
    simpa only [radial, Complex.ofReal_im] using congrArg Complex.im hm
  have hpos : 0 < radial q p (t, positiveLevels m) :=
    (radial_pos_iff_zeroRadius_lt hq p hp t (positiveLevels_pos m)).mpr
      (by rw [htzero]; exact positiveLevels_pos m)
  exact hpos.ne' hrad
theorem strictMono_boundaryAngle [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    StrictMono (boundaryAngle q p) := by
  intro a b hab
  let g := boundaryAngle q p
  have hg := monotone_boundaryAngle hq p hp
  change g a < g b
  by_contra! hle
  have heq : g a = g b := le_antisymm (hg hab.le) hle
  have hflat (t : ℝ) (ht : t ∈ Ioo a b) : g t = g a :=
    le_antisymm ((hg ht.2.le).trans heq.symm.le) (hg ht.1.le)
  by_cases hpos : ∃ t ∈ Ioo a b, 0 < zeroRadius q p t
  · obtain ⟨t, ht, hpos⟩ := hpos
    have hinter : ∀ᶠ u in 𝓝 t, u ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
    have hloc : g =ᶠ[𝓝 t] (fun _ => g a) :=
      hinter.mono fun u hu => hflat u hu
    have hderiv : HasDerivAt g 0 t :=
      (hasDerivAt_const t (g a)).congr_of_eventuallyEq hloc
    exact (deriv_boundaryAngle_pos_at_inward_point hq p hp t hpos).ne' hderiv.deriv
  · have hzero (t : ℝ) (ht : t ∈ Ioo a b) : zeroRadius q p t = 0 :=
      le_antisymm (not_lt.mp fun h => hpos ⟨t, ht, h⟩) (zeroRadius_nonneg q p t)
    exact not_flat_on_source_circle hq p hp hab hzero hflat
end Krzyz.BoundaryClosed
end Replay_BoundaryClosedAngle
noncomputable section Replay_BoundaryCapGeometry
open Filter Set Complex Krzyz.AtomMotion
open scoped BigOperators Topology
namespace Krzyz.BoundaryCapMap
open BoundaryClosed
def capParam {ι : Type*} [Fintype ι] (q : ℝ) (p : Shape ι) (v : ℝ × ℝ) : ℂ :=
  BoundaryRadial.point (site v.1) (v.2 * zeroRadius q p v.1)
def rightCap {ι : Type*} [Fintype ι] (q : ℝ) (p : Shape ι) (a b : ℝ) : Set ℂ :=
  capParam q p '' (Ioo a b ×ˢ Ioo 0 1)
theorem continuous_capParam {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) :
    Continuous (capParam q p) := by
  have hs : Continuous (fun v : ℝ × ℝ => v.2 * zeroRadius q p v.1) :=
    continuous_snd.mul ((continuous_zeroRadius hq p hp).comp continuous_fst)
  have hsite : Continuous (fun v : ℝ × ℝ => site v.1) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hs.neg)).mul hsite
theorem isConnected_rightCap {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b : ℝ} (hab : a < b) :
    IsConnected (rightCap q p a b) :=
  ((isConnected_Ioo hab).prod (isConnected_Ioo (show (0 : ℝ) < 1 from zero_lt_one))).image
    _ (continuous_capParam hq p hp).continuousOn
theorem capParam_eq_exp {ι : Type*} [Fintype ι]
    (q : ℝ) (p : Shape ι) (θ t : ℝ) :
    capParam q p (θ, t) =
      Complex.exp (((-(t * zeroRadius q p θ) : ℝ) : ℂ) + (θ : ℂ) * I) := by
  simp only [capParam, BoundaryRadial.point, site, Complex.exp_add, ← Complex.ofReal_exp]
theorem mem_rightCap_iff {ι : Type*} [Fintype ι]
    (q : ℝ) (p : Shape ι) {a b : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius q p θ)
    (w : ℂ) :
    w ∈ rightCap q p a b ↔
      w ∈ sector ((a + b) / 2) ∧
        (rotatedLog ((a + b) / 2) w).im ∈ Ioo a b ∧
        0 < -(rotatedLog ((a + b) / 2) w).re ∧
        -(rotatedLog ((a + b) / 2) w).re <
          zeroRadius q p (rotatedLog ((a + b) / 2) w).im := by
  constructor
  · rintro ⟨⟨θ, t⟩, ⟨hθ, ht⟩, rfl⟩
    have h := sector_and_rotatedLog_of_angle
      (x := -(t * zeroRadius q p θ)) hwidth hθ.1.le hθ.2.le
    rw [capParam_eq_exp]
    refine ⟨h.1, ?_⟩
    rw [h.2]
    simp only [Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.mul_I_im, Complex.mul_I_re, neg_zero, zero_add, add_zero, neg_neg]
    exact ⟨hθ, mul_pos ht.1 (hpos θ hθ),
      by simpa only [one_mul] using mul_lt_mul_of_pos_right ht.2 (hpos θ hθ)⟩
  · rintro ⟨hw, hθ, hs, hlt⟩
    let z := rotatedLog ((a + b) / 2) w
    let t := -z.re / zeroRadius q p z.im
    have hr := hpos z.im hθ
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hs hr, (div_lt_one₀ hr).mpr hlt⟩
    refine ⟨(z.im, t), ⟨hθ, ht⟩, ?_⟩
    have harg : -(t * zeroRadius q p z.im) = z.re := by
      dsimp only [t]
      rw [div_mul_cancel₀ _ hr.ne', neg_neg]
    rw [capParam_eq_exp, harg, re_add_im]
    exact exp_rotatedLog hw
theorem isOpen_rightCap {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius q p θ) :
    IsOpen (rightCap q p a b) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  let c := (a + b) / 2
  let A := fun z => (rotatedLog c z).im
  let S := fun z => -(rotatedLog c z).re
  obtain ⟨hwS, hwA, hw0, hwR⟩ := (mem_rightCap_iff q p hwidth hpos w).mp hw
  have hLog := (hasDerivAt_rotatedLog hwS).continuousAt
  have hA : ContinuousAt A w := continuous_im.continuousAt.comp hLog
  have hS : ContinuousAt S w := (continuous_re.continuousAt.comp hLog).neg
  have hR : ContinuousAt (fun z => zeroRadius q p (A z) - S z) w :=
    ((continuous_zeroRadius hq p hp).continuousAt.comp hA).sub hS
  have hmemS : sector c ∈ 𝓝 w := (isOpen_sector c).mem_nhds hwS
  have hmemA := hA.tendsto.eventually (isOpen_Ioo.mem_nhds hwA)
  have hmem0 := hS.tendsto.eventually (Ioi_mem_nhds hw0)
  have hmemR := hR.tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr hwR))
  filter_upwards [hmemS, hmemA, hmem0, hmemR] with z hzS hzA hz0 hzR
  exact (mem_rightCap_iff q p hwidth hpos z).mpr ⟨hzS, hzA, hz0, sub_pos.mp hzR⟩
theorem norm_diskMap_site {ι : Type*} [Fintype ι]
    (q : ℝ) (p : Shape ι) (θ : ℝ) : ‖BoundaryRadial.diskMap q p (site θ)‖ = 1 := by
  have hk (j : ι) : (kernel (p.1 j) (site θ)).re = 0 := by
    have h := BoundaryRadial.re_atomKernel_along_ray (norm_site θ) (p.1 j) 0
    simpa only [BoundaryRadial.point, neg_zero, Real.exp_zero, ofReal_one, one_mul,
      Real.sinh_zero, zero_div] using h
  have hH : (exponent p (site θ)).re = 0 := by
    simp only [exponent, Complex.re_sum, Complex.re_ofReal_mul, hk, mul_zero, Finset.sum_const_zero]
  rw [BoundaryRadial.diskMap, norm_mul, norm_site, one_mul, norm_exp, Complex.div_ofReal_re,
    hH, zero_div, Real.exp_zero]
theorem diskMap_nat {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) (w : ℂ) :
    BoundaryRadial.diskMap (n : ℝ) p w = w * Complex.exp (exponent p w / (n : ℂ)) := by
  simp only [BoundaryRadial.diskMap, Complex.ofReal_natCast]
theorem rightCap_subset_disk_and_mapsTo {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ) :
    rightCap (n : ℝ) p a b ⊆ disk ∧
      MapsTo (coordinate ((a + b) / 2) n p) (rightCap (n : ℝ) p a b) {v | 0 < v.re} := by
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · rintro w ⟨⟨θ, t⟩, ⟨hθ, ht⟩, rfl⟩
    have hs := mul_pos ht.1 (hpos θ hθ)
    rw [mem_disk, capParam, BoundaryRadial.norm_point (norm_site θ), Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hs
  · rintro w ⟨⟨θ, t⟩, ⟨hθ, ht⟩, rfl⟩
    let s := t * zeroRadius (n : ℝ) p θ
    have hs : 0 < s := mul_pos ht.1 (hpos θ hθ)
    have hsr : s < zeroRadius (n : ℝ) p θ := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right ht.2 (hpos θ hθ)
    have hw : capParam (n : ℝ) p (θ, t) ∈ sector ((a + b) / 2) := by
      rw [capParam_eq_exp]
      exact (sector_and_rotatedLog_of_angle (x := -s) hwidth hθ.1.le hθ.2.le).1
    apply (coordinate_re_pos_iff n hn p hw).mpr
    rw [← diskMap_nat]
    change 1 < ‖BoundaryRadial.diskMap (n : ℝ) p (BoundaryRadial.point (site θ) s)‖
    rw [BoundaryInverse.diskMap_point_eq_point, BoundaryRadial.norm_point (norm_site _),
      ← Real.exp_zero, Real.exp_lt_exp]
    exact neg_pos.mpr ((radial_neg_iff_lt_zeroRadius hq p hp θ hs).mpr hsr)
theorem isCompact_rightCap_preimage {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    (hsole : ∀ θ ∈ Icc a b, ∀ j, j ≠ i → site θ ≠ site (p.1 j))
    {K : Set ℂ} (hK : IsCompact K) (hKright : K ⊆ {v : ℂ | 0 < v.re}) :
    IsCompact (rightCap (n : ℝ) p a b ∩ coordinate ((a + b) / 2) n p ⁻¹' K) := by
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let D := rightCap (n : ℝ) p a b
  let C := capParam (n : ℝ) p '' (Icc a b ×ˢ Icc 0 1)
  have hc : Continuous (capParam (n : ℝ) p) := continuous_capParam hq p hp
  have hcompact : IsCompact C := (isCompact_Icc.prod isCompact_Icc).image hc
  have hclosure : closure D ⊆ C := closure_minimal
    (Set.image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) hcompact.isClosed
  have hD : D ⊆ disk := (rightCap_subset_disk_and_mapsTo n hn p hp hwidth hpos).1
  have hsector : closure D ⊆ sector ((a + b) / 2) := by
    intro w hw
    obtain ⟨⟨θ, t⟩, ⟨hθ, _⟩, rfl⟩ := hclosure hw
    rw [capParam_eq_exp]
    exact (sector_and_rotatedLog_of_angle
      (x := -(t * zeroRadius (n : ℝ) p θ)) hwidth hθ.1 hθ.2).1
  have hCapZero (θ : ℝ) :
      capParam (n : ℝ) p (θ, 0) = site θ := by
    simp only [capParam, zero_mul, BoundaryRadial.point, neg_zero, Real.exp_zero, ofReal_one, one_mul]
  have hCapAtZero {θ t : ℝ} (h : zeroRadius (n : ℝ) p θ = 0) :
      capParam (n : ℝ) p (θ, t) = site θ := by
    simp only [capParam, h, mul_zero, BoundaryRadial.point, neg_zero, Real.exp_zero, ofReal_one, one_mul]
  have hpole : site (p.1 i) ∈ closure D := by
    let t := fun k : ℕ => (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1))
    have htlim : Tendsto t atTop (𝓝 0) := by
      simpa only [t, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
    have hmem (k : ℕ) : t k ∈ Ioo (0 : ℝ) 1 := by
      have hden : 0 < (k : ℝ) + 1 := by positivity
      have ht₁ : 1 / ((k : ℝ) + 1) ≤ 1 :=
        (div_le_one₀ hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact ⟨mul_pos (by norm_num) (one_div_pos.mpr hden),
        (mul_le_mul_of_nonneg_left ht₁ (by norm_num)).trans_lt (by norm_num)⟩
    rw [← hsitei, ← hCapZero]
    exact mem_closure_of_tendsto ((hc.tendsto (θi, 0)).comp
      (tendsto_const_nhds.prodMk_nhds htlim))
      (Eventually.of_forall fun k => ⟨(θi, t k), ⟨hθi, hmem k⟩, rfl⟩)
  have hsoleClosure (j : ι) (hj : j ≠ i) : site (p.1 j) ∉ closure D := by
    intro hw
    obtain ⟨⟨θ, t⟩, ⟨hθ, ht⟩, hrepr⟩ := hclosure hw
    have hnorm := congrArg norm hrepr
    rw [capParam, BoundaryRadial.norm_point (norm_site θ), norm_site, ← Real.exp_zero] at hnorm
    have hz : t * zeroRadius (n : ℝ) p θ = 0 :=
      neg_eq_zero.mp (Real.exp_injective hnorm)
    rcases mul_eq_zero.mp hz with ht0 | hr0
    · exact hsole θ hθ j hj ((hCapZero θ).symm.trans (ht0 ▸ hrepr))
    · exact hsole θ hθ j hj ((hCapAtZero hr0).symm.trans hrepr)
  apply isCompact_cap_preimage n hn p i hD hsector hpole (hp i) hsoleClosure _ hK hKright
  intro w hw _
  rw [← diskMap_nat]
  obtain ⟨⟨θ, t⟩, ⟨hθ, ht⟩, rfl⟩ := hclosure hw.1
  by_cases hθopen : θ ∈ Ioo a b
  · by_cases htopen : t ∈ Ioo (0 : ℝ) 1
    · exact (hw.2 ⟨(θ, t), ⟨hθopen, htopen⟩, rfl⟩).elim
    · rcases ht.1.eq_or_lt with ht0 | ht0
      · change 0 = t at ht0
        rw [← ht0, hCapZero]
        exact norm_diskMap_site (n : ℝ) p θ
      · have ht1 : t = 1 := le_antisymm ht.2 (le_of_not_gt fun h => htopen ⟨ht0, h⟩)
        rw [ht1]
        change ‖BoundaryRadial.diskMap (n : ℝ) p
          (BoundaryRadial.point (site θ) (1 * zeroRadius (n : ℝ) p θ))‖ = 1
        rw [one_mul, ← boundaryPoint, diskMap_boundaryPoint hq p hp, norm_site]
  · rcases hθ.1.eq_or_lt with he | hleft
    · change a = θ at he
      rw [hCapAtZero (he ▸ ha)]
      exact norm_diskMap_site (n : ℝ) p θ
    · have he : θ = b := le_antisymm hθ.2 (le_of_not_gt fun h => hθopen ⟨hleft, h⟩)
      rw [hCapAtZero (he.symm ▸ hb)]
      exact norm_diskMap_site (n : ℝ) p θ
end Krzyz.BoundaryCapMap
end Replay_BoundaryCapGeometry
noncomputable section Replay_BoundaryCapInverse
open Filter Set Complex Krzyz.AtomMotion
open scoped BigOperators Topology
namespace Krzyz.BoundaryCapMap
open BoundaryClosed
def rightHalfPlane : Set ℂ := {z | 0 < z.re}
theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re
def rightCapMap {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ) :
    rightCap (n : ℝ) p a b → rightHalfPlane :=
  fun w => ⟨coordinate ((a + b) / 2) n p w,
    (rightCap_subset_disk_and_mapsTo n hn p hp hwidth hpos).2 w.property⟩
theorem rightCap_branch_conditions {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    {w : ℂ} (hw : w ∈ rightCap (n : ℝ) p a b) :
    w ∈ sector ((a + b) / 2) ∧ (∀ i, site (p.1 i) ≠ w) ∧ w ≠ 0 := by
  have hsector := ((mem_rightCap_iff (n : ℝ) p hwidth hpos w).mp hw).1
  have hdisk := (rightCap_subset_disk_and_mapsTo n hn p hp hwidth hpos).1 hw
  refine ⟨hsector, ?_, ?_⟩
  · intro i h
    have hnorm := mem_disk.mp hdisk
    rw [← h, norm_site] at hnorm
    exact lt_irrefl 1 hnorm
  · rw [← exp_rotatedLog hsector]
    exact exp_ne_zero _
theorem continuous_rightCapMap {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ) :
    Continuous (rightCapMap n hn p hp hwidth hpos) := by
  have hcont : ContinuousOn (coordinate ((a + b) / 2) n p) (rightCap (n : ℝ) p a b) := by
    intro w hw
    obtain ⟨hs, hsite, _⟩ := rightCap_branch_conditions n hn p hp hwidth hpos hw
    exact (hasDerivAt_coordinate n hn p hs hsite).continuousAt.continuousWithinAt
  exact (continuousOn_iff_continuous_restrict.mp hcont).subtype_mk _
theorem hasStrictDerivAt_rightCap {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    {w : ℂ} (hw : w ∈ rightCap (n : ℝ) p a b) :
    HasStrictDerivAt (coordinate ((a + b) / 2) n p)
      ((n : ℂ) / w * ContourAtomMotion.phaseDeriv n p w) w := by
  obtain ⟨hs, hsite, _⟩ := rightCap_branch_conditions n hn p hp hwidth hpos hw
  have hH : AnalyticAt ℂ (exponent p) w := by
    unfold exponent
    apply Finset.analyticAt_fun_sum
    intro i _
    unfold kernel
    exact analyticAt_const.mul ((analyticAt_const.add analyticAt_id).div
      (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr (hsite i)))
  have ha : AnalyticAt ℂ (coordinate ((a + b) / 2) n p) w :=
    (analyticAt_const.mul (analyticOnNhd_rotatedLog ((a + b) / 2) w hs)).add hH
  have hcd : ContDiffAt ℂ 1 (coordinate ((a + b) / 2) n p) w := ha.contDiffAt
  exact hcd.hasStrictDerivAt' (hasDerivAt_coordinate n hn p hs hsite) one_ne_zero
theorem isLocalHomeomorph_rightCapMap {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0) :
    IsLocalHomeomorph (rightCapMap n hn p hp hwidth hpos) := by
  let D := rightCap (n : ℝ) p a b
  let c := (a + b) / 2
  let F := coordinate c n p
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hopen := isOpen_rightCap hq p hp hwidth hpos
  have hamb : IsLocalHomeomorphOn F D := by
    apply IsLocalHomeomorphOn.mk
    intro w hw
    have hw0 := (rightCap_branch_conditions n hn p hp hwidth hpos hw).2.2
    have hstrict := hasStrictDerivAt_rightCap n hn p hp hwidth hpos hw
    have hne : (n : ℂ) / w * ContourAtomMotion.phaseDeriv n p w ≠ 0 :=
      mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hw0) (hcrit w hw)
    have he := hstrict.hasStrictFDerivAt_equiv hne
    exact ⟨he.toOpenPartialHomeomorph F, he.mem_toOpenPartialHomeomorph_source,
      fun _ _ => rfl⟩
  have hinc : IsLocalHomeomorph (Subtype.val : D → ℂ) :=
    hopen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hamb' : IsLocalHomeomorph (F ∘ (Subtype.val : D → ℂ)) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (hamb.comp hinc.isLocalHomeomorphOn fun w _ => w.property)
  exact IsLocalHomeomorph.of_comp (g := (Subtype.val : rightHalfPlane → ℂ)) hamb'
    isOpen_rightHalfPlane.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (continuous_rightCapMap n hn p hp hwidth hpos)
theorem isProperMap_rightCapMap {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    (hsole : ∀ θ ∈ Icc a b, ∀ j, j ≠ i → site θ ≠ site (p.1 j)) :
    IsProperMap (rightCapMap n hn p hp hwidth hpos) := by
  let D := rightCap (n : ℝ) p a b
  let F := coordinate ((a + b) / 2) n p
  let f := rightCapMap n hn p hp hwidth hpos
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_rightCapMap n hn p hp hwidth hpos, ?_⟩
  intro K hK
  let K' := (Subtype.val : rightHalfPlane → ℂ) '' K
  have hK' : IsCompact K' := hK.image continuous_subtype_val
  have hright : K' ⊆ rightHalfPlane := by
    rintro _ ⟨v, _, rfl⟩
    exact v.property
  have hpre : IsCompact (D ∩ F ⁻¹' K') :=
    isCompact_rightCap_preimage n hn p hp i hwidth hpos ha hb hθi hsitei hsole hK' hright
  have heq : (Subtype.val : D → ℂ) '' (f ⁻¹' K) = D ∩ F ⁻¹' K' := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, ⟨f x, hx, rfl⟩⟩
    · rintro ⟨hw, ⟨v, hv, he⟩⟩
      have hval : f ⟨w, hw⟩ = v := Subtype.ext he.symm
      refine ⟨⟨w, hw⟩, ?_, rfl⟩
      change f ⟨w, hw⟩ ∈ K
      rwa [hval]
  apply Subtype.isCompact_iff.mpr
  rw [heq]
  exact hpre
theorem covering_of_proper_localHomeomorph {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [T2Space E]
    {f : E → X} (hp : IsProperMap f) (hl : IsLocalHomeomorph f) : IsCoveringMap f := by
  have hfinite (x : X) : (f ⁻¹' {x}).Finite := by
    have hd : IsDiscrete (f ⁻¹' {x}) := IsDiscrete.of_openPartialHomeomorph f subset_rfl
      fun e _ => by
        obtain ⟨φ, hφ, he⟩ := hl e
        exact ⟨φ, hφ, he.symm⟩
    exact (hp.isCompact_preimage isCompact_singleton).finite hd
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  exact hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun x _ => hfinite x) hl.isLocalHomeomorphOn
theorem bijective_of_covering_rightHalfPlane {E : Type*}
    [TopologicalSpace E] [T2Space E] [ConnectedSpace E]
    {f : E → rightHalfPlane} (hcover : IsCoveringMap f) : Function.Bijective f := by
  have hnonempty : rightHalfPlane.Nonempty := ⟨1, by norm_num [rightHalfPlane]⟩
  letI : ContractibleSpace rightHalfPlane :=
    (convex_halfSpace_re_gt 0).contractibleSpace hnonempty
  letI : LocallyPathConnectedSpace rightHalfPlane :=
    isOpen_rightHalfPlane.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  let x : E := Classical.choice inferInstance
  obtain ⟨g, hg, _⟩ := hcover.existsUnique_continuousMap_lifts
    (ContinuousMap.id rightHalfPlane) (f x) x rfl
  have hfg : Function.RightInverse g f := fun y => congrFun hg.2 y
  have hlocal := hcover.isLocalHomeomorph
  have hembed : Topology.IsOpenEmbedding (f ∘ g) := by
    rw [hg.2]
    exact Topology.IsOpenEmbedding.id
  have hopen : IsOpen (Set.range g) :=
    (hlocal.isOpenEmbedding_of_comp hembed g.continuous).isOpen_range
  have heq : Set.range g = {z | g (f z) = z} := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact congrArg g (hfg y)
    · intro hz
      exact ⟨f z, hz⟩
  have hclosed : IsClosed (Set.range g) := by
    rw [heq]
    exact isClosed_eq (g.continuous.comp hlocal.continuous) continuous_id
  have hsurj : Function.Surjective g := Set.range_eq_univ.mp
    ((show IsClopen (Set.range g) from ⟨hclosed, hopen⟩).eq_univ (Set.range_nonempty g))
  exact ⟨hfg.leftInverse_of_surjective hsurj |>.injective, hfg.surjective⟩
theorem bijective_rightCapMap {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    (hsole : ∀ θ ∈ Icc a b, ∀ j, j ≠ i → site θ ≠ site (p.1 j))
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0) :
    Function.Bijective (rightCapMap n hn p hp hwidth hpos) := by
  letI : ConnectedSpace (rightCap (n : ℝ) p a b) := isConnected_iff_connectedSpace.mp
    (isConnected_rightCap (Nat.cast_pos.mpr hn) p hp (hθi.1.trans hθi.2))
  exact bijective_of_covering_rightHalfPlane
    (covering_of_proper_localHomeomorph
      (isProperMap_rightCapMap n hn p hp i hwidth hpos ha hb hθi hsitei hsole)
      (isLocalHomeomorph_rightCapMap n hn p hp hwidth hpos hcrit))
def rightCapHomeomorph {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos)) :
    rightCap (n : ℝ) p a b ≃ₜ rightHalfPlane :=
  (isLocalHomeomorph_rightCapMap n hn p hp hwidth hpos hcrit).toHomeomorphOfBijective hbij
def rightCapInverse {ι : Type*} [Fintype ι] (n : ℕ)
    (p : Shape ι) {a b : ℝ} (e : rightCap (n : ℝ) p a b ≃ₜ rightHalfPlane) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ rightHalfPlane then (e.symm ⟨z, hz⟩ : ℂ) else 0
theorem differentiableOn_rightCapInverse {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos)) :
    DifferentiableOn ℂ (rightCapInverse n p (rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij))
      rightHalfPlane := by
  let e := rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij
  let F := coordinate ((a + b) / 2) n p
  let G := rightCapInverse n p e
  have he (x : rightCap (n : ℝ) p a b) : (e x : ℂ) = F x := rfl
  intro z hz
  let y : rightHalfPlane := ⟨z, hz⟩
  let x := e.symm y
  let w : ℂ := x
  have hw : w ∈ rightCap (n : ℝ) p a b := x.property
  have hFw : F w = z := (he x).symm.trans
    (congrArg (fun v : rightHalfPlane => (v : ℂ)) (e.apply_symm_apply y))
  have hw0 := (rightCap_branch_conditions n hn p hp hwidth hpos hw).2.2
  have hne : (n : ℂ) / w * ContourAtomMotion.phaseDeriv n p w ≠ 0 :=
    mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hw0) (hcrit w hw)
  have hstrict := hasStrictDerivAt_rightCap n hn p hp hwidth hpos hw
  have hopen := isOpen_rightCap (Nat.cast_pos.mpr hn) p hp hwidth hpos
  have hleft : ∀ᶠ v in 𝓝 w, G (F v) = v := by
    filter_upwards [hopen.mem_nhds hw] with v hv
    let V : rightCap (n : ℝ) p a b := ⟨v, hv⟩
    change G (F (V : ℂ)) = v
    rw [← he V]
    have himg : (e V : ℂ) ∈ rightHalfPlane := (e V).property
    change rightCapInverse n p e (e V : ℂ) = v
    rw [rightCapInverse, dif_pos himg]
    exact congrArg (fun u : rightCap (n : ℝ) p a b => (u : ℂ)) (e.symm_apply_apply V)
  have hd : HasStrictDerivAt G
      ((n : ℂ) / w * ContourAtomMotion.phaseDeriv n p w)⁻¹ (F w) :=
    hstrict.to_local_left_inverse hne hleft
  rw [hFw] at hd
  exact hd.hasDerivAt.differentiableAt.differentiableWithinAt
end Krzyz.BoundaryCapMap
end Replay_BoundaryCapInverse
noncomputable section Replay_BoundaryCapEndpoints
open Filter Set Complex Krzyz.AtomMotion
open scoped BigOperators Topology
namespace Krzyz.BoundaryCapMap
open BoundaryClosed
theorem analyticAt_phaseDeriv {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Shape ι) {s : ℂ} (hsite : ∀ i, site (p.1 i) ≠ s) :
    AnalyticAt ℂ (ContourAtomMotion.phaseDeriv n p) s := by
  unfold ContourAtomMotion.phaseDeriv
  apply analyticAt_const.add
  have hdiv : AnalyticAt ℂ (fun w : ℂ => w / (n : ℂ)) s := analyticAt_id.div_const
  apply hdiv.mul
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.div ((analyticAt_const.sub analyticAt_id).pow 2)
    (pow_ne_zero _ (sub_ne_zero.mpr (hsite i)))
theorem analyticAt_coordinate_off_sites {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Shape ι) {c : ℝ} {s : ℂ} (hs : s ∈ sector c)
    (hsite : ∀ i, site (p.1 i) ≠ s) :
    AnalyticAt ℂ (coordinate c n p) s := by
  have hH : AnalyticAt ℂ (exponent p) s := by
    unfold exponent
    apply Finset.analyticAt_fun_sum
    intro i _
    unfold kernel
    exact analyticAt_const.mul ((analyticAt_const.add analyticAt_id).div
      (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr (hsite i)))
  exact (analyticAt_const.mul (analyticOnNhd_rotatedLog c s hs)).add hH
theorem eventually_deriv_coordinate {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) {c : ℝ} {s : ℂ}
    (hs : s ∈ sector c) (hsite : ∀ i, site (p.1 i) ≠ s) :
    deriv (coordinate c n p) =ᶠ[𝓝 s]
      fun w => (n : ℂ) / w * ContourAtomMotion.phaseDeriv n p w := by
  have ha : ∀ᶠ w in 𝓝 s, ∀ i, site (p.1 i) ≠ w := by
    apply Filter.eventually_all.mpr
    intro i
    have hi : ∀ᶠ w in 𝓝 s, w ≠ site (p.1 i) :=
      (isClosed_singleton.isOpen_compl).mem_nhds (hsite i).symm
    exact hi.mono fun _ hw => hw.symm
  filter_upwards [(isOpen_sector c).mem_nhds hs, ha] with w hw haway
  exact (hasDerivAt_coordinate n hn p hw haway).deriv
theorem analyticOrderAt_deriv_coordinate_at_simple_crossing {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) {c : ℝ} {s : ℂ}
    (hs : s ∈ sector c) (hsite : ∀ i, site (p.1 i) ≠ s)
    (hzero : ContourAtomMotion.phaseDeriv n p s = 0)
    (hsimple : deriv (ContourAtomMotion.phaseDeriv n p) s ≠ 0) :
    analyticOrderAt (deriv (coordinate c n p)) s = 1 := by
  let B := fun w : ℂ => (n : ℂ) / w
  let d := ContourAtomMotion.phaseDeriv n p
  have hs0 : s ≠ 0 := by
    rw [← exp_rotatedLog hs]
    exact exp_ne_zero _
  have hB : AnalyticAt ℂ B s := analyticAt_const.div analyticAt_id hs0
  have hd : AnalyticAt ℂ d s := analyticAt_phaseDeriv n p hsite
  have hB0 : analyticOrderAt B s = 0 :=
    hB.analyticOrderAt_eq_zero.mpr (div_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hs0)
  have hd1 : analyticOrderAt d s = 1 :=
    hd.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hsimple
  calc
    _ = analyticOrderAt (B • d) s :=
      analyticOrderAt_congr (eventually_deriv_coordinate n hn p hs hsite)
    _ = _ := by rw [analyticOrderAt_smul hB hd, hB0, hd1, zero_add]
theorem squareRootChart_at_crossing {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) {c : ℝ} {s : ℂ}
    (hs : s ∈ sector c) (hsite : ∀ i, site (p.1 i) ≠ s)
    (hzero : ContourAtomMotion.phaseDeriv n p s = 0)
    (hsimple : deriv (ContourAtomMotion.phaseDeriv n p) s ≠ 0) :
    ∃ t U : ℂ → ℂ, AnalyticAt ℂ t s ∧ t s = 0 ∧ deriv t s ≠ 0 ∧
      AnalyticAt ℂ U 0 ∧ U 0 = s ∧
      (∀ᶠ w in 𝓝 s, U (t w) = w) ∧ (∀ᶠ v in 𝓝 (0 : ℂ), t (U v) = v) ∧
      (∀ᶠ w in 𝓝 s, coordinate c n p w - coordinate c n p s = (t w)^2 / 2) := by
  have ho := analyticOrderAt_deriv_coordinate_at_simple_crossing n hn p hs hsite hzero hsimple
  obtain ⟨t, U, ht, ht0, ht', hU, hU0, hleft, hright, heq⟩ :=
    RamifiedChart.phase_chart (m := 1) (analyticAt_coordinate_off_sites n p hs hsite)
      (by simpa using ho)
  exact ⟨t, U, ht, ht0, ht', hU, hU0, hleft, hright, by simpa using heq⟩
theorem coordinate_im_inner_arc {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) {a b θ : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hθ : θ ∈ Icc a b) :
    (coordinate ((a + b) / 2) n p (capParam (n : ℝ) p (θ, 1))).im =
      (n : ℝ) * boundaryAngle (n : ℝ) p θ := by
  let ρ := zeroRadius (n : ℝ) p θ
  let w := BoundaryRadial.point (site θ) ρ
  have hw : capParam (n : ℝ) p (θ, 1) = w := by simp only [capParam, one_mul, w, ρ]
  have hpolar : w = Complex.exp (((-ρ : ℝ) : ℂ) + (θ : ℂ) * I) := by
    simp only [w, BoundaryRadial.point, site, Complex.exp_add, ← Complex.ofReal_exp]
  have hlog : rotatedLog ((a + b) / 2) w = ((-ρ : ℝ) : ℂ) + (θ : ℂ) * I := by
    rw [hpolar]
    exact (sector_and_rotatedLog_of_angle (x := -ρ) hwidth hθ.1 hθ.2).2
  rw [hw, coordinate, hlog]
  unfold boundaryAngle BoundaryLift.angle BoundaryLift.lift
  rw [BoundaryLift.exp_I_mul_coordinate, Complex.equivRealProdCLM_symm_apply]
  change ((n : ℂ) * (((-ρ : ℝ) : ℂ) + (θ : ℂ) * I) + exponent p w).im =
    (n : ℝ) * (((θ : ℂ) + (ρ : ℂ) * I) -
      I * (exponent p w / ((n : ℝ) : ℂ))).re
  simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.mul_I_re,
    Complex.sub_re, Complex.add_re, Complex.I_mul_re, Complex.div_ofReal_im,
    zero_mul, mul_one, neg_zero, zero_add, add_zero, sub_neg_eq_add]
  have hq : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [mul_add, mul_comm (n : ℝ) ((exponent p w).im / (n : ℝ)), div_mul_cancel₀ _ hq]
theorem hasDerivAt_coordinate_im_outer_arc {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) {a b θ : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hθ : θ ∈ Icc a b)
    (haway : ∀ i, site (p.1 i) ≠ site θ) :
    HasDerivAt (fun t => (coordinate ((a + b) / 2) n p (site t)).im)
      ((n : ℝ) * (ContourAtomMotion.phaseDeriv n p (site θ)).re) θ := by
  have hs : site θ ∈ sector ((a + b) / 2) := by
    simpa only [site, ofReal_zero, zero_add] using
      (sector_and_rotatedLog_of_angle (x := 0) hwidth hθ.1 hθ.2).1
  have hReal : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) θ := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := θ))
  have hsite : HasDerivAt site (site θ * I) θ := by
    simpa only [site, one_mul] using! (hReal.mul_const I).cexp
  have hc := (hasDerivAt_coordinate n hn p hs haway).scomp θ hsite
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hc
  refine h.congr_deriv ?_
  change ((site θ * I) * ((n : ℂ) / site θ * ContourAtomMotion.phaseDeriv n p (site θ))).im = _
  have he :
      (site θ * I) * ((n : ℂ) / site θ * ContourAtomMotion.phaseDeriv n p (site θ)) =
        ((n : ℂ) * ContourAtomMotion.phaseDeriv n p (site θ)) * I := by
    have hne : site θ ≠ 0 := exp_ne_zero _
    field_simp [hne]
  rw [he, Complex.mul_I_im, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
theorem strictAntiOn_outerPhase {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) {a b : ℝ}
    (hwidth : b - a < 2 * Real.pi) {J : Set ℝ} (hinterval : Convex ℝ J)
    (hsub : J ⊆ Icc a b) (haway : ∀ θ ∈ J, ∀ i, site (p.1 i) ≠ site θ)
    (hneg : ∀ θ ∈ interior J, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0) :
    StrictAntiOn (fun θ => (coordinate ((a + b) / 2) n p (site θ)).im) J := by
  apply strictAntiOn_of_deriv_neg hinterval
  · intro θ hθ
    have h := hasDerivAt_coordinate_im_outer_arc n hn p hwidth (hsub hθ) (haway θ hθ)
    exact h.continuousAt.continuousWithinAt
  · intro θ hθ
    have hθJ := interior_subset hθ
    rw [(hasDerivAt_coordinate_im_outer_arc n hn p hwidth (hsub hθJ) (haway θ hθJ)).deriv]
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn) (hneg θ hθ)
theorem closure_rightCap_eq_closed_rectangle {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b : ℝ} (hab : a < b) :
    closure (rightCap q p a b) = capParam q p '' (Icc a b ×ˢ Icc 0 1) := by
  have hrad : Continuous (fun v : ℝ × ℝ => v.2 * zeroRadius q p v.1) :=
    continuous_snd.mul ((continuous_zeroRadius hq p hp).comp continuous_fst)
  have hsite : Continuous (fun v : ℝ × ℝ => site v.1) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  have hc : Continuous (capParam q p) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hrad.neg)).mul hsite
  have hcompact : IsCompact (capParam q p '' (Icc a b ×ˢ Icc 0 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image hc
  apply Subset.antisymm
  · exact closure_minimal
      (Set.image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) hcompact.isClosed
  · have h := image_closure_subset_closure_image (s := Ioo a b ×ˢ Ioo (0 : ℝ) 1) hc
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at h
    exact h
theorem site_injOn_argument_interval {a b : ℝ} (hwidth : b - a < 2 * Real.pi) :
    Set.InjOn site (Icc a b) := by
  intro θ hθ η hη he
  have hlog (x : ℝ) (hx : x ∈ Icc a b) :
      rotatedLog ((a + b) / 2) (site x) = (x : ℂ) * I := by
    simpa only [site, ofReal_zero, zero_add] using
      (sector_and_rotatedLog_of_angle (x := 0) hwidth hx.1 hx.2).2
  have hi := congrArg (rotatedLog ((a + b) / 2)) he
  rw [hlog θ hθ, hlog η hη] at hi
  simpa only [Complex.mul_I_im, Complex.ofReal_re] using congrArg Complex.im hi
theorem unique_endpoint_value_of_arc_order {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi r : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    (hr : r = a ∨ r = b)
    (hleft : ∀ θ ∈ Ioo a θi,
      (coordinate ((a + b) / 2) n p (site θ)).im <
        (coordinate ((a + b) / 2) n p (site a)).im)
    (hright : ∀ θ ∈ Ioo θi b,
      (coordinate ((a + b) / 2) n p (site b)).im <
        (coordinate ((a + b) / 2) n p (site θ)).im)
    (hzero : (coordinate ((a + b) / 2) n p (site r)).re = 0) :
    ∀ w ∈ capParam (n : ℝ) p '' (Icc a b ×ˢ Icc 0 1), w ≠ site (p.1 i) →
      coordinate ((a + b) / 2) n p w = coordinate ((a + b) / 2) n p (site r) →
      w = site r := by
  let F := coordinate ((a + b) / 2) n p
  let L := fun θ => (n : ℝ) * boundaryAngle (n : ℝ) p θ
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hab : a ≤ b := (hθi.1.trans hθi.2).le
  have hL : StrictMono L := fun _ _ h =>
    mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp h) hq
  have hzeroparam {θ t : ℝ} (h : zeroRadius (n : ℝ) p θ = 0) :
      capParam (n : ℝ) p (θ, t) = site θ := by
    simp only [capParam, h, mul_zero, BoundaryRadial.point, neg_zero, Real.exp_zero, ofReal_one, one_mul]
  have houterparam (θ : ℝ) : capParam (n : ℝ) p (θ, 0) = site θ := by
    simp only [capParam, zero_mul, BoundaryRadial.point, neg_zero, Real.exp_zero, ofReal_one, one_mul]
  have hAt (θ : ℝ) (hθ : θ ∈ Icc a b) (hρ : zeroRadius (n : ℝ) p θ = 0) :
      (F (site θ)).im = L θ := by
    rw [← hzeroparam (t := 1) hρ]
    exact coordinate_im_inner_arc n hn p hwidth hθ
  have hrρ : zeroRadius (n : ℝ) p r = 0 := by
    rcases hr with rfl | rfl
    · exact ha
    · exact hb
  have hrmem : r ∈ Icc a b := by
    rcases hr with rfl | rfl
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
  rintro w ⟨⟨θ, t⟩, ⟨hθ, ht⟩, rfl⟩ haway heq
  change F (capParam (n : ℝ) p (θ, t)) = F (site r) at heq
  have him : (F (capParam (n : ℝ) p (θ, t))).im = L r :=
    (congrArg Complex.im heq).trans (hAt r hrmem hrρ)
  have hinner (he : capParam (n : ℝ) p (θ, t) = capParam (n : ℝ) p (θ, 1)) :
      capParam (n : ℝ) p (θ, t) = site r := by
    have hθr : θ = r := hL.injective ((coordinate_im_inner_arc n hn p hwidth hθ).symm.trans
      (by rwa [he] at him))
    rw [he, hθr]
    exact hzeroparam hrρ
  by_cases hθopen : θ ∈ Ioo a b
  · by_cases htopen : t ∈ Ioo (0 : ℝ) 1
    · have hrightValue := (rightCap_subset_disk_and_mapsTo n hn p hp hwidth hpos).2
        (show capParam (n : ℝ) p (θ, t) ∈ rightCap (n : ℝ) p a b from
          ⟨(θ, t), ⟨hθopen, htopen⟩, rfl⟩)
      change 0 < (F (capParam (n : ℝ) p (θ, t))).re at hrightValue
      change (F (site r)).re = 0 at hzero
      rw [heq, hzero] at hrightValue
      exact (lt_irrefl 0 hrightValue).elim
    · rcases ht.1.eq_or_lt with h0 | h0
      · change 0 = t at h0
        subst t
        rw [houterparam] at him haway
        rcases lt_trichotomy θ θi with hl | he | hh
        · have hord : (F (site θ)).im < L a :=
            (hleft θ ⟨hθopen.1, hl⟩).trans_eq (hAt a ⟨le_rfl, hab⟩ ha)
          exact (not_lt_of_ge ((hL.monotone hrmem.1).trans_eq him.symm) hord).elim
        · exact (haway (he.symm ▸ hsitei)).elim
        · have hord : L b < (F (site θ)).im :=
            (hAt b ⟨hab, le_rfl⟩ hb).symm.trans_lt (hright θ ⟨hh, hθopen.2⟩)
          exact (not_lt_of_ge (him.trans_le (hL.monotone hrmem.2)) hord).elim
      · have h1 : t = 1 := le_antisymm ht.2 (le_of_not_gt fun h => htopen ⟨h0, h⟩)
        exact hinner (by rw [h1])
  · have hρ : zeroRadius (n : ℝ) p θ = 0 := by
      rcases hθ.1.eq_or_lt with he | hl
      · change a = θ at he
        exact he ▸ ha
      · have he : θ = b := le_antisymm hθ.2 (le_of_not_gt fun h => hθopen ⟨hl, h⟩)
        exact he.symm ▸ hb
    exact hinner ((hzeroparam (t := t) hρ).trans (hzeroparam (t := 1) hρ).symm)
theorem tendsto_inverse_of_unique_boundary_value
    {D T : Set ℂ} {F G : ℂ → ℂ} {s pole : ℂ}
    (hcompact : IsCompact (closure D)) (hpole : pole ∉ D)
    (hcont : ∀ w ∈ closure D, w ≠ pole → ContinuousAt F w)
    (hblow : Tendsto (fun w => ‖F w‖) (𝓝[≠] pole) atTop)
    (hunique : ∀ w ∈ closure D, w ≠ pole → F w = F s → w = s)
    (hG : ∀ y ∈ T, G y ∈ D ∧ F (G y) = y) :
    Tendsto G (𝓝[T] F s) (𝓝 s) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let U := Metric.ball s ε
  have hnear := eventually_nhdsWithin_iff.mp
    (Filter.tendsto_atTop.mp hblow (‖F s‖ + 1))
  obtain ⟨V, hV, hVopen, hpV⟩ := _root_.eventually_nhds_iff.mp hnear
  let A := closure D \ (U ∪ V)
  have hA : IsCompact A := hcompact.diff (Metric.isOpen_ball.union hVopen)
  have hFc : ContinuousOn F A := by
    intro w hw
    exact (hcont w hw.1 (fun he => hw.2 (Or.inr (he.symm ▸ hpV)))).continuousWithinAt
  have hclosed : IsClosed (F '' A) := (hA.image_of_continuousOn hFc).isClosed
  have hFs : F s ∉ F '' A := by
    rintro ⟨w, hw, he⟩
    have hwp : w ≠ pole := fun hw' => hw.2 (Or.inr (hw'.symm ▸ hpV))
    have hws := hunique w hw.1 hwp he
    exact hw.2 (Or.inl (hws.symm ▸ Metric.mem_ball_self hε))
  have hball : Metric.ball (F s) 1 ∈ 𝓝[T] F s :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ zero_lt_one)
  have havoid : (F '' A)ᶜ ∈ 𝓝[T] F s :=
    nhdsWithin_le_nhds (hclosed.isOpen_compl.mem_nhds hFs)
  filter_upwards [hball, havoid, self_mem_nhdsWithin] with y hy hya hyT
  obtain ⟨hyD, hyF⟩ := hG y hyT
  by_contra hyU
  have hV' : G y ∉ V := by
    intro hyV
    have hlarge := hV (G y) hyV (show G y ≠ pole from fun he => hpole (he ▸ hyD))
    have hsmall : ‖y‖ < ‖F s‖ + 1 := calc
      ‖y‖ ≤ ‖y - F s‖ + ‖F s‖ := by
        simpa only [sub_add_cancel] using norm_add_le (y - F s) (F s)
      _ < _ := by
        change dist y (F s) < 1 at hy
        rw [dist_eq_norm] at hy
        linarith
    rw [hyF] at hlarge
    exact (not_le_of_gt hsmall) hlarge
  exact hya ⟨G y, ⟨subset_closure hyD, fun hw => hw.elim hyU hV'⟩, hyF⟩
theorem tendsto_rightCapInverse_at_endpoint {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hsector : closure (rightCap (n : ℝ) p a b) ⊆ sector ((a + b) / 2))
    (hpole : site (p.1 i) ∈ closure (rightCap (n : ℝ) p a b))
    (hsole : ∀ j, j ≠ i → site (p.1 j) ∉ closure (rightCap (n : ℝ) p a b))
    {s : ℂ} (hunique : ∀ w ∈ closure (rightCap (n : ℝ) p a b), w ≠ site (p.1 i) →
      coordinate ((a + b) / 2) n p w = coordinate ((a + b) / 2) n p s → w = s) :
    Tendsto (rightCapInverse n p (rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij))
      (𝓝[rightHalfPlane] coordinate ((a + b) / 2) n p s) (𝓝 s) := by
  let D := rightCap (n : ℝ) p a b
  let c := (a + b) / 2
  let F := coordinate c n p
  let e := rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij
  have hD : D ⊆ disk := (rightCap_subset_disk_and_mapsTo n hn p hp hwidth hpos).1
  have hpoleOut : site (p.1 i) ∉ D := by
    intro h
    have hh := mem_disk.mp (hD h)
    rw [norm_site] at hh
    exact lt_irrefl 1 hh
  have hdistinct (j : ι) (hj : j ≠ i) : site (p.1 j) ≠ site (p.1 i) :=
    fun he => hsole j hj (he.symm ▸ hpole)
  have hcont (w : ℂ) (hw : w ∈ closure D) (hne : w ≠ site (p.1 i)) : ContinuousAt F w := by
    have hsite (j : ι) : site (p.1 j) ≠ w := by
      by_cases hj : j = i
      · subst j
        exact hne.symm
      · exact fun he => hsole j hj (he.symm ▸ hw)
    exact (hasDerivAt_coordinate n hn p (hsector hw) hsite).continuousAt
  apply tendsto_inverse_of_unique_boundary_value
    (D := D) (F := F) (pole := site (p.1 i))
    (Metric.isBounded_ball.subset hD).isCompact_closure hpoleOut hcont
    (tendsto_norm_coordinate_at_site n p i (hsector hpole) hdistinct (hp i)) hunique
  intro y hy
  change rightCapInverse n p e y ∈ D ∧ F (rightCapInverse n p e y) = y
  rw [rightCapInverse, dif_pos hy]
  exact ⟨(e.symm ⟨y, hy⟩).property,
    congrArg (fun v : rightHalfPlane => (v : ℂ)) (e.apply_symm_apply ⟨y, hy⟩)⟩
theorem tendsto_rightCapInverse_at_crossing_of_signChart {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi r : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    (hsole : ∀ θ ∈ Icc a b, ∀ j, j ≠ i → site θ ≠ site (p.1 j))
    (hnegL : ∀ θ ∈ Ioo a θi, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hnegR : ∀ θ ∈ Ioo θi b, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hr : r = a ∨ r = b)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos)) :
    Tendsto (rightCapInverse n p (rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij))
      (𝓝[rightHalfPlane] coordinate ((a + b) / 2) n p (site r)) (𝓝 (site r)) := by
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hab := hθi.1.trans hθi.2
  have hcl := closure_rightCap_eq_closed_rectangle hq p hp hab
  have hsector : closure (rightCap (n : ℝ) p a b) ⊆ sector ((a + b) / 2) := by
    rw [hcl]
    rintro w ⟨⟨θ, t⟩, ⟨hθ, _⟩, rfl⟩
    simpa only [capParam, BoundaryRadial.point, site, Complex.exp_add, ← Complex.ofReal_exp] using
      (sector_and_rotatedLog_of_angle
        (x := -(t * zeroRadius (n : ℝ) p θ)) hwidth hθ.1 hθ.2).1
  have hpole : site (p.1 i) ∈ closure (rightCap (n : ℝ) p a b) := by
    rw [hcl, ← hsitei]
    exact ⟨(θi, 0), ⟨⟨hθi.1.le, hθi.2.le⟩, ⟨le_rfl, zero_le_one⟩⟩,
      by simp only [capParam, zero_mul, BoundaryRadial.point, neg_zero, Real.exp_zero, ofReal_one, one_mul]⟩
  have hsoleCl (j : ι) (hj : j ≠ i) :
      site (p.1 j) ∉ closure (rightCap (n : ℝ) p a b) := by
    rw [hcl]
    rintro ⟨⟨θ, t⟩, ⟨hθ, _⟩, he⟩
    have hnorm := congrArg norm he
    rw [capParam, BoundaryRadial.norm_point (norm_site θ), norm_site, ← Real.exp_zero] at hnorm
    have hz : t * zeroRadius (n : ℝ) p θ = 0 :=
      neg_eq_zero.mp (Real.exp_injective hnorm)
    have hθj : site θ = site (p.1 j) := by
      simpa only [capParam, BoundaryRadial.point, hz, neg_zero, Real.exp_zero,
        ofReal_one, one_mul] using he
    exact hsole θ hθ j hj hθj
  have haway (θ : ℝ) (hθ : θ ∈ Icc a b) (hne : θ ≠ θi) (j : ι) :
      site (p.1 j) ≠ site θ := by
    by_cases hj : j = i
    · subst j
      intro he
      exact hne (site_injOn_argument_interval hwidth hθ ⟨hθi.1.le, hθi.2.le⟩ (he.symm.trans hsitei.symm))
    · exact (hsole θ hθ j hj).symm
  have hsubL : Ico a θi ⊆ Icc a b := fun _ h => ⟨h.1, (h.2.trans hθi.2).le⟩
  have hsubR : Ioc θi b ⊆ Icc a b := fun _ h => ⟨(hθi.1.trans h.1).le, h.2⟩
  have hmonoL := strictAntiOn_outerPhase n hn p hwidth (convex_Ico a θi) hsubL
    (fun θ hθ => haway θ (hsubL hθ) hθ.2.ne)
    (by rw [interior_Ico]; exact hnegL)
  have hmonoR := strictAntiOn_outerPhase n hn p hwidth (convex_Ioc θi b) hsubR
    (fun θ hθ => haway θ (hsubR hθ) hθ.1.ne')
    (by rw [interior_Ioc]; exact hnegR)
  have hrmem : r ∈ Icc a b := by
    rcases hr with rfl | rfl
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
  have hradius : zeroRadius (n : ℝ) p r = 0 := by
    rcases hr with rfl | rfl
    · exact ha
    · exact hb
  have hrSector : site r ∈ sector ((a + b) / 2) := by
    simpa only [site, ofReal_zero, zero_add] using
      (sector_and_rotatedLog_of_angle (x := 0) hwidth hrmem.1 hrmem.2).1
  have hrPoint : boundaryPoint (n : ℝ) p r = site r := by
    simp only [boundaryPoint, hradius, BoundaryRadial.point, neg_zero, Real.exp_zero, ofReal_one, one_mul]
  have hrNorm : ‖BoundaryRadial.diskMap (n : ℝ) p (site r)‖ = 1 := by
    rw [← hrPoint, diskMap_boundaryPoint hq p hp, norm_site]
  have hrZero : (coordinate ((a + b) / 2) n p (site r)).re = 0 :=
    (coordinate_re_eq_zero_iff n hn p hrSector).mpr
      (by simpa only [BoundaryRadial.diskMap, Complex.ofReal_natCast] using hrNorm)
  apply tendsto_rightCapInverse_at_endpoint n hn p hp i hwidth hpos hcrit hbij
    hsector hpole hsoleCl
  rw [hcl]
  exact unique_endpoint_value_of_arc_order n hn p hp i hwidth hpos ha hb hθi hsitei hr
    (fun θ hθ => hmonoL ⟨le_rfl, hθi.1⟩ ⟨hθ.1.le, hθ.2⟩ hθ.1)
    (fun θ hθ => hmonoR ⟨hθ.1, hθ.2.le⟩ ⟨hθi.2, le_rfl⟩ hθ.2)
    hrZero
def endpointRoot (y z : ℂ) : ℂ :=
  Complex.exp (Complex.log (2 * (z - y)) / 2)
theorem endpointRoot_slit {y z : ℂ} (hy : y.re = 0) (hz : z ∈ rightHalfPlane) :
    2 * (z - y) ∈ slitPlane := by
  left
  have hz' : 0 < z.re := hz
  simpa [Complex.mul_re, Complex.sub_re, hy] using (mul_pos two_pos hz' : 0 < 2 * z.re)
theorem endpointRoot_sq {y z : ℂ} (hy : y.re = 0) (hz : z ∈ rightHalfPlane) :
    endpointRoot y z ^ 2 = 2 * (z - y) := by
  rw [endpointRoot, pow_two, ← Complex.exp_add,
    show Complex.log (2 * (z - y)) / 2 + Complex.log (2 * (z - y)) / 2 =
      Complex.log (2 * (z - y)) by ring,
    exp_log (slitPlane_ne_zero (endpointRoot_slit hy hz))]
theorem endpointRoot_continuousAt {y z : ℂ} (hy : y.re = 0) (hz : z ∈ rightHalfPlane) :
    ContinuousAt (endpointRoot y) z := by
  have h : ContinuousAt (fun v : ℂ => 2 * (v - y)) z :=
    (continuousAt_id.sub continuousAt_const).const_mul _
  have hLog : ContinuousAt Complex.log (2 * (z - y)) :=
    (Complex.differentiableAt_log (endpointRoot_slit hy hz)).continuousAt
  have hComp : ContinuousAt (fun v : ℂ => Complex.log (2 * (v - y))) z :=
    ContinuousAt.comp_of_eq (f := fun v : ℂ => 2 * (v - y)) (g := Complex.log) hLog h rfl
  have hHalf : ContinuousAt (fun v : ℂ => Complex.log (2 * (v - y)) / 2) z := hComp.div_const 2
  exact ContinuousAt.comp_of_eq (f := fun v : ℂ => Complex.log (2 * (v - y)) / 2)
    (g := Complex.exp) Complex.continuous_exp.continuousAt hHalf rfl
theorem eqOn_constant_sign {S : Set ℂ} {F : ℂ → ℂ}
    (hS : IsConnected S) (hF : ContinuousOn F S)
    (hvals : ∀ z ∈ S, F z = 1 ∨ F z = -1) :
    ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ z ∈ S, F z = e := by
  letI : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS
  obtain ⟨z, hz⟩ := hS.nonempty
  let b := F z
  let A : Set S := {u | F u = b}
  let B : Set S := {u | F u = -b}
  have hFc := continuousOn_iff_continuous_restrict.mp hF
  have hA : IsClosed A := isClosed_eq hFc continuous_const
  have hB : IsClosed B := isClosed_eq hFc continuous_const
  have hcomp : Aᶜ = B := by
    ext u
    change ¬ F u = b ↔ F u = -b
    have hb : b = 1 ∨ b = -1 := hvals z hz
    rcases hb with hb | hb
    · rcases hvals u u.property with h | h
      · norm_num [hb, h]
      · norm_num [hb, h]
    · rcases hvals u u.property with h | h
      · norm_num [hb, h]
      · norm_num [hb, h]
  have hAo : IsOpen A := isClosed_compl_iff.mp (hcomp.symm ▸ hB)
  have huniv := (show IsClopen A from ⟨hA, hAo⟩).eq_univ ⟨⟨z, hz⟩, rfl⟩
  refine ⟨b, hvals z hz, fun u hu => ?_⟩
  have h := Set.mem_univ (⟨u, hu⟩ : S)
  rw [← huniv] at h
  exact h
theorem eventual_inverse_fixed_squareRoot_branch {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) {c : ℝ} {s : ℂ}
    (hs : s ∈ sector c) (hsite : ∀ i, site (p.1 i) ≠ s)
    (hzero : ContourAtomMotion.phaseDeriv n p s = 0)
    (hsimple : deriv (ContourAtomMotion.phaseDeriv n p) s ≠ 0)
    (hcenter : (coordinate c n p s).re = 0)
    {G : ℂ → ℂ} (hlim : Tendsto G (𝓝[rightHalfPlane] coordinate c n p s) (𝓝 s))
    (hG : ∀ᶠ z in 𝓝[rightHalfPlane] coordinate c n p s, coordinate c n p (G z) = z)
    (hGc : ContinuousOn G rightHalfPlane) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U 0 ∧ U 0 = s ∧ ∃ e : ℂ, (e = 1 ∨ e = -1) ∧
      ∀ᶠ z in 𝓝[rightHalfPlane] coordinate c n p s,
        G z = U (e * endpointRoot (coordinate c n p s) z) := by
  obtain ⟨t, U, ht, _, _, hU, hU0, hleft, _, heq⟩ :=
    squareRootChart_at_crossing n hn p hs hsite hzero hsimple
  let y := coordinate c n p s
  let R := endpointRoot y
  have hRne (z : ℂ) (hz : z ∈ rightHalfPlane) : R z ≠ 0 := by
    intro he
    have hsq := endpointRoot_sq hcenter hz
    change R z ^ 2 = 2 * (z - y) at hsq
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
    have hyz : z = y := sub_eq_zero.mp ((mul_eq_zero.mp hsq.symm).resolve_left two_ne_zero)
    have hh : 0 < z.re := hz
    rw [hyz, show y.re = 0 from hcenter] at hh
    exact lt_irrefl 0 hh
  have hAll : ∀ᶠ z in 𝓝[rightHalfPlane] y,
      U (t (G z)) = G z ∧ coordinate c n p (G z) - y = (t (G z))^2 / 2 ∧
      coordinate c n p (G z) = z ∧ AnalyticAt ℂ t (G z) := by
    filter_upwards [hlim.eventually hleft, hlim.eventually heq, hG,
      hlim.eventually ht.eventually_analyticAt] with z h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hAll)
  let S := Metric.ball y ε ∩ rightHalfPlane
  have hS : IsConnected S := by
    apply ((convex_ball y ε).inter (convex_halfSpace_re_gt 0)).isConnected
    refine ⟨y + (((ε / 2 : ℝ)) : ℂ), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε
    · change 0 < (y + ((ε / 2 : ℝ) : ℂ)).re
      rw [Complex.add_re, Complex.ofReal_re, show y.re = 0 from hcenter, zero_add]
      exact half_pos hε
  let Q := fun z => t (G z) / R z
  have hQc : ContinuousOn Q S := by
    intro z hz
    have hta := (hBall z hz.1 hz.2).2.2.2
    exact (hta.continuousAt.comp_continuousWithinAt ((hGc z hz.2).mono inter_subset_right)).div
      (endpointRoot_continuousAt hcenter hz.2).continuousWithinAt (hRne z hz.2)
  have hq (z : ℂ) (hz : z ∈ S) : Q z = 1 ∨ Q z = -1 := by
    obtain ⟨_, he, hGz, _⟩ := hBall z hz.1 hz.2
    have hsq : t (G z) ^ 2 = R z ^ 2 := by
      calc
        _ = 2 * (coordinate c n p (G z) - y) := by rw [he]; ring
        _ = 2 * (z - y) := by rw [hGz]
        _ = _ := (endpointRoot_sq hcenter hz.2).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
    · left
      dsimp only [Q]
      rw [heq, div_self (hRne z hz.2)]
    · right
      dsimp only [Q]
      rw [heq, neg_div, div_self (hRne z hz.2)]
  obtain ⟨e, he, hsign⟩ := eqOn_constant_sign hS hQc hq
  refine ⟨U, hU, hU0, e, he, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds y hε), self_mem_nhdsWithin] with z hzB hzR
  have hsignz := hsign z ⟨hzB, hzR⟩
  have hval : t (G z) = e * R z := (div_eq_iff (hRne z hzR)).mp hsignz
  rw [← hval]
  exact (hBall z hzB hzR).1.symm
end Krzyz.BoundaryCapMap
end Replay_BoundaryCapEndpoints
noncomputable section Replay_BoundaryHomeomorph
open Filter Set
open scoped Topology
namespace Krzyz.BoundaryClosed
open BoundaryLift BoundaryInverse
variable {ι : Type*} [Fintype ι] {q : ℝ}
def closedDomain (q : ℝ) (p : AtomMotion.Shape ι) : Set ℂ :=
  domain q p ∪ Set.range (boundaryPoint q p)
def closedDisk : Set ℂ := Metric.closedBall 0 1
theorem mem_closedDisk {z : ℂ} : z ∈ closedDisk ↔ ‖z‖ ≤ 1 := by
  simp [closedDisk, Metric.mem_closedBall]
theorem site_periodic : Function.Periodic AtomMotion.site (2 * Real.pi) := by
  intro θ
  unfold AtomMotion.site
  rw [Complex.ofReal_add, add_mul]
  have hcast : ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    rfl
  rw [hcast]
  exact Complex.exp_periodic ((θ : ℂ) * Complex.I)
theorem boundaryPoint_periodic [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    Function.Periodic (boundaryPoint q p) (2 * Real.pi) := by
  intro θ
  simp only [boundaryPoint, site_periodic θ, periodic_zeroRadius hq p hp θ]
theorem periodic_representative {A : Type*} {f : ℝ → A}
    (hf : Function.Periodic f (2 * Real.pi)) (a x : ℝ) :
    ∃ t ∈ Icc a (a + 2 * Real.pi), f t = f x := by
  let T := 2 * Real.pi
  have hT : 0 < T := mul_pos two_pos Real.pi_pos
  let m : ℤ := ⌊(x - a) / T⌋
  let t := x - (m : ℝ) * T
  have hleft : (m : ℝ) * T ≤ x - a := (le_div_iff₀ hT).mp (Int.floor_le _)
  have hright : x - a < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [t]
    linarith only [hleft]
  · rw [add_mul, one_mul] at hright
    change x - (m : ℝ) * T ≤ a + T
    linarith only [hright]
  · have hper := (hf.int_mul (-m)) x
    change f (x + ((-m : ℤ) : ℝ) * T) = f x at hper
    simpa only [t, Int.cast_neg, neg_mul, sub_eq_add_neg] using hper
theorem angle_int_shift {g : ℝ → ℝ} {T : ℝ}
    (hshift : ∀ x, g (x + T) = g x + T) (x : ℝ) (m : ℤ) :
    g (x + (m : ℝ) * T) = g x + (m : ℝ) * T := by
  have hperiod : Function.Periodic (fun t => g t - t) T := by
    intro t
    change g (t + T) - (t + T) = g t - t
    rw [hshift]
    ring
  have heq := hperiod.int_mul m x
  change g (x + (m : ℝ) * T) - (x + (m : ℝ) * T) = g x - x at heq
  linarith only [heq]
theorem surjective_boundaryAngle [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    Function.Surjective (boundaryAngle q p) := by
  intro y
  let g := boundaryAngle q p
  let T := 2 * Real.pi
  have hT : 0 < T := mul_pos two_pos Real.pi_pos
  let m : ℤ := ⌊(y - g 0) / T⌋
  have hleft : (m : ℝ) * T ≤ y - g 0 := (le_div_iff₀ hT).mp (Int.floor_le _)
  have hright : y - g 0 < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
  have hshift : g T = g 0 + T := by
    simpa only [zero_add] using boundaryAngle_add_two_pi hq p hp 0
  have hy : y - (m : ℝ) * T ∈ Icc (g 0) (g T) := by
    rw [hshift]
    rw [add_mul, one_mul] at hright
    exact ⟨by linarith only [hleft], by linarith only [hright]⟩
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hT.le
    (continuous_boundaryAngle hq p hp).continuousOn hy
  refine ⟨θ + (m : ℝ) * T, ?_⟩
  rw [angle_int_shift (boundaryAngle_add_two_pi hq p hp) θ m]
  change g θ + (m : ℝ) * T = y
  change g θ = y - (m : ℝ) * T at hθ
  rw [hθ, sub_add_cancel]
theorem boundaryPoint_eq_of_angle_collision [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) {a b : ℝ}
    (heq : AtomMotion.site (boundaryAngle q p a) = AtomMotion.site (boundaryAngle q p b)) :
    boundaryPoint q p a = boundaryPoint q p b := by
  let g := boundaryAngle q p
  change AtomMotion.site (g a) = AtomMotion.site (g b) at heq
  unfold AtomMotion.site at heq
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hcast : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hcast, ← add_mul, ← Complex.ofReal_add] at hm
  have hangle : g a = g b + (m : ℝ) * (2 * Real.pi) := by
    simpa only [Complex.mul_I_im, Complex.ofReal_re] using congrArg Complex.im hm
  have hsource : a = b + (m : ℝ) * (2 * Real.pi) := by
    apply (strictMono_boundaryAngle hq p hp).injective
    rw [angle_int_shift (boundaryAngle_add_two_pi hq p hp) b m]
    exact hangle
  rw [hsource]
  exact ((boundaryPoint_periodic hq p hp).int_mul m) b
theorem exists_boundaryPoint_image [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) {z : ℂ}
    (hz : ‖z‖ = 1) : ∃ θ : ℝ, BoundaryRadial.diskMap q p (boundaryPoint q p θ) = z := by
  obtain ⟨θ, hθ⟩ := surjective_boundaryAngle hq p hp z.arg
  have htarget : AtomMotion.site z.arg = z := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul, ← AtomMotion.site] at hpolar
  refine ⟨θ, ?_⟩
  rw [diskMap_boundaryPoint hq p hp θ, hθ, htarget]
def radialParam (q : ℝ) (p : AtomMotion.Shape ι) (v : ℝ × ℝ) : ℂ :=
  (v.1 : ℂ) * boundaryPoint q p v.2
theorem radialParam_eq_point (q : ℝ) (p : AtomMotion.Shape ι) (θ : ℝ) {r : ℝ}
    (hr : 0 < r) :
    radialParam q p (r, θ) =
      BoundaryRadial.point (AtomMotion.site θ) (zeroRadius q p θ - Real.log r) := by
  unfold radialParam boundaryPoint BoundaryRadial.point
  rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hr, Complex.ofReal_mul, mul_assoc]
theorem zero_mem_domain (q : ℝ) (p : AtomMotion.Shape ι) :
    0 ∈ domain q p := by
  exact ⟨zero_mem_disk, by simpa only [BoundaryRadial.diskMap, zero_mul] using zero_mem_disk⟩
theorem radialParam_mem_domain [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) (hlt : r < 1) :
    radialParam q p (r, θ) ∈ domain q p := by
  rcases hr.eq_or_lt with hrzero | hrpos
  · simp only [← hrzero, radialParam, Complex.ofReal_zero, zero_mul]
    exact zero_mem_domain q p
  · let s := zeroRadius q p θ - Real.log r
    have hsρ : zeroRadius q p θ < s := by
      have hlog := Real.log_neg hrpos hlt
      dsimp only [s]
      linarith only [hlog]
    have hs : 0 < s := (zeroRadius_nonneg q p θ).trans_lt hsρ
    rw [radialParam_eq_point q p θ hrpos]
    change BoundaryRadial.point (AtomMotion.site θ) s ∈ disk ∧
      BoundaryRadial.diskMap q p (BoundaryRadial.point (AtomMotion.site θ) s) ∈ disk
    constructor
    · rw [mem_disk, BoundaryRadial.norm_point (AtomMotion.norm_site θ), Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr hs
    · rw [diskMap_point_eq_point, mem_disk, BoundaryRadial.norm_point (AtomMotion.norm_site _),
        Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr ((radial_pos_iff_zeroRadius_lt hq p hp θ hs).mpr hsρ)
theorem exists_radialParam_of_mem_domain [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) {z : ℂ}
    (hz : z ∈ domain q p) :
    ∃ v ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi, radialParam q p v = z := by
  by_cases hzero : z = 0
  · refine ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨?_, Real.pi_pos.le⟩⟩, ?_⟩
    · exact neg_nonpos.mpr Real.pi_pos.le
    · simp only [radialParam, Complex.ofReal_zero, zero_mul, hzero]
  · let θ := z.arg
    let s := -Real.log ‖z‖
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hzero
    have hs : 0 < s := neg_pos.mpr (Real.log_neg hn (mem_disk.mp hz.1))
    have hzpolar : BoundaryRadial.point (AtomMotion.site θ) s = z := by
      unfold BoundaryRadial.point AtomMotion.site s θ
      rw [neg_neg, Real.exp_log hn]
      exact Complex.norm_mul_exp_arg_mul_I z
    have h2 := hz.2
    rw [← hzpolar, diskMap_point_eq_point, mem_disk,
      BoundaryRadial.norm_point (AtomMotion.norm_site _), Real.exp_lt_one_iff] at h2
    have hsρ := (radial_pos_iff_zeroRadius_lt hq p hp θ hs).mp (neg_lt_zero.mp h2)
    let r := Real.exp (zeroRadius q p θ - s)
    have hr : 0 < r := Real.exp_pos _
    have hrlt : r < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hsρ)
    refine ⟨(r, θ), ⟨⟨hr.le, hrlt.le⟩, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩⟩, ?_⟩
    rwa [radialParam_eq_point q p θ hr, show Real.log r = zeroRadius q p θ - s from Real.log_exp _,
      sub_sub_cancel]
theorem closedDomain_eq_parametrized [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    closedDomain q p =
      radialParam q p '' (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) := by
  ext z
  constructor
  · rintro (hinside | ⟨θ, rfl⟩)
    · exact exists_radialParam_of_mem_domain hq p hp hinside
    · obtain ⟨s, hs, hrepr⟩ :=
        periodic_representative (boundaryPoint_periodic hq p hp) (-Real.pi) θ
      have hright : -Real.pi + 2 * Real.pi = Real.pi := by ring
      rw [hright] at hs
      refine ⟨(1, s), ⟨⟨zero_le_one, le_rfl⟩, hs⟩, ?_⟩
      simpa only [radialParam, Complex.ofReal_one, one_mul] using hrepr
  · rintro ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
    rcases hr.2.eq_or_lt with heq | hlt
    · right
      change r = 1 at heq
      exact ⟨θ, by simp only [radialParam, heq, Complex.ofReal_one, one_mul]⟩
    · exact Or.inl (radialParam_mem_domain hq p hp θ hr.1 hlt)
theorem isCompact_closedDomain [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    IsCompact (closedDomain q p) := by
  rw [closedDomain_eq_parametrized hq p hp]
  have hcont : Continuous (radialParam q p) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      ((continuous_boundaryPoint hq p hp).comp continuous_snd)
  exact (isCompact_Icc.prod isCompact_Icc).image hcont
theorem closedDomain_ne_site [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) {z : ℂ}
    (hz : z ∈ closedDomain q p) (i : ι) : z ≠ AtomMotion.site (p.1 i) := by
  rcases hz with hd | ⟨θ, rfl⟩
  · intro heq
    have hnorm := mem_disk.mp hd.1
    rw [heq, AtomMotion.norm_site] at hnorm
    exact lt_irrefl 1 hnorm
  · exact boundaryPoint_ne_site hq p hp θ i
theorem continuousOn_diskMap_closedDomain [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    ContinuousOn (BoundaryRadial.diskMap q p) (closedDomain q p) := by
  intro z hz
  have hH : DifferentiableAt ℂ (AtomMotion.exponent p) z := by
    unfold AtomMotion.exponent
    apply DifferentiableAt.fun_sum
    intro i _
    unfold AtomMotion.kernel
    exact (differentiableAt_const _).mul
      (((differentiableAt_const _).add differentiableAt_id).div
        ((differentiableAt_const _).sub differentiableAt_id)
        (sub_ne_zero.mpr (closedDomain_ne_site hq p hp hz i).symm))
  exact (differentiableAt_id.mul
    (hH.div_const (q : ℂ)).cexp).continuousAt.continuousWithinAt
theorem bijOn_diskMap_closedDomain [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    Set.BijOn (BoundaryRadial.diskMap q p) (closedDomain q p) closedDisk := by
  have hInterior := bijOn_diskMap hq p hp
  have himage (θ : ℝ) : ‖BoundaryRadial.diskMap q p (boundaryPoint q p θ)‖ = 1 := by
    rw [diskMap_boundaryPoint hq p hp θ, AtomMotion.norm_site]
  have hinside {z : ℂ} (hz : z ∈ closedDomain q p) (himg : BoundaryRadial.diskMap q p z ∈ disk) :
      z ∈ domain q p := by
    rcases hz with hd | ⟨θ, rfl⟩
    · exact hd
    · exact ((mem_disk.mp himg).ne (himage θ)).elim
  refine ⟨?_, ?_, ?_⟩
  · rintro z (hd | ⟨θ, rfl⟩)
    · exact mem_closedDisk.mpr (mem_disk.mp hd.2).le
    · exact mem_closedDisk.mpr (himage θ).le
  · intro z hz w hw hzw
    by_cases hlt : BoundaryRadial.diskMap q p z ∈ disk
    · exact hInterior.injOn (hinside hz hlt) (hinside hw (hzw ▸ hlt)) hzw
    · rcases hz with hd | ⟨a, rfl⟩
      · exact (hlt hd.2).elim
      rcases hw with hd | ⟨b, rfl⟩
      · exact (hlt (hzw.symm ▸ hd.2)).elim
      · apply boundaryPoint_eq_of_angle_collision hq p hp
        rwa [← diskMap_boundaryPoint hq p hp a, ← diskMap_boundaryPoint hq p hp b]
  · intro z hz
    rcases (mem_closedDisk.mp hz).eq_or_lt with heq | hlt
    · obtain ⟨θ, hθ⟩ := exists_boundaryPoint_image hq p hp heq
      exact ⟨boundaryPoint q p θ, Or.inr ⟨θ, rfl⟩, hθ⟩
    · obtain ⟨w, hw, hwz⟩ := hInterior.surjOn (mem_disk.mpr hlt)
      exact ⟨w, Or.inl hw, hwz⟩
def closedDomainHomeomorph [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    closedDomain q p ≃ₜ closedDisk := by
  letI : CompactSpace (closedDomain q p) := isCompact_iff_compactSpace.mp (isCompact_closedDomain hq p hp)
  let hb := bijOn_diskMap_closedDomain hq p hp
  let e := Set.BijOn.equiv (BoundaryRadial.diskMap q p) hb
  have he : Continuous e := (continuousOn_diskMap_closedDomain hq p hp).mapsToRestrict hb.mapsTo
  exact he.homeoOfEquivCompactToT2
@[simp] theorem closedDomainHomeomorph_apply [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (w : closedDomain q p) :
    ((closedDomainHomeomorph hq p hp w : closedDisk) : ℂ) = BoundaryRadial.diskMap q p w := rfl
def closedInverse [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ closedDisk then
    ((closedDomainHomeomorph hq p hp).symm ⟨z, hz⟩ : closedDomain q p) else 0
theorem continuousOn_closedInverse [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    ContinuousOn (closedInverse hq p hp) closedDisk := by
  rw [continuousOn_iff_continuous_restrict]
  have he : Continuous (fun z : closedDisk =>
      ((closedDomainHomeomorph hq p hp).symm z : closedDomain q p).val) :=
    continuous_subtype_val.comp (closedDomainHomeomorph hq p hp).symm.continuous
  refine he.congr fun z => ?_
  change _ = closedInverse hq p hp z
  simp only [closedInverse, dif_pos z.2]
theorem closedInverse_diskMap [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {w : ℂ} (hw : w ∈ closedDomain q p) :
    closedInverse hq p hp (BoundaryRadial.diskMap q p w) = w := by
  classical
  let x : closedDomain q p := ⟨w, hw⟩
  have hmem := (bijOn_diskMap_closedDomain hq p hp).mapsTo hw
  have he : closedDomainHomeomorph hq p hp x = ⟨BoundaryRadial.diskMap q p w, hmem⟩ :=
    Subtype.ext (closedDomainHomeomorph_apply hq p hp x)
  rw [closedInverse, dif_pos hmem, ← he, Homeomorph.symm_apply_apply]
theorem closedInverse_eq_diskInverse [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    Set.EqOn (closedInverse hq p hp) (diskInverse hq p hp) disk := by
  intro z hz
  obtain ⟨hw, heq⟩ := diskInverse_spec hq p hp hz
  calc
    closedInverse hq p hp z =
        closedInverse hq p hp (BoundaryRadial.diskMap q p (diskInverse hq p hp z)) :=
      congrArg (closedInverse hq p hp) heq.symm
    _ = diskInverse hq p hp z := closedInverse_diskMap hq p hp (Or.inl hw)
theorem closedInverse_spec [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i)
    {z : ℂ} (hz : z ∈ closedDisk) :
    closedInverse hq p hp z ∈ closedDomain q p ∧
      BoundaryRadial.diskMap q p (closedInverse hq p hp z) = z := by
  classical
  let x : closedDisk := ⟨z, hz⟩
  let e := closedDomainHomeomorph hq p hp
  rw [closedInverse, dif_pos hz]
  refine ⟨(e.symm x).2, ?_⟩
  calc
    BoundaryRadial.diskMap q p (e.symm x) = (e (e.symm x) : ℂ) :=
      (closedDomainHomeomorph_apply hq p hp (e.symm x)).symm
    _ = z := congrArg (fun u : closedDisk => u.val) (e.apply_symm_apply x)
theorem closedInverse_zero [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    closedInverse hq p hp 0 = 0 := by
  simpa only [BoundaryRadial.diskMap, zero_mul] using
    closedInverse_diskMap hq p hp (Or.inl (zero_mem_domain q p))
theorem differentiableOn_closedInverse [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    DifferentiableOn ℂ (closedInverse hq p hp) disk :=
  (differentiableOn_diskInverse hq p hp).congr (closedInverse_eq_diskInverse hq p hp)
theorem closedInverse_on_boundary [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ) :
    closedInverse hq p hp (AtomMotion.site (boundaryAngle q p θ)) = boundaryPoint q p θ := by
  rw [← diskMap_boundaryPoint hq p hp θ]
  exact closedInverse_diskMap hq p hp (Or.inr ⟨θ, rfl⟩)
end Krzyz.BoundaryClosed
end Replay_BoundaryHomeomorph
noncomputable section Replay_BoundaryCoefficient
open Filter Set Krzyz.FixedContour
open scoped BigOperators Topology
namespace Krzyz.BoundaryCoefficient
theorem coeff_congr {F G : ℂ → ℂ} (h : F =ᶠ[𝓝 0] G) (n : ℕ) :
    coeff n F = coeff n G := by
  unfold coeff
  rw [h.iteratedDeriv_eq n]
theorem coeff_zero (F : ℂ → ℂ) : coeff 0 F = F 0 := by simp [coeff]
theorem coeff_add {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (n : ℕ) : coeff n (fun z => F z + G z) = coeff n F + coeff n G := by
  unfold coeff
  rw [iteratedDeriv_fun_add hF.contDiffAt hG.contDiffAt, add_div]
theorem coeff_sub {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (n : ℕ) : coeff n (fun z => F z - G z) = coeff n F - coeff n G := by
  unfold coeff
  rw [iteratedDeriv_fun_sub hF.contDiffAt hG.contDiffAt, sub_div]
theorem coeff_const_mul (c : ℂ) (F : ℂ → ℂ) (n : ℕ) :
    coeff n (fun z => c * F z) = c * coeff n F := by
  simp only [coeff, iteratedDeriv_const_mul_field, mul_div_assoc]
theorem coeff_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) (n : ℕ) :
    coeff n (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, coeff n (F i) := by
  unfold coeff
  rw [iteratedDeriv_fun_sum (fun i hi => (hF i hi).contDiffAt), Finset.sum_div]
theorem formalTaylor_coeff (F : ℂ → ℂ) (n : ℕ) :
    (formalTaylor F 0).coeff (n : ℤ) = coeff n F := by
  simp only [formalTaylor, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk, coeff]
theorem formalTaylor_monomial (k : ℕ) :
    formalTaylor (fun z : ℂ => z ^ k) 0 = HahnSeries.single (k : ℤ) (1 : ℂ) := by
  ext j
  by_cases hj : 0 ≤ j
  · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [formalTaylor_coeff, coeff, iteratedDeriv_fun_pow_zero, HahnSeries.coeff_single]
    by_cases h : l = k
    · subst l
      simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    · have hcast : (l : ℤ) ≠ (k : ℤ) := by exact_mod_cast h
      simp [h, hcast]
  · have hneg : j < 0 := lt_of_not_ge hj
    have hneq : j ≠ (k : ℤ) := by omega
    rw [HahnSeries.coeff_single_of_ne hneq]
    exact (AnalyticLaurent.formalTaylor_regular (fun z : ℂ => z ^ k) 0) j hneg
theorem coeff_monomial_mul {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (k n : ℕ) :
    coeff n (fun z => z ^ k * F z) = if k ≤ n then coeff (n - k) F else 0 := by
  have hpow : AnalyticAt ℂ (fun z : ℂ => z ^ k) 0 := analyticAt_id.pow k
  rw [← formalTaylor_coeff,
    AnalyticLaurent.formalTaylor_mul hpow hF,
    formalTaylor_monomial, HahnSeries.coeff_single_mul, one_mul]
  split
  · rename_i h
    rw [← Int.ofNat_sub h, formalTaylor_coeff]
  · rename_i h
    exact (AnalyticLaurent.formalTaylor_regular F 0) _ (by omega)
theorem coeff_deriv_succ (m : ℕ) (F : ℂ → ℂ) :
    coeff m (deriv F) = ((m + 1 : ℕ) : ℂ) * coeff (m + 1) F := by
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hm' : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  unfold coeff
  rw [← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
  field_simp [hm, hm']
theorem coeff_coordinate_deriv {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    {n : ℕ} (hn : 0 < n) :
    coeff n (fun z => z * deriv F z) = (n : ℂ) * coeff n F := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  calc
    _ = coeff k (deriv F) := by
      have hs : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      simpa only [pow_one, if_pos hs, Nat.add_sub_cancel] using
        coeff_monomial_mul hF.deriv 1 (k + 1)
    _ = _ := coeff_deriv_succ k F
def expFactor (H : ℂ → ℂ) (n m : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-(m : ℂ) * (H z / (n : ℂ)))
def diskDerivativeFactor (H : ℂ → ℂ) (n m : ℕ) (z : ℂ) : ℂ :=
  (1 + z * (deriv H z / (n : ℂ))) * expFactor H n m z
def localMap (H : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  z * Complex.exp (H z / (n : ℂ))
theorem analyticAt_expFactor {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) (n m : ℕ) :
    AnalyticAt ℂ (expFactor H n m) 0 :=
  (analyticAt_const.mul hH.div_const).cexp'
theorem analyticAt_diskDerivativeFactor {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) (n m : ℕ) :
    AnalyticAt ℂ (diskDerivativeFactor H n m) 0 :=
  (analyticAt_const.add (analyticAt_id.mul hH.deriv.div_const)).mul (analyticAt_expFactor hH n m)
theorem analyticAt_localMap {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) (n : ℕ) :
    AnalyticAt ℂ (localMap H n) 0 :=
  analyticAt_id.mul hH.div_const.cexp'
theorem localMap_zero (H : ℂ → ℂ) (n : ℕ) : localMap H n 0 = 0 := by
  simp only [localMap, zero_mul]
theorem expFactor_at_degree (H : ℂ → ℂ) {n : ℕ} (hn : 0 < n) (z : ℂ) :
    expFactor H n n z = Complex.exp (-H z) := by
  have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold expFactor
  congr 1
  field_simp [hc]
theorem coeff_diskDerivativeFactor_positive {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : coeff m (diskDerivativeFactor H n m) = 0 := by
  let L := expFactor H n m
  have hL : AnalyticAt ℂ L 0 := analyticAt_expFactor hH n m
  have hN : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hM : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have he : diskDerivativeFactor H n m =ᶠ[𝓝 0]
      fun z => L z - (m : ℂ)⁻¹ * (z * deriv L z) := by
    filter_upwards [hH.eventually_analyticAt] with z hz
    have hderiv : HasDerivAt L (L z * (-(m : ℂ) * (deriv H z / (n : ℂ)))) z :=
      (hz.differentiableAt.hasDerivAt.div_const (n : ℂ) |>.const_mul (-(m : ℂ))).cexp
    change diskDerivativeFactor H n m z = L z - (m : ℂ)⁻¹ * (z * deriv L z)
    rw [hderiv.deriv]
    change (1 + z * (deriv H z / (n : ℂ))) * L z =
      L z - (m : ℂ)⁻¹ * (z * (L z * (-(m : ℂ) * (deriv H z / (n : ℂ)))))
    field_simp [hM, hN]
    ring
  have hG : AnalyticAt ℂ (fun z => (m : ℂ)⁻¹ * (z * deriv L z)) 0 :=
    analyticAt_const.mul (analyticAt_id.mul hL.deriv)
  rw [coeff_congr he, coeff_sub hL hG,
    coeff_const_mul, coeff_coordinate_deriv hL hm, ← mul_assoc, inv_mul_cancel₀ hM,
    one_mul, sub_self]
theorem coeff_diskDerivativeFactor_zero (H : ℂ → ℂ) (n : ℕ) :
    coeff 0 (diskDerivativeFactor H n 0) = 1 := by
  rw [coeff_zero]
  simp only [diskDerivativeFactor, expFactor, Nat.cast_zero, neg_zero, zero_mul, add_zero,
    Complex.exp_zero, mul_one]
theorem localMap_pow_mul_diskDerivativeFactor (H : ℂ → ℂ) {n j : ℕ}
    (hj : j ≤ n) (z : ℂ) :
    localMap H n z ^ j * diskDerivativeFactor H n n z =
      z ^ j * diskDerivativeFactor H n (n - j) z := by
  let x := H z / (n : ℂ)
  have hexp : Complex.exp x ^ j * Complex.exp (-(n : ℂ) * x) =
      Complex.exp (-((n - j : ℕ) : ℂ) * x) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, Nat.cast_sub hj]
    congr 1
    ring
  have hsplit : localMap H n z ^ j = z ^ j * Complex.exp x ^ j := mul_pow _ _ _
  rw [hsplit]
  unfold diskDerivativeFactor
  change (z ^ j * Complex.exp x ^ j) *
      ((1 + z * (deriv H z / (n : ℂ))) * Complex.exp (-(n : ℂ) * x)) =
    z ^ j * ((1 + z * (deriv H z / (n : ℂ))) * Complex.exp (-((n - j : ℕ) : ℂ) * x))
  calc
    _ = z ^ j * ((1 + z * (deriv H z / (n : ℂ))) *
        (Complex.exp x ^ j * Complex.exp (-(n : ℂ) * x))) := by ac_rfl
    _ = _ := by rw [hexp]
theorem coeff_taylor_summand {H B : ℂ → ℂ} (hH : AnalyticAt ℂ H 0)
    {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    coeff n (fun z => coeff j B * (z ^ j * diskDerivativeFactor H n (n - j) z)) =
      if j = n then coeff n B else 0 := by
  rw [coeff_const_mul, coeff_monomial_mul (analyticAt_diskDerivativeFactor hH n (n-j)), if_pos hj]
  by_cases he : j = n
  · subst j
    simp only [Nat.sub_self, if_true, coeff_diskDerivativeFactor_zero, mul_one]
  · rw [if_neg he, coeff_diskDerivativeFactor_positive hH hn
      (Nat.sub_pos_of_lt (lt_of_le_of_ne hj he)), mul_zero]
theorem coeff_pullback_eq {H B : ℂ → ℂ} (hH : AnalyticAt ℂ H 0)
    (hB : AnalyticAt ℂ B 0) {n : ℕ} (hn : 0 < n)
    (hcompose : (fun z => B (localMap H n z)) =ᶠ[𝓝 0] H) :
    coeff n (fun z => H z * diskDerivativeFactor H n n z) = coeff n B := by
  obtain ⟨R, hR, htaylor⟩ := hB.exists_eq_sum_add_pow_mul (n + 1)
  have htaylor' (u : ℂ) :
      B u = (∑ j ∈ Finset.range (n + 1), coeff j B * u ^ j) + u ^ (n + 1) * R u := by
    simpa only [coeff, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using htaylor u
  let T := fun j z => coeff j B * (z ^ j * diskDerivativeFactor H n (n - j) z)
  let U := fun z => Complex.exp (H z / (n : ℂ)) ^ (n + 1) *
    (R (localMap H n z) * diskDerivativeFactor H n n z)
  have hU : AnalyticAt ℂ U 0 := by
    have hR0 : AnalyticAt ℂ R (localMap H n 0) := by rwa [localMap_zero]
    have hRcomp : AnalyticAt ℂ (fun z => R (localMap H n z)) 0 :=
      AnalyticAt.comp (g := R) (f := localMap H n) hR0 (analyticAt_localMap hH n)
    exact (hH.div_const.cexp'.pow (n+1)).mul
      (hRcomp.mul (analyticAt_diskDerivativeFactor hH n n))
  have hT (j : ℕ) : AnalyticAt ℂ (T j) 0 :=
    analyticAt_const.mul ((analyticAt_id.pow j).mul (analyticAt_diskDerivativeFactor hH n (n-j)))
  have he : (fun z => H z * diskDerivativeFactor H n n z) =ᶠ[𝓝 0]
      fun z => (∑ j ∈ Finset.range (n + 1), T j z) + z ^ (n + 1) * U z := by
    filter_upwards [hcompose] with z hz
    rw [← hz, htaylor' (localMap H n z), add_mul, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      change (coeff j B * localMap H n z ^ j) * diskDerivativeFactor H n n z = T j z
      rw [mul_assoc, localMap_pow_mul_diskDerivativeFactor H (by
        have hm := Finset.mem_range.mp hj
        omega)]
    · have hpow : localMap H n z ^ (n + 1) =
          z ^ (n + 1) * Complex.exp (H z / (n : ℂ)) ^ (n + 1) := mul_pow _ _ _
      rw [hpow]
      dsimp only [U]
      ring
  have hV : AnalyticAt ℂ (fun z => z ^ (n + 1) * U z) 0 :=
    (analyticAt_id.pow (n + 1)).mul hU
  rw [coeff_congr he, coeff_add (Finset.analyticAt_fun_sum _ (fun j _ => hT j)) hV,
    coeff_sum _ T (fun j _ => hT j), coeff_monomial_mul hU,
    if_neg (by omega : ¬ n + 1 ≤ n), add_zero]
  calc
    _ = ∑ j ∈ Finset.range (n + 1), if j = n then coeff n B else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      exact coeff_taylor_summand hH hn (by
        have hm := Finset.mem_range.mp hj
        omega)
    _ = _ := Finset.sum_ite_eq_of_mem' _ _ _ (Finset.mem_range.mpr (Nat.lt_succ_self n))
theorem coeff_diskDerivativeFactor_eq_neg {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0)
    {n : ℕ} (hn : 0 < n) :
    coeff n (fun z => H z * diskDerivativeFactor H n n z) =
      -coeff n (fun z => Complex.exp (-H z)) := by
  let f := fun z => Complex.exp (-H z)
  let h := fun z => H z * f z
  have hf : AnalyticAt ℂ f 0 := hH.neg.cexp'
  have hh : AnalyticAt ℂ h 0 := hH.mul hf
  have hN : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have he : (fun z => H z * diskDerivativeFactor H n n z) =ᶠ[𝓝 0] fun z =>
      (h z - (n : ℂ)⁻¹ * (z * deriv h z)) - (n : ℂ)⁻¹ * (z * deriv f z) := by
    filter_upwards [hH.eventually_analyticAt] with z hz
    have hhd := hz.differentiableAt.hasDerivAt
    have hfd : HasDerivAt f (f z * (-deriv H z)) z := hhd.neg.cexp
    have hprod : HasDerivAt h (deriv H z * f z + H z * (f z * (-deriv H z))) z :=
      hhd.fun_mul hfd
    change H z * diskDerivativeFactor H n n z =
      (h z - (n : ℂ)⁻¹ * (z * deriv h z)) - (n : ℂ)⁻¹ * (z * deriv f z)
    rw [diskDerivativeFactor, expFactor_at_degree H hn z, hprod.deriv, hfd.deriv]
    change H z * ((1 + z * (deriv H z / (n : ℂ))) * f z) =
      (H z * f z - (n : ℂ)⁻¹ * (z * (deriv H z * f z + H z * (f z * (-deriv H z))))) -
        (n : ℂ)⁻¹ * (z * (f z * (-deriv H z)))
    field_simp [hN]
    ring
  have hC (G : ℂ → ℂ) (hG : AnalyticAt ℂ G 0) :
      AnalyticAt ℂ (fun z => (n : ℂ)⁻¹ * (z * deriv G z)) 0 :=
    analyticAt_const.mul (analyticAt_id.mul hG.deriv)
  have hcoef (G : ℂ → ℂ) (hG : AnalyticAt ℂ G 0) :
      coeff n (fun z => (n : ℂ)⁻¹ * (z * deriv G z)) = coeff n G := by
    rw [coeff_const_mul, coeff_coordinate_deriv hG hn, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  have hmid : AnalyticAt ℂ (fun z => h z - (n : ℂ)⁻¹ * (z * deriv h z)) 0 :=
    hh.sub (hC h hh)
  rw [coeff_congr he, coeff_sub hmid (hC f hf), coeff_sub hh (hC h hh),
    hcoef h hh, hcoef f hf, sub_self, zero_sub]
theorem coeff_log_composed_inverse {H ψ : ℂ → ℂ} {n : ℕ} (hn : 0 < n)
    (hH : AnalyticAt ℂ H 0) (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = 0)
    (hleft : (fun z => ψ (z * Complex.exp (H z / (n : ℂ)))) =ᶠ[𝓝 0] id) :
    coeff n (fun z => H (ψ z)) = -coeff n (fun z => Complex.exp (-H z)) := by
  have hH0 : AnalyticAt ℂ H (ψ 0) := by rwa [hψ0]
  have hB : AnalyticAt ℂ (fun z => H (ψ z)) 0 :=
    AnalyticAt.comp (g := H) (f := ψ) hH0 hψ
  have hcompose : (fun z => H (ψ (localMap H n z))) =ᶠ[𝓝 0] H := by
    filter_upwards [hleft] with z hz
    exact congrArg H hz
  exact (coeff_pullback_eq hH hB hn hcompose).symm.trans
    (coeff_diskDerivativeFactor_eq_neg hH hn)
theorem analyticAt_atomicExponent {ι : Type*} [Fintype ι]
    (p : AtomMotion.Shape ι) {z : ℂ} (hz : z ∈ disk) :
    AnalyticAt ℂ (AtomMotion.exponent p) z := by
  unfold AtomMotion.exponent
  apply Finset.analyticAt_fun_sum
  intro i _
  have hd : AtomMotion.site (p.1 i) - z ≠ 0 := by
    intro h
    have hnorm := mem_disk.mp hz
    rw [← sub_eq_zero.mp h, AtomMotion.norm_site] at hnorm
    exact lt_irrefl 1 hnorm
  unfold AtomMotion.kernel
  exact analyticAt_const.mul ((analyticAt_const.add analyticAt_id).div
    (analyticAt_const.sub analyticAt_id) hd)
theorem diskMap_zero {ι : Type*} [Fintype ι] (q : ℝ) (p : AtomMotion.Shape ι) :
    BoundaryRadial.diskMap q p 0 = 0 := by
  simp only [BoundaryRadial.diskMap, zero_mul]
theorem eventually_mem_domain_at_zero {ι : Type*} [Fintype ι]
    (q : ℝ) (p : AtomMotion.Shape ι) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ BoundaryInverse.domain q p := by
  have hopen : IsOpen disk := Metric.isOpen_ball
  have hd : ∀ᶠ z : ℂ in 𝓝 0, z ∈ disk := hopen.mem_nhds zero_mem_disk
  have himage : BoundaryRadial.diskMap q p 0 ∈ disk := by
    rw [diskMap_zero]
    exact zero_mem_disk
  have hcont := (BoundaryInverse.differentiableAt_diskMap q p zero_mem_disk).continuousAt
  have hmap := hcont.tendsto.eventually (hopen.mem_nhds himage)
  exact hd.and hmap
theorem diskInverse_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    BoundaryInverse.diskInverse hq p hp 0 = 0 := by
  have hmem : (0 : ℂ) ∈ BoundaryInverse.domain q p := by
    exact ⟨zero_mem_disk, by rw [diskMap_zero]; exact zero_mem_disk⟩
  have h := BoundaryInverse.diskInverse_diskMap hq p hp hmem
  rwa [diskMap_zero] at h
theorem coeff_atomic_log_composed_inverse {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} (hn : 0 < n) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    coeff n (fun z => AtomMotion.exponent p
      (BoundaryInverse.diskInverse (q := (n : ℝ)) (Nat.cast_pos.mpr hn) p hp z)) =
      -coeff n (AtomMotion.diskFunction p) := by
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let ψ := BoundaryInverse.diskInverse hq p hp
  have hopen : IsOpen disk := Metric.isOpen_ball
  have hψ : AnalyticAt ℂ ψ 0 :=
    (BoundaryInverse.differentiableOn_diskInverse hq p hp).analyticAt (hopen.mem_nhds zero_mem_disk)
  have hleft : (fun z => ψ (z * Complex.exp (AtomMotion.exponent p z / (n : ℂ)))) =ᶠ[𝓝 0] id := by
    filter_upwards [eventually_mem_domain_at_zero (n : ℝ) p] with z hz
    change ψ (z * Complex.exp (AtomMotion.exponent p z / (n : ℂ))) = z
    simpa only [BoundaryRadial.diskMap, Complex.ofReal_natCast] using
      BoundaryInverse.diskInverse_diskMap hq p hp hz
  exact coeff_log_composed_inverse hn (analyticAt_atomicExponent p zero_mem_disk) hψ
    (diskInverse_zero hq p hp) hleft
def oneRootGrid : AtomMotion.Shape (Fin 1) := (fun _ => Real.pi, fun _ => 1)
end Krzyz.BoundaryCoefficient
end Replay_BoundaryCoefficient
noncomputable section Replay_BoundaryTrace
open Filter Set MeasureTheory
open scoped BigOperators ComplexConjugate Topology
namespace Krzyz.BoundaryTrace
open BoundaryClosed
variable {ι : Type*} [Fintype ι] {q : ℝ}
def logOnClosedDisk [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (z : ℂ) : ℂ :=
  AtomMotion.exponent p (closedInverse hq p hp z)
def logTrace [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ) : ℝ :=
  (logOnClosedDisk hq p hp (AtomMotion.site θ)).re
theorem continuous_site : Continuous AtomMotion.site := by
  unfold AtomMotion.site
  exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
theorem analyticAt_exponent_of_away (p : AtomMotion.Shape ι) {z : ℂ}
    (haway : ∀ i, z ≠ AtomMotion.site (p.1 i)) :
    AnalyticAt ℂ (AtomMotion.exponent p) z := by
  unfold AtomMotion.exponent
  apply Finset.analyticAt_fun_sum
  intro i _
  unfold AtomMotion.kernel
  exact analyticAt_const.mul ((analyticAt_const.add analyticAt_id).div
    (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr (haway i).symm))
theorem continuousOn_logOnClosedDisk [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    ContinuousOn (logOnClosedDisk hq p hp) closedDisk := by
  have hH : ContinuousOn (AtomMotion.exponent p) (closedDomain q p) := by
    intro z hz
    exact (analyticAt_exponent_of_away p (closedDomain_ne_site hq p hp hz)).continuousAt.continuousWithinAt
  exact hH.comp' (continuousOn_closedInverse hq p hp) fun _ hz => (closedInverse_spec hq p hp hz).1
theorem differentiableOn_logOnClosedDisk [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    DifferentiableOn ℂ (logOnClosedDisk hq p hp) disk := by
  intro z hz
  have hψ := (differentiableOn_closedInverse hq p hp) z hz
  have hspec := closedInverse_spec hq p hp (mem_closedDisk.mpr (mem_disk.mp hz).le)
  have hH := analyticAt_exponent_of_away p (closedDomain_ne_site hq p hp hspec.1)
  exact hH.differentiableAt.comp_differentiableWithinAt z hψ
theorem diffContOnCl_logOnClosedDisk [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    DiffContOnCl ℂ (logOnClosedDisk hq p hp) disk := by
  refine ⟨differentiableOn_logOnClosedDisk hq p hp, ?_⟩
  have heq : closure disk = closedDisk := closure_ball (0 : ℂ) one_ne_zero
  rw [heq]
  exact continuousOn_logOnClosedDisk hq p hp
theorem continuous_logTrace [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    Continuous (logTrace hq p hp) := by
  have hin (θ : ℝ) : AtomMotion.site θ ∈ closedDisk :=
    mem_closedDisk.mpr (AtomMotion.norm_site θ).le
  exact Complex.continuous_re.comp
    ((continuousOn_logOnClosedDisk hq p hp).comp_continuous continuous_site hin)
theorem logTrace_eq_radial_log [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ) :
    logTrace hq p hp θ = -q * Real.log ‖closedInverse hq p hp (AtomMotion.site θ)‖ := by
  let w := closedInverse hq p hp (AtomMotion.site θ)
  have hin : AtomMotion.site θ ∈ closedDisk := mem_closedDisk.mpr (AtomMotion.norm_site θ).le
  have hJ : BoundaryRadial.diskMap q p w = AtomMotion.site θ :=
    (closedInverse_spec hq p hp hin).2
  have hnorm := congrArg norm hJ
  rw [BoundaryRadial.diskMap, norm_mul, Complex.norm_exp, Complex.div_ofReal_re,
    AtomMotion.norm_site] at hnorm
  have hn : ‖w‖ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hnorm
    exact zero_ne_one hnorm
  have hlog := congrArg Real.log hnorm
  rw [Real.log_mul hn (Real.exp_pos _).ne', Real.log_exp, Real.log_one] at hlog
  change (AtomMotion.exponent p w).re = -q * Real.log ‖w‖
  have he : (AtomMotion.exponent p w).re / q = -Real.log ‖w‖ := by linarith only [hlog]
  rw [(div_eq_iff hq.ne').mp he]
  ring
theorem logTrace_at_boundaryPoint [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ) :
    logTrace hq p hp (boundaryAngle q p θ) = q * zeroRadius q p θ := by
  rw [logTrace_eq_radial_log hq p hp, closedInverse_on_boundary hq p hp, boundaryPoint,
    BoundaryRadial.norm_point (AtomMotion.norm_site θ), Real.log_exp]
  ring
theorem logOnClosedDisk_zero [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    logOnClosedDisk hq p hp 0 = ((∑ i, p.2 i : ℝ) : ℂ) := by
  rw [logOnClosedDisk, closedInverse_zero hq p hp, AtomMotion.exponent, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hn : AtomMotion.site (p.1 i) ≠ 0 := by
    intro h
    have hsite := AtomMotion.norm_site (p.1 i)
    rw [h, norm_zero] at hsite
    exact zero_ne_one hsite
  simp only [AtomMotion.kernel, add_zero, sub_zero, div_self hn, mul_one]
theorem coeff_logOnClosedDisk [Nonempty ι]
    {n : ℕ} (hn : 0 < n) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    coeff n (logOnClosedDisk (q := (n : ℝ)) (Nat.cast_pos.mpr hn) p hp) =
      -coeff n (AtomMotion.diskFunction p) := by
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have heq : Set.EqOn (logOnClosedDisk hq p hp)
      (fun z => AtomMotion.exponent p (BoundaryInverse.diskInverse hq p hp z)) disk := by
    intro z hz
    exact congrArg (AtomMotion.exponent p) (closedInverse_eq_diskInverse hq p hp hz)
  exact (coeff_eq_of_eqOn heq n).trans
    (BoundaryCoefficient.coeff_atomic_log_composed_inverse hn p hp)
def mode (n : ℕ) (θ : ℝ) : ℂ := (AtomMotion.site θ ^ n)⁻¹
theorem mode_eq_exp (n : ℕ) (θ : ℝ) :
    mode n θ = Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) := by
  rw [mode, AtomMotion.site, ← Complex.exp_nat_mul, ← Complex.exp_neg, mul_assoc]
theorem site_ne_zero (θ : ℝ) : AtomMotion.site θ ≠ 0 := Complex.exp_ne_zero _
theorem circleMap_unit (θ : ℝ) : circleMap 0 1 θ = AtomMotion.site θ := by
  simp only [circleMap, Complex.ofReal_one, one_mul, zero_add, AtomMotion.site]
theorem unit_circle_integral_mode {B : ℂ → ℂ} (hB : DiffContOnCl ℂ B disk) (n : ℕ) :
    (∫ θ : ℝ in 0..2 * Real.pi, B (AtomMotion.site θ) * mode n θ) =
      (2 * (Real.pi : ℂ)) * coeff n B := by
  have h := hB.circleIntegral_one_div_sub_center_pow_smul (c := 0) (R := 1) zero_lt_one n
  have hpoint (θ : ℝ) :
      deriv (circleMap 0 1) θ •
          ((1 / (circleMap 0 1 θ - 0) ^ (n + 1)) • B (circleMap 0 1 θ)) =
        Complex.I * (B (AtomMotion.site θ) * mode n θ) := by
    rw [deriv_circleMap, circleMap_unit, sub_zero]
    simp only [smul_eq_mul, mode, pow_succ, one_div]
    field_simp [site_ne_zero θ]
  have hrhs :
      (2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) • iteratedDeriv n B 0 =
        Complex.I * ((2 * (Real.pi : ℂ)) * coeff n B) := by
    simp only [smul_eq_mul, coeff]
    ring
  rw [circleIntegral] at h
  simp_rw [hpoint] at h
  rw [intervalIntegral.integral_const_mul, hrhs] at h
  exact mul_left_cancel₀ Complex.I_ne_zero h
theorem unit_circle_integral_opposite_mode_zero {B : ℂ → ℂ}
    (hB : DiffContOnCl ℂ B disk) {n : ℕ} (hn : 0 < n) :
    (∫ θ : ℝ in 0..2 * Real.pi, B (AtomMotion.site θ) * AtomMotion.site θ ^ n) = 0 := by
  let A := fun z : ℂ => B z * z ^ (n - 1)
  have hA : DiffContOnCl ℂ A disk := by
    have hpow : Differentiable ℂ (fun z : ℂ => z ^ (n - 1)) :=
      differentiable_id.pow (n - 1)
    exact ⟨hB.1.mul hpow.differentiableOn,
      hB.2.mul (continuous_id'.pow (n - 1)).continuousOn⟩
  have h := hA.circleIntegral_eq_zero (c := 0) (R := 1) zero_le_one
  have hpoint (θ : ℝ) :
      deriv (circleMap 0 1) θ • A (circleMap 0 1 θ) =
        Complex.I * (B (AtomMotion.site θ) * AtomMotion.site θ ^ n) := by
    rw [deriv_circleMap, circleMap_unit, smul_eq_mul]
    change (AtomMotion.site θ * Complex.I) *
        (B (AtomMotion.site θ) * AtomMotion.site θ ^ (n - 1)) = _
    rw [show AtomMotion.site θ ^ n = AtomMotion.site θ ^ (n - 1) * AtomMotion.site θ by
      rw [← pow_succ, show n - 1 + 1 = n by omega]]
    ring
  rw [circleIntegral] at h
  simp_rw [hpoint] at h
  rw [intervalIntegral.integral_const_mul] at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  simpa only [mul_zero] using h
theorem conjugate_site (θ : ℝ) : conj (AtomMotion.site θ) = (AtomMotion.site θ)⁻¹ := by
  apply mul_left_cancel₀ (site_ne_zero θ)
  rw [mul_inv_cancel₀ (site_ne_zero θ), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, AtomMotion.norm_site, one_pow, Complex.ofReal_one]
theorem interval_integral_conjugate (F : ℝ → ℂ) :
    (∫ θ : ℝ in 0..2 * Real.pi, conj (F θ)) = conj (∫ θ : ℝ in 0..2 * Real.pi, F θ) := by
  exact intervalIntegral.intervalIntegral_conj
theorem integral_real_trace_mode {B : ℂ → ℂ} (hB : DiffContOnCl ℂ B disk)
    {n : ℕ} (hn : 0 < n) :
    2 * (∫ θ : ℝ in 0..2 * Real.pi, ((B (AtomMotion.site θ)).re : ℂ) * mode n θ) =
      (2 * (Real.pi : ℂ)) * coeff n B := by
  let F := fun θ => B (AtomMotion.site θ) * mode n θ
  let G := fun θ => B (AtomMotion.site θ) * AtomMotion.site θ ^ n
  have hclosed : closure disk = closedDisk := closure_ball (0 : ℂ) one_ne_zero
  have hc : Continuous (B ∘ AtomMotion.site) := hB.2.comp_continuous continuous_site fun θ => by
    rw [hclosed]
    exact mem_closedDisk.mpr (AtomMotion.norm_site θ).le
  have hmode : Continuous (mode n) := (continuous_site.pow n).inv₀
    fun θ => pow_ne_zero n (site_ne_zero θ)
  have hF : Continuous F := hc.mul hmode
  have hG : Continuous G := hc.mul (continuous_site.pow n)
  have hconj : Continuous (fun θ => conj (G θ)) := Complex.continuous_conj.comp hG
  have hpoint (θ : ℝ) :
      2 * (((B (AtomMotion.site θ)).re : ℂ) * mode n θ) = F θ + conj (G θ) := by
    dsimp only [F, G]
    rw [map_mul, map_pow, conjugate_site, inv_pow, ← mode, ← add_mul, Complex.add_conj,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  calc
    _ = ∫ θ : ℝ in 0..2 * Real.pi,
        (2 : ℂ) * (((B (AtomMotion.site θ)).re : ℂ) * mode n θ) :=
      (intervalIntegral.integral_const_mul _ _).symm
    _ = ∫ θ : ℝ in 0..2 * Real.pi, F θ + conj (G θ) := by simp_rw [hpoint]
    _ = (∫ θ : ℝ in 0..2 * Real.pi, F θ) + (∫ θ : ℝ in 0..2 * Real.pi, conj (G θ)) :=
      intervalIntegral.integral_add (hF.intervalIntegrable _ _) (hconj.intervalIntegrable _ _)
    _ = _ := by
      rw [interval_integral_conjugate, show (∫ θ : ℝ in 0..2 * Real.pi, G θ) = 0 from
        unit_circle_integral_opposite_mode_zero hB hn, map_zero, add_zero]
      exact unit_circle_integral_mode hB n
theorem integral_logTrace_mode [Nonempty ι]
    {n : ℕ} (hn : 0 < n) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    2 * (∫ θ : ℝ in 0..2 * Real.pi,
        (logTrace (q := (n : ℝ)) (Nat.cast_pos.mpr hn) p hp θ : ℂ) * mode n θ) =
      -(2 * (Real.pi : ℂ)) * coeff n (AtomMotion.diskFunction p) := by
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h := integral_real_trace_mode (diffContOnCl_logOnClosedDisk hq p hp) hn
  rw [coeff_logOnClosedDisk hn p hp] at h
  simpa only [logTrace, mul_neg, neg_mul] using h
theorem integral_logTrace_mean [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    (∫ θ : ℝ in 0..2 * Real.pi, logTrace hq p hp θ) =
      (2 * Real.pi) * (∑ i, p.2 i) := by
  let B := logOnClosedDisk hq p hp
  have hc : Continuous (fun θ => B (AtomMotion.site θ)) :=
    (continuousOn_logOnClosedDisk hq p hp).comp_continuous continuous_site
      fun θ => mem_closedDisk.mpr (AtomMotion.norm_site θ).le
  have h := unit_circle_integral_mode (diffContOnCl_logOnClosedDisk hq p hp) 0
  have h0 : coeff 0 B = ((∑ i, p.2 i : ℝ) : ℂ) := by
    simp only [coeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact logOnClosedDisk_zero hq p hp
  have hC : (2 * (Real.pi : ℂ)) * ((∑ i, p.2 i : ℝ) : ℂ) =
      (((2 * Real.pi) * (∑ i, p.2 i) : ℝ) : ℂ) := by
    push_cast
    rfl
  change (∫ θ : ℝ in 0..2 * Real.pi, B (AtomMotion.site θ) * mode 0 θ) =
    (2 * (Real.pi : ℂ)) * coeff 0 B at h
  simp only [mode, pow_zero, inv_one, mul_one, h0, hC] at h
  have hre := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
    (hc.intervalIntegrable 0 (2 * Real.pi))
  change (∫ θ : ℝ in 0..2 * Real.pi, logTrace hq p hp θ) =
    (∫ θ : ℝ in 0..2 * Real.pi, B (AtomMotion.site θ)).re at hre
  rw [hre, h, Complex.ofReal_re]
end Krzyz.BoundaryTrace
end Replay_BoundaryTrace
noncomputable section Replay_BoundaryScaledTrace
open Filter Set MeasureTheory
open scoped BigOperators Topology
namespace Krzyz.BoundaryTrace
open BoundaryClosed
variable {ι : Type*} [Fintype ι] {q : ℝ}
def scaledTrace [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (y : ℝ) : ℝ :=
  logTrace hq p hp (y / q)
theorem scaledTrace_at_boundaryAngle [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ) :
    scaledTrace hq p hp (q * boundaryAngle q p θ) = q * zeroRadius q p θ := by
  have hcancel : q * boundaryAngle q p θ / q = boundaryAngle q p θ := by
    field_simp [hq.ne']
  rw [scaledTrace, hcancel, logTrace_at_boundaryPoint hq p hp θ]
theorem scaledTrace_pos_iff_poisson [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ)
    (haway : ∀ i, AtomMotion.site θ ≠ AtomMotion.site (p.1 i)) :
    0 < scaledTrace hq p hp (q * boundaryAngle q p θ) ↔
      q < ∑ i, 2 * p.2 i / ‖AtomMotion.site (p.1 i) - AtomMotion.site θ‖ ^ 2 := by
  rw [scaledTrace_at_boundaryAngle hq p hp θ, mul_pos_iff_of_pos_left hq,
    zeroRadius_pos_iff_away_from_atoms hq p hp θ haway]
theorem image_scaledBoundaryAngle_Ioo [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (a b : ℝ) :
    (fun θ => q * boundaryAngle q p θ) '' Ioo a b =
      Ioo (q * boundaryAngle q p a) (q * boundaryAngle q p b) :=
  (continuous_const.mul (continuous_boundaryAngle hq p hp)).image_Ioo_of_strictMono
    fun _ _ hab => mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp hab) hq
theorem logTrace_nonneg [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ) :
    0 ≤ logTrace hq p hp θ := by
  let w := closedInverse hq p hp (AtomMotion.site θ)
  have hin : AtomMotion.site θ ∈ closedDisk :=
    mem_closedDisk.mpr (AtomMotion.norm_site θ).le
  have hclosed : w ∈ closedDomain q p := (closedInverse_spec hq p hp hin).1
  have hw : ‖w‖ ≤ 1 := by
    rcases hclosed with hd | ⟨s, hs⟩
    · exact (mem_disk.mp hd.1).le
    · rw [← hs, boundaryPoint, BoundaryRadial.norm_point (AtomMotion.norm_site s)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zeroRadius_nonneg q p s))
  rw [logTrace_eq_radial_log hq p hp θ]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hq.le)
    (Real.log_nonpos (norm_nonneg w) hw)
theorem continuous_scaledTrace [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    Continuous (scaledTrace hq p hp) :=
  (continuous_logTrace hq p hp).comp (continuous_id.div_const q)
theorem periodic_scaledTrace [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    Function.Periodic (scaledTrace hq p hp) (2 * Real.pi * q) := by
  intro y
  have hscale : (y + 2 * Real.pi * q) / q = y / q + 2 * Real.pi := by
    field_simp [hq.ne']
  have hsite (θ : ℝ) : AtomMotion.site (θ + 2 * Real.pi) = AtomMotion.site θ := by
    unfold AtomMotion.site
    rw [Complex.ofReal_add, add_mul]
    have hT : ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
        2 * (Real.pi : ℂ) * Complex.I := by
      push_cast
      rfl
    rw [hT]
    exact Complex.exp_periodic ((θ : ℂ) * Complex.I)
  unfold scaledTrace
  rw [hscale]
  unfold logTrace
  rw [hsite]
theorem mode_re (n : ℕ) (θ : ℝ) :
    (mode n θ).re = Real.cos ((n : ℝ) * θ) := by
  have hcast : (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) := by
    push_cast
    rfl
  simp only [mode_eq_exp, hcast, Complex.exp_re, Complex.neg_re, Complex.neg_im,
    Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_im, Complex.ofReal_re,
    neg_zero, Real.exp_zero, Real.cos_neg, one_mul]
theorem continuous_mode (n : ℕ) : Continuous (mode n) := by
  have hp : Continuous (fun θ : ℝ => (n : ℂ) * (θ : ℂ) * Complex.I) :=
    (continuous_const.mul Complex.continuous_ofReal).mul continuous_const
  rw [show mode n = (fun θ : ℝ => Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) from
    funext (mode_eq_exp n)]
  exact Complex.continuous_exp.comp hp.neg
theorem integral_logTrace_cos [Nonempty ι]
    {n : ℕ} (hn : 0 < n) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    2 * (∫ θ : ℝ in 0..2 * Real.pi,
        logTrace (q := (n : ℝ)) (Nat.cast_pos.mpr hn) p hp θ * Real.cos ((n : ℝ) * θ)) =
      -(2 * Real.pi) * (coeff n (AtomMotion.diskFunction p)).re := by
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let F := fun θ => (logTrace hq p hp θ : ℂ) * mode n θ
  have hF : Continuous F :=
    (Complex.continuous_ofReal.comp (continuous_logTrace hq p hp)).mul (continuous_mode n)
  have h := congrArg Complex.re (integral_logTrace_mode hn p hp)
  change (2 * (∫ θ : ℝ in 0..2 * Real.pi, F θ)).re =
    (-(2 * (Real.pi : ℂ)) * coeff n (AtomMotion.diskFunction p)).re at h
  have hL (z : ℂ) : (2 * z).re = 2 * z.re := by norm_num [Complex.mul_re]
  have hR (z : ℂ) : (-(2 * (Real.pi : ℂ)) * z).re = -(2 * Real.pi) * z.re := by
    have hcast : -(2 * (Real.pi : ℂ)) = ((-(2 * Real.pi) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
    (hF.intervalIntegrable 0 (2 * Real.pi))
  change (∫ θ : ℝ in 0..2 * Real.pi, (F θ).re) =
    (∫ θ : ℝ in 0..2 * Real.pi, F θ).re at hre
  rw [hL, hR, ← hre] at h
  have hpoint (θ : ℝ) : (F θ).re = logTrace hq p hp θ * Real.cos ((n : ℝ) * θ) := by
    dsimp only [F]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mode_re]
  simpa only [hpoint] using h
theorem integral_scaledTrace_mean [Nonempty ι]
    (hq : 0 < q) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    (∫ y : ℝ in 0..2 * Real.pi * q, scaledTrace hq p hp y) =
      (2 * Real.pi * q) * (∑ i, p.2 i) := by
  have hT : 2 * Real.pi * q / q = 2 * Real.pi := by field_simp [hq.ne']
  have h := intervalIntegral.integral_comp_div (a := 0) (b := 2 * Real.pi * q)
    (logTrace hq p hp) hq.ne'
  rw [zero_div, hT, smul_eq_mul, integral_logTrace_mean hq p hp] at h
  change (∫ y : ℝ in 0..2 * Real.pi * q, logTrace hq p hp (y / q)) = _
  rw [h]
  ring
theorem integral_scaledTrace_cos [Nonempty ι]
    {n : ℕ} (hn : 0 < n) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) :
    2 * (∫ y : ℝ in 0..2 * Real.pi * (n : ℝ),
        scaledTrace (q := (n : ℝ)) (Nat.cast_pos.mpr hn) p hp y * Real.cos y) =
      -(2 * Real.pi * (n : ℝ)) * (coeff n (AtomMotion.diskFunction p)).re := by
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let q := (n : ℝ)
  let F := fun θ => logTrace hq p hp θ * Real.cos (q * θ)
  have hq' : q ≠ 0 := hq.ne'
  have harg (y : ℝ) : q * (y / q) = y := by
    rw [mul_comm q, div_mul_cancel₀ _ hq']
  have hT : 2 * Real.pi * q / q = 2 * Real.pi := mul_div_cancel_right₀ _ hq'
  have hchange :
      (∫ y : ℝ in 0..2 * Real.pi * q, scaledTrace hq p hp y * Real.cos y) =
        q * (∫ θ : ℝ in 0..2 * Real.pi, F θ) := by
    have h := intervalIntegral.integral_comp_div (a := 0) (b := 2 * Real.pi * q) F hq'
    rw [zero_div, hT, smul_eq_mul] at h
    simpa only [F, scaledTrace, harg] using h
  have hcos : 2 * (∫ θ : ℝ in 0..2 * Real.pi, F θ) =
      -(2 * Real.pi) * (coeff n (AtomMotion.diskFunction p)).re := integral_logTrace_cos hn p hp
  change 2 * (∫ y : ℝ in 0..2 * Real.pi * q, scaledTrace hq p hp y * Real.cos y) = _
  calc
    _ = q * (2 * (∫ θ : ℝ in 0..2 * Real.pi, F θ)) := by rw [hchange]; ring
    _ = _ := by rw [hcos]; ring
end Krzyz.BoundaryTrace
end Replay_BoundaryScaledTrace
noncomputable section Replay_BoundaryCritical
open scoped BigOperators ComplexConjugate
namespace Krzyz.BoundaryTrace
theorem weighted_boundary_kernel {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (weight : ℝ) :
    w * (2 * (weight : ℂ) * u / (u - w) ^ 2) =
      -((2 * weight / ‖u - w‖ ^ 2 : ℝ) : ℂ) := by
  have huunit : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  have hwunit : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow, Complex.ofReal_one]
  have hconj : conj (u - w) * (u * w) = -(u - w) := by
    rw [map_sub, sub_mul]
    calc
      _ = (u * conj u) * w - (w * conj w) * u := by ring
      _ = _ := by simp only [huunit, hwunit, one_mul, neg_sub]
  have hsquare : (u - w) ^ 2 = -(u * w) * ((‖u - w‖ ^ 2 : ℝ) : ℂ) := by
    calc
      (u - w) ^ 2 = -(u - w) * (conj (u - w) * (u * w)) := by rw [hconj]; ring
      _ = -(u * w) * ((u - w) * conj (u - w)) := by ring
      _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    exact zero_ne_one hw
  have hmul : w * (2 * (weight : ℂ) * u) = (u * w) * (2 * (weight : ℂ)) := by ring
  rw [← mul_div_assoc, hmul, hsquare, neg_mul, div_neg,
    mul_div_mul_left _ _ (mul_ne_zero hu0 hw0),
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
theorem phaseDeriv_site_eq_poisson {ι : Type*} [Fintype ι]
    (n : ℕ) (p : AtomMotion.Shape ι) (θ : ℝ) :
    ContourAtomMotion.phaseDeriv n p (AtomMotion.site θ) =
      ((1 - (∑ i, 2 * p.2 i / ‖AtomMotion.site (p.1 i) - AtomMotion.site θ‖ ^ 2) /
        (n : ℝ) : ℝ) : ℂ) := by
  let w := AtomMotion.site θ
  let F := fun i => 2 * (p.2 i : ℂ) * AtomMotion.site (p.1 i) /
    (AtomMotion.site (p.1 i) - w) ^ 2
  have hterm (i : ι) : w * F i =
      -((2 * p.2 i / ‖AtomMotion.site (p.1 i) - w‖ ^ 2 : ℝ) : ℂ) :=
    weighted_boundary_kernel (AtomMotion.norm_site (p.1 i)) (AtomMotion.norm_site θ) (p.2 i)
  have hsum : (∑ i, w * F i) =
      -((∑ i, 2 * p.2 i / ‖AtomMotion.site (p.1 i) - AtomMotion.site θ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  change 1 + (w / (n : ℂ)) * (∑ i, F i) = _
  calc
    _ = 1 + (n : ℂ)⁻¹ * (∑ i, w * F i) := by
      rw [← Finset.mul_sum]
      ring
    _ = _ := by
      rw [hsum, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast]
      ring
theorem scaledTrace_pos_iff_phaseDeriv_neg {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} (hn : 0 < n) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ)
    (haway : ∀ i, AtomMotion.site θ ≠ AtomMotion.site (p.1 i)) :
    0 < scaledTrace (q := (n : ℝ)) (Nat.cast_pos.mpr hn) p hp
      ((n : ℝ) * BoundaryClosed.boundaryAngle (n : ℝ) p θ) ↔
      (ContourAtomMotion.phaseDeriv n p (AtomMotion.site θ)).re < 0 := by
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [scaledTrace_pos_iff_poisson hq p hp θ haway, phaseDeriv_site_eq_poisson n p θ,
    Complex.ofReal_re, sub_neg, lt_div_iff₀ hq, one_mul]
theorem scaledTrace_zero_iff_phaseDeriv_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} (hn : 0 < n) (p : AtomMotion.Shape ι) (hp : ∀ i, 0 < p.2 i) (θ : ℝ)
    (haway : ∀ i, AtomMotion.site θ ≠ AtomMotion.site (p.1 i)) :
    scaledTrace (q := (n : ℝ)) (Nat.cast_pos.mpr hn) p hp
      ((n : ℝ) * BoundaryClosed.boundaryAngle (n : ℝ) p θ) = 0 ↔
      0 ≤ (ContourAtomMotion.phaseDeriv n p (AtomMotion.site θ)).re := by
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpos := scaledTrace_pos_iff_phaseDeriv_neg hn p hp θ haway
  have hnonneg : 0 ≤ scaledTrace hq p hp ((n : ℝ) * BoundaryClosed.boundaryAngle (n : ℝ) p θ) :=
    logTrace_nonneg hq p hp _
  constructor
  · intro hzero
    refine le_of_not_gt fun hneg => ?_
    have h := hpos.mpr hneg
    rw [hzero] at h
    exact (lt_irrefl 0) h
  · intro hnonnegPhase
    exact le_antisymm (le_of_not_gt fun h => (not_lt_of_ge hnonnegPhase) (hpos.mp h)) hnonneg
end Krzyz.BoundaryTrace
end Replay_BoundaryCritical
noncomputable section Replay_ActualSourceCapChart
namespace Krzyz.Proofs.ActualSourceCapChart
open Complex Set AtomMotion ContourAtomMotion BoundaryClosed BoundaryCapMap
structure Signs {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) (i : ι)
    (L R c : ℝ) : Prop where
  left_lt : L < c
  right_lt : c < R
  width : R - L < 2*Real.pi
  center : site c = site (p.1 i)
  left_free : ∀ t ∈ Ico L c, ∀ j, site (p.1 j) ≠ site t
  right_free : ∀ t ∈ Ioc c R, ∀ j, site (p.1 j) ≠ site t
  left_zero : phaseDeriv n p (site L) = 0
  right_zero : phaseDeriv n p (site R) = 0
  left_neg : ∀ t ∈ Ioo L c, (phaseDeriv n p (site t)).re < 0
  right_neg : ∀ t ∈ Ioo c R, (phaseDeriv n p (site t)).re < 0
theorem signs_of_preceding_gap {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Shape ι) (hSite : Function.Injective fun i => site (p.1 i))
    {m : ℝ} {a b l r : ι → ℝ} (hA : ∀ i, site (a i) = site (p.1 i))
    (hGap : ∀ j t, t ∈ Ioo (a j) (b j) → ∀ i, site (p.1 i) ≠ site t)
    (hWin : ∀ i, a i ∈ Ico m (m+2*Real.pi)) (hBound : ∀ i, b i ≤ m+2*Real.pi)
    (hOrder : ∀ i, a i < l i ∧ l i < r i ∧ r i < b i)
    (hZero : ∀ i t, t ∈ Ioo (a i) (b i) →
      (phaseDeriv n p (site t) = 0 ↔ t = l i ∨ t = r i))
    (hNeg : ∀ i t, t ∈ Ioo (a i) (b i) → t < l i ∨ r i < t →
      (phaseDeriv n p (site t)).re < 0)
    (i j : ι) (hj : b j = a i ∨ b j = a i+2*Real.pi) :
    ∃ d : ℝ, (d = 0 ∨ d = 2*Real.pi) ∧ b j = a i+d ∧
      Signs n p i (r j-d) (l i) (a i) := by
  have hLeft (k : ι) : l k ∈ Ioo (a k) (b k) :=
    ⟨(hOrder k).1, (hOrder k).2.1.trans (hOrder k).2.2⟩
  have hRight (k : ι) : r k ∈ Ioo (a k) (b k) :=
    ⟨(hOrder k).1.trans (hOrder k).2.1, (hOrder k).2.2⟩
  obtain ⟨d,hd0,hd,hperiod,hwidth⟩ :
      ∃ d : ℝ, (d = 0 ∨ d = 2*Real.pi) ∧ b j = a i+d ∧ (∀ t : ℝ, site (t+d) = site t) ∧
        l i - (r j-d) < 2*Real.pi := by
    rcases hj with h | h
    · have hw : l i - (r j - 0) < 2*Real.pi := by
        have hli := (hLeft i).2
        have hrj := (hRight j).1
        have hmj := (hWin j).1
        linarith [hBound i]
      exact ⟨0,Or.inl rfl,by simpa using h,by simp,hw⟩
    · have him : a i = m := by linarith [(hWin i).1,hBound j]
      have hlr : l i < r j := by
        by_cases he : j = i
        · simpa [he] using (hOrder i).2.1
        · have haj : a i < a j := by
            apply lt_of_le_of_ne (show a i ≤ a j by rw [him]; exact (hWin j).1)
            intro e
            exact he (hSite ((hA j).symm.trans ((congrArg site e.symm).trans (hA i))))
          have hbj : b i ≤ a j := by
            by_contra! hab
            exact hGap i (a j) ⟨haj,hab⟩ j (hA j).symm
          exact ((hLeft i).2.trans_le hbj).trans (hRight j).1
      exact ⟨2*Real.pi,Or.inr rfl,h,RealPhaseGapGeometry.site_add_turn,by linarith⟩
  have hLift (t : ℝ) (ht : t ∈ Ico (r j-d) (a i)) : t+d ∈ Ioo (a j) (b j) := by
    constructor
    · linarith [ht.1,(hRight j).1]
    · linarith [ht.2]
  have hOwn (t : ℝ) (ht : t ∈ Ioc (a i) (l i)) : t ∈ Ioo (a i) (b i) :=
    ⟨ht.1,ht.2.trans_lt (hLeft i).2⟩
  refine ⟨d,hd0,hd,⟨by linarith [(hRight j).2],(hLeft i).1,hwidth,hA i,
    ?_,?_,?_,?_,?_,?_⟩⟩
  · intro t ht k
    simpa only [hperiod t] using hGap j (t+d) (hLift t ht) k
  · exact fun t ht => hGap i t (hOwn t ht)
  · have heq : site (r j-d) = site (r j) := by
      simpa only [sub_add_cancel] using (hperiod (r j-d)).symm
    rw [heq]
    exact (hZero j (r j) (hRight j)).mpr (Or.inr rfl)
  · exact (hZero i (l i) (hLeft i)).mpr (Or.inl rfl)
  · intro t ht
    simpa only [hperiod t] using
      hNeg j (t+d) (hLift t ⟨ht.1.le,ht.2⟩) (Or.inr (by linarith [ht.1]))
  · intro t ht
    exact hNeg i t (hOwn t ⟨ht.1,ht.2.le⟩) (Or.inl ht.2)
theorem Signs.eq_center_of_site {ι : Type*} [Fintype ι] {n : ℕ} {p : Shape ι}
    {i : ι} {L R c t : ℝ} (H : Signs n p i L R c)
    (hSite : Function.Injective fun i => site (p.1 i)) (ht : t ∈ Icc L R)
    {j : ι} (hj : site (p.1 j) = site t) : t = c ∧ j = i := by
  obtain hc | rfl | hc := lt_trichotomy t c
  · exact False.elim (H.left_free t ⟨ht.1,hc⟩ j hj)
  · exact ⟨rfl,hSite (hj.trans H.center)⟩
  · exact False.elim (H.right_free t ⟨hc,ht.2⟩ j hj)
theorem Signs.radii {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} {p : Shape ι}
    {i : ι} {L R c : ℝ} (H : Signs n p i L R c)
    (hn : n ≠ 0) (hMass : ∀ i, 0 < p.2 i) :
    (∀ t ∈ Ioo L R, 0 < zeroRadius (n : ℝ) p t) ∧
      zeroRadius (n : ℝ) p L = 0 ∧ zeroRadius (n : ℝ) p R = 0 := by
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
  have hPos (t : ℝ) (hf : ∀ j, site (p.1 j) ≠ site t) :
      0 < zeroRadius (n : ℝ) p t ↔ (phaseDeriv n p (site t)).re < 0 := by
    have hp := BoundaryTrace.scaledTrace_pos_iff_phaseDeriv_neg hn' p hMass t
      (fun j => (hf j).symm)
    rw [BoundaryTrace.scaledTrace_at_boundaryAngle hq p hMass t, mul_pos_iff_of_pos_left hq] at hp
    exact hp
  have hEnd (t : ℝ) (hf : ∀ j, site (p.1 j) ≠ site t)
      (hz : phaseDeriv n p (site t) = 0) : zeroRadius (n : ℝ) p t = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (zeroRadius_nonneg _ _ _)
    have hNeg := (hPos t hf).mp h
    rw [hz,Complex.zero_re] at hNeg
    exact (lt_irrefl 0) hNeg
  refine ⟨?_,hEnd L (H.left_free L ⟨le_rfl,H.left_lt⟩) H.left_zero,
    hEnd R (H.right_free R ⟨H.right_lt,le_rfl⟩) H.right_zero⟩
  intro t ht
  obtain hc | rfl | hc := lt_trichotomy t c
  · exact (hPos t (H.left_free t ⟨ht.1.le,hc⟩)).mpr (H.left_neg t ⟨ht.1,hc⟩)
  · exact zeroRadius_pos_at_atom hq p hMass _ i H.center
  · exact (hPos t (H.right_free t ⟨hc,ht.2.le⟩)).mpr (H.right_neg t ⟨hc,ht.2⟩)
theorem phase_nonzero_in_cap {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} (hn : n ≠ 0) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {L R : ℝ} (hPos : ∀ t ∈ Ioo L R, 0 < zeroRadius (n : ℝ) p t) :
    (∀ w ∈ rightCap (n : ℝ) p L R, phaseDeriv n p w ≠ 0) ∧
      ∀ t ∈ Ioo L R, phaseDeriv n p (boundaryPoint (n : ℝ) p t) ≠ 0 := by
  have hNonzero (t s : ℝ) (hs : 0 < s) : phaseDeriv n p (BoundaryRadial.point (site t) s) ≠ 0 := by
    intro h
    have hnorm := StationaryOffCircle.norm_eq_one_of_phase_zero hn p hMax hMass hSite h
    rw [BoundaryRadial.norm_point (norm_site t)] at hnorm
    exact (ne_of_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))) hnorm
  constructor
  · rintro w ⟨⟨t,s⟩,hts,rfl⟩
    exact hNonzero t _ (mul_pos hts.2.1 (hPos t hts.1))
  · exact fun t ht => hNonzero t _ (hPos t ht)
theorem Signs.simple_endpoints {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {p : Shape ι} {i : ι} {L R c : ℝ} (H : Signs n p i L R c)
    (hn : n ≠ 0) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i)) :
    deriv (phaseDeriv n p) (site L) ≠ 0 ∧ deriv (phaseDeriv n p) (site R) ≠ 0 := by
  have hSimple (t : ℝ) (hf : ∀ j, site (p.1 j) ≠ site t)
      (hz : phaseDeriv n p (site t) = 0) : deriv (phaseDeriv n p) (site t) ≠ 0 := by
    have hA := MixedContourPhaseZeros.analyticAt_phaseDeriv_off_atoms n p hf
    have hOrder := (ActualPhaseCrossings.unit_and_simple_of_actual_phase_zero
      n hn p hMax hMass hSite hf hz).2
    have hD : analyticOrderAt (deriv (phaseDeriv n p)) (site t) = (0 : ℕ∞) :=
      analyticOrderAt_deriv_of_pos hA (n := 0) (by simpa only [Nat.cast_zero,zero_add] using hOrder)
    exact hA.deriv.analyticOrderAt_eq_zero.mp hD
  exact ⟨hSimple L (H.left_free L ⟨le_rfl,H.left_lt⟩) H.left_zero,
    hSimple R (H.right_free R ⟨H.right_lt,le_rfl⟩) H.right_zero⟩
theorem Signs.closed_cap_geometry {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {p : Shape ι} {i : ι} {L R c : ℝ} (H : Signs n p i L R c)
    (hn : n ≠ 0) (hMass : ∀ i, 0 < p.2 i)
    (hSite : Function.Injective fun i => site (p.1 i)) :
    closure (rightCap (n : ℝ) p L R) ⊆ sector ((L+R)/2) ∧
    site (p.1 i) ∈ closure (rightCap (n : ℝ) p L R) ∧
    ∀ j, j ≠ i → site (p.1 j) ∉ closure (rightCap (n : ℝ) p L R) := by
  let q := (n : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [closure_rightCap_eq_closed_rectangle hq p hMass (H.left_lt.trans H.right_lt)]
  refine ⟨?_,?_,?_⟩
  · rintro w ⟨⟨t,s⟩,hts,rfl⟩
    have h := (sector_and_rotatedLog_of_angle
      (x := -(s * zeroRadius q p t)) H.width hts.1.1 hts.1.2).1
    simpa only [capParam, BoundaryRadial.point, site, Complex.exp_add, ← Complex.ofReal_exp] using h
  · refine ⟨(c,0),⟨⟨H.left_lt.le,H.right_lt.le⟩,⟨le_rfl,zero_le_one⟩⟩,?_⟩
    simp only [capParam, BoundaryRadial.point, zero_mul, neg_zero, Real.exp_zero,
      Complex.ofReal_one, one_mul, H.center]
  · rintro j hj ⟨⟨t,s⟩,hts,he⟩
    have hs : Real.exp (-(s * zeroRadius q p t)) = 1 := by
      calc
        _ = ‖capParam q p (t,s)‖ := (BoundaryRadial.norm_point (norm_site t) _).symm
        _ = 1 := by rw [he,norm_site]
    have htsite : site (p.1 j) = site t := by
      simpa only [capParam, BoundaryRadial.point, hs, Complex.ofReal_one, one_mul] using he.symm
    exact hj (H.eq_center_of_site hSite hts.1 htsite).2
theorem Signs.bijective {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {p : Shape ι} {i : ι} {L R c : ℝ} (H : Signs n p i L R c)
    (hn : 0 < n) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i)) :
    Function.Bijective (rightCapMap n hn p hMass H.width (H.radii hn.ne' hMass).1) := by
  obtain ⟨hPos,hL,hR⟩ := H.radii hn.ne' hMass
  apply bijective_rightCapMap n hn p hMass i H.width hPos hL hR
    ⟨H.left_lt,H.right_lt⟩ H.center
  · intro t ht j hj he
    exact hj (H.eq_center_of_site hSite ht he.symm).2
  · exact (phase_nonzero_in_cap hn.ne' p hMax hMass hSite hPos).1
end Krzyz.Proofs.ActualSourceCapChart
end Replay_ActualSourceCapChart
noncomputable section Replay_ActualCapSupport
namespace Krzyz.Proofs.ActualCapSupport
open Set AtomMotion ContourAtomMotion BoundaryClosed BoundaryTrace
theorem gap_cover_in_turn {ι : Type*} [Fintype ι] {p : Shape ι} {m : ℝ}
    {a b : ι → ℝ} (hSites : ∀ i, site (a i) = site (p.1 i))
    (hWin : ∀ i, a i ∈ Ico m (m+2*Real.pi))
    (hBound : ∀ i, b i ≤ m+2*Real.pi)
    (hCover : ∀ z : ℂ, ‖z‖ = 1 → (∀ i, site (p.1 i) ≠ z) →
      ∃ (j : ι) (t : ℝ), site t = z ∧ t ∈ Ioo (a j) (b j))
    {t : ℝ} (ht : t ∈ Ico m (m+2*Real.pi)) :
    (∃ i, t = a i) ∨ ∃ i, t ∈ Ioo (a i) (b i) := by
  by_cases hf : ∀ i, site (p.1 i) ≠ site t
  · obtain ⟨j,s,hs,hsj⟩ := hCover (site t) (norm_site t) hf
    have hsWin : s ∈ Ico m (m+2*Real.pi) :=
      ⟨(hWin j).1.trans hsj.1.le,hsj.2.trans_le (hBound j)⟩
    have he := RealPhaseGapGeometry.site_injOn_turn m hsWin ht hs
    exact Or.inr ⟨j,he ▸ hsj⟩
  · push Not at hf
    obtain ⟨i,hi⟩ := hf
    exact Or.inl ⟨i,RealPhaseGapGeometry.site_injOn_turn m ht (hWin i)
      (hi.symm.trans (hSites i).symm)⟩
theorem gap_successor {ι : Type*} [Fintype ι] {p : Shape ι} {m : ℝ}
    {a b : ι → ℝ} (hSites : ∀ i, site (a i) = site (p.1 i))
    (hRight : ∀ i, ∃ j, site (b i) = site (p.1 j))
    (hOrd : ∀ i, a i < b i) (hWin : ∀ i, a i ∈ Ico m (m+2*Real.pi))
    (hBound : ∀ i, b i ≤ m+2*Real.pi) (i : ι) :
    ∃ j, b i = a j ∨ b i = a j+2*Real.pi := by
  obtain ⟨j,hj⟩ := hRight i
  have he : site (b i) = site (a j) := hj.trans (hSites j).symm
  rcases (hBound i).lt_or_eq with hi | hi
  · have hbi : b i ∈ Ico m (m+2*Real.pi) :=
      ⟨(hWin i).1.trans (hOrd i).le,hi⟩
    exact ⟨j,Or.inl (RealPhaseGapGeometry.site_injOn_turn m hbi (hWin j) he)⟩
  · have hm : m ∈ Ico m (m+2*Real.pi) := ⟨le_rfl,by linarith [Real.pi_pos]⟩
    have hsm : site m = site (a j) := by
      rw [hi,RealPhaseGapGeometry.site_add_turn] at he
      exact he
    exact ⟨j,Or.inr (by rw [hi,RealPhaseGapGeometry.site_injOn_turn m hm (hWin j) hsm])⟩
theorem gap_right_le_of_lt {ι : Type*} [Fintype ι] {p : Shape ι}
    {a b : ι → ℝ} (hSites : ∀ i, site (a i) = site (p.1 i))
    (hGap : ∀ j t, t ∈ Ioo (a j) (b j) → ∀ i, site (p.1 i) ≠ site t)
    {i j : ι} (hij : a i < a j) : b i ≤ a j := by
  by_contra! h
  exact hGap i (a j) ⟨hij,h⟩ j (hSites j).symm
theorem exists_last_gap {ι : Type*} [Fintype ι] [Nonempty ι]
    {m : ℝ} {a b : ι → ℝ} (hOrd : ∀ i, a i < b i)
    (hWin : ∀ i, a i ∈ Ico m (m+2*Real.pi)) (hBound : ∀ i, b i ≤ m+2*Real.pi)
    (hNext : ∀ i, ∃ j, b i = a j ∨ b i = a j+2*Real.pi) :
    ∃ i j, (∀ k, a k ≤ a i) ∧ b i = m+2*Real.pi ∧ a j = m := by
  classical
  let A := Finset.univ.image a
  have hm (i : ι) : a i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hA : A.Nonempty := ⟨_,hm (Classical.choice inferInstance)⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (A.max'_mem hA)
  have hMax (k : ι) : a k ≤ a i := hi.symm ▸ A.le_max' _ (hm k)
  obtain ⟨j,hj | hj⟩ := hNext i
  · exact False.elim ((not_lt_of_ge (hj.symm ▸ hMax j)) (hOrd i))
  · have hjm : a j = m := by linarith [(hWin j).1,hBound i]
    exact ⟨i,j,hMax,by rw [hj,hjm],hjm⟩
theorem eq_of_eq_end {ι : Type*} [Fintype ι] {p : Shape ι}
    {a b : ι → ℝ} (hSites : ∀ i, site (a i) = site (p.1 i))
    (hSite : Function.Injective fun i => site (p.1 i))
    (hGap : ∀ j t, t ∈ Ioo (a j) (b j) → ∀ i, site (p.1 i) ≠ site t)
    (hOrd : ∀ i, a i < b i) {i j : ι} (h : b i = b j) : i = j := by
  obtain hl | he | hg := lt_trichotomy (a i) (a j)
  · exact False.elim ((not_lt_of_ge (h ▸ gap_right_le_of_lt hSites hGap hl)) (hOrd j))
  · exact hSite ((hSites i).symm.trans ((congrArg site he).trans (hSites j)))
  · exact False.elim ((not_lt_of_ge (h.symm ▸ gap_right_le_of_lt hSites hGap hg)) (hOrd i))
theorem exists_source_partition_separated {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i)) :
    ∃ (cut : ℝ) (L R c : ι → ℝ),
      (∀ i, ActualSourceCapChart.Signs n p i (L i) (R i) (c i)) ∧
      (∀ i, cut < L i ∧ R i < cut+2*Real.pi) ∧
      Pairwise (fun i j => Disjoint (Ioo (L i) (R i)) (Ioo (L j) (R j))) ∧
      (∀ i j, c i < c j → R i < L j) ∧
      {t ∈ Ico cut (cut+2*Real.pi) | 0 < zeroRadius (n : ℝ) p t} =
        ⋃ i, Ioo (L i) (R i) := by
  classical
  obtain ⟨m,a,b,l,r,hA,hB,hGap,hWin,hBound,hPred,hCover,hOrder,hZero,hPos,hNeg⟩ :=
    ActualPhaseGapClassification.exists_two_crossings_per_atom_gap_with_predecessor
      n hn.ne' p hMax hp hSite
  have hOrd (i : ι) : a i < b i :=
    (hOrder i).1.trans ((hOrder i).2.1.trans (hOrder i).2.2)
  have hNext (i : ι) := gap_successor hA hB hOrd hWin hBound i
  obtain ⟨last,_,hMaxAngle,hLast,_⟩ := exists_last_gap hOrd hWin hBound hNext
  choose pred hpred using hPred
  have hCharts (i : ι) := ActualSourceCapChart.signs_of_preceding_gap
    n p hSite hA hGap hWin hBound hOrder hZero hNeg i (pred i) (hpred i)
  choose d hd hEdge hSigns using hCharts
  let T : ℝ := 2*Real.pi
  let mid := (l last+r last)/2
  let cut := mid-T
  let L := fun i => r (pred i)-d i
  have hlmid : l last < mid := by dsimp [mid]; linarith [(hOrder last).2.1]
  have hmidr : mid < r last := by dsimp [mid]; linarith [(hOrder last).2.1]
  have hmidU : mid < m+T := by linarith [(hOrder last).2.2,hBound last]
  have hmMid : m < mid := ((hWin last).1.trans_lt (hOrder last).1).trans hlmid
  have hCut : cut+T = mid := by dsimp [cut]; ring
  have hLeft (i : ι) : cut < L i := by
    rcases hd i with hi | hi
    · dsimp [cut,L]
      rw [hi,sub_zero]
      have hg := (hWin (pred i)).1.trans_lt ((hOrder (pred i)).1.trans (hOrder (pred i)).2.1)
      linarith
    · have hm : a i = m := by linarith [(hWin i).1,hBound (pred i),hEdge i]
      have hj : pred i = last := eq_of_eq_end hA hSite hGap hOrd (by rw [hEdge,hi,hm,hLast])
      dsimp [cut,L,T]
      rw [hj,hi]
      exact sub_lt_sub_right hmidr _
  have hRight (i : ι) : l i < mid := by
    by_cases hi : i = last
    · simpa only [hi] using hlmid
    · have hlt : a i < a last := by
        refine lt_of_le_of_ne (hMaxAngle i) fun he => hi (hSite ?_)
        exact (hA i).symm.trans ((congrArg site he).trans (hA last))
      exact ((hOrder i).2.1.trans ((hOrder i).2.2.trans_le
        (gap_right_le_of_lt hA hGap hlt))).trans ((hOrder last).1.trans hlmid)
  have hSep (i j : ι) (hij : a i < a j) : l i < L j := by
    have hd0 : d j = 0 := by
      rcases hd j with h0 | hT
      · exact h0
      · exfalso
        linarith [(hWin i).1,hBound (pred j),hEdge j]
    have hpj : a i ≤ a (pred j) := by
      by_contra! hlt
      have hle := gap_right_le_of_lt hA hGap hlt
      linarith [hEdge j]
    dsimp [L]
    rw [hd0,sub_zero]
    rcases hpj.lt_or_eq with hlt | he
    · exact ((hOrder i).2.1.trans ((hOrder i).2.2.trans_le
        (gap_right_le_of_lt hA hGap hlt))).trans
        ((hOrder (pred j)).1.trans (hOrder (pred j)).2.1)
    · have he' := hSite ((hA i).symm.trans ((congrArg site he).trans (hA (pred j))))
      rw [← he']
      exact (hOrder i).2.1
  have hMidZero (i : ι) (t : ℝ) (ht : t ∈ Icc (l i) (r i)) :
      zeroRadius (n : ℝ) p t = 0 := by
    have hti : t ∈ Ioo (a i) (b i) :=
      ⟨(hOrder i).1.trans_le ht.1,ht.2.trans_lt (hOrder i).2.2⟩
    have hnonneg : 0 ≤ (phaseDeriv n p (site t)).re := by
      by_cases he : t = l i ∨ t = r i
      · rw [(hZero i t hti).mpr he,Complex.zero_re]
      · exact (hPos i t ⟨lt_of_le_of_ne ht.1 (fun h => he (Or.inl h.symm)),
          lt_of_le_of_ne ht.2 (fun h => he (Or.inr h))⟩).le
    have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hz := (scaledTrace_zero_iff_phaseDeriv_nonneg hn p hp t
      (fun j => (hGap i t hti j).symm)).mpr hnonneg
    rw [scaledTrace_at_boundaryAngle hq p hp t] at hz
    exact (mul_eq_zero.mp hz).resolve_left hq.ne'
  have hSucc (k : ι) : ∃ i, pred i = k ∧ b k = a i + d i := by
    obtain ⟨i,hi | hi⟩ := hNext k
    · have h0 : d i = 0 := by
        rcases hd i with h0 | hT
        · exact h0
        · have hmi : a i = m := by linarith [(hWin i).1,hBound (pred i),hEdge i]
          have hlt := (hWin k).1.trans_lt (hOrd k)
          exfalso
          linarith
      have he : b k = b (pred i) := by rw [hi,hEdge,h0,add_zero]
      exact ⟨i,(eq_of_eq_end hA hSite hGap hOrd he).symm,by rw [hi,h0,add_zero]⟩
    · have hT : d i = T := by
        rcases hd i with h0 | hT
        · exfalso
          have hmi : a i = m := by linarith [(hWin i).1,hBound k]
          have hlt := (hWin (pred i)).1.trans_lt (hOrd (pred i))
          linarith [hEdge i]
        · exact hT
      have he : b k = b (pred i) := by rw [hi,hEdge,hT]
      exact ⟨i,(eq_of_eq_end hA hSite hGap hOrd he).symm,by rw [hT]; exact hi⟩
  refine ⟨cut,L,l,a,hSigns,fun i => ⟨hLeft i,by rw [hCut]; exact hRight i⟩,?_,hSep,?_⟩
  · intro i j hij
    have hne : a i ≠ a j := fun he =>
      hij (hSite ((hA i).symm.trans ((congrArg site he).trans (hA j))))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Set.disjoint_left.mpr fun _ hu hv =>
        (not_lt_of_ge ((hSep i j hlt).le.trans hv.1.le)) hu.2
    · exact Set.disjoint_left.mpr fun _ hu hv =>
        (not_lt_of_ge ((hSep j i hlt).le.trans hu.1.le)) hv.2
  · ext t
    change (t ∈ Ico cut (cut+2*Real.pi) ∧ 0 < zeroRadius (n : ℝ) p t) ↔ _
    rw [mem_iUnion]
    refine ⟨?_,?_⟩
    · rintro ⟨ht,hpT⟩
      by_cases hm : m ≤ t
      · have htMid : t < mid := by simpa only [show cut+2*Real.pi = mid from hCut] using ht.2
        have htWin : t ∈ Ico m (m+2*Real.pi) := ⟨hm,htMid.trans hmidU⟩
        rcases gap_cover_in_turn hA hWin hBound hCover htWin with ⟨i,rfl⟩ | ⟨k,hk⟩
        · exact ⟨i,⟨(hSigns i).left_lt,(hSigns i).right_lt⟩⟩
        · by_cases hl : t < l k
          · exact ⟨k,(hSigns k).left_lt.trans hk.1,hl⟩
          · have hr : r k < t := by
              by_contra! he
              rw [hMidZero k t ⟨le_of_not_gt hl,he⟩] at hpT
              exact (lt_irrefl 0) hpT
            obtain ⟨i,hip,hib⟩ := hSucc k
            have h0 : d i = 0 := by
              rcases hd i with h0 | hT
              · exact h0
              · exfalso
                have hmi : a i = m := by linarith [(hWin i).1,hBound k]
                have hkr : r k = r last := congrArg r (eq_of_eq_end hA hSite hGap hOrd
                  (by rw [hib,hT,hmi,hLast]))
                linarith
            have htA : t < a i := by linarith [hk.2]
            exact ⟨i,by simpa only [L,hip,h0,sub_zero] using hr,
              htA.trans (hSigns i).right_lt⟩
      · have htm : t < m := lt_of_not_ge hm
        have hpShift : 0 < zeroRadius (n : ℝ) p (t+T) := by
          rw [periodic_zeroRadius (Nat.cast_pos.mpr hn) p hp t]
          exact hpT
        have hr : r last < t+T := by
          by_contra! he
          have htcut := ht.1
          change mid-T ≤ t at htcut
          rw [hMidZero last (t+T) ⟨by linarith,he⟩] at hpShift
          exact (lt_irrefl 0) hpShift
        obtain ⟨i,hip,hib⟩ := hSucc last
        have hT : d i = T := by
          rcases hd i with h0 | hT
          · exfalso
            rw [hLast,h0,add_zero] at hib
            linarith [(hWin i).2]
          · exact hT
        have hi : a i = m := by
          rw [hLast,hT] at hib
          change m+T = a i+T at hib
          linarith
        refine ⟨i,?_,?_⟩
        · dsimp [L]
          rw [hip,hT]
          linarith
        · exact (htm.trans_eq hi.symm).trans (hSigns i).right_lt
    · rintro ⟨i,hti⟩
      refine ⟨⟨(hLeft i).le.trans hti.1.le,?_⟩,
        ((hSigns i).radii hn.ne' hp).1 t hti⟩
      rw [show cut+2*Real.pi = mid from hCut]
      exact hti.2.trans (hRight i)
theorem transport_support {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    (cut : ℝ) (a b : ι → ℝ)
    (hInside : ∀ i, Ioo (a i) (b i) ⊆ Ico cut (cut + 2*Real.pi))
    (hDisj : Pairwise fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (hCover : {t ∈ Ico cut (cut + 2*Real.pi) | 0 < zeroRadius q p t} =
      ⋃ i, Ioo (a i) (b i)) :
    let B := fun t => q * boundaryAngle q p t
    {y ∈ Ico (B cut) (B cut + 2*Real.pi*q) | 0 < scaledTrace hq p hp y} =
      ⋃ i, Ioo (B (a i)) (B (b i)) ∧
    (∀ i, Ioo (B (a i)) (B (b i)) ⊆ Ico (B cut) (B cut + 2*Real.pi*q)) ∧
    Pairwise fun i j => Disjoint (Ioo (B (a i)) (B (b i))) (Ioo (B (a j)) (B (b j))) := by
  dsimp only
  let B := fun t => q * boundaryAngle q p t
  have hMono : StrictMono B := fun _ _ ht =>
    mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp ht) hq
  have hTurn : B (cut+2*Real.pi) = B cut+2*Real.pi*q := by
    dsimp [B]
    rw [boundaryAngle_add_two_pi hq p hp cut]
    ring
  have hAt (t : ℝ) : 0 < scaledTrace hq p hp (B t) ↔ 0 < zeroRadius q p t := by
    dsimp [B]
    rw [scaledTrace_at_boundaryAngle hq p hp t, mul_pos_iff_of_pos_left hq]
  have hWindow (t : ℝ) :
      B t ∈ Ico (B cut) (B cut+2*Real.pi*q) ↔ t ∈ Ico cut (cut+2*Real.pi) := by
    rw [← hTurn]
    exact and_congr (hMono.le_iff_le) (hMono.lt_iff_lt)
  have hArc (i : ι) (t : ℝ) :
      B t ∈ Ioo (B (a i)) (B (b i)) ↔ t ∈ Ioo (a i) (b i) :=
    and_congr hMono.lt_iff_lt hMono.lt_iff_lt
  have hSurj (y : ℝ) : ∃ t, B t = y := by
    obtain ⟨t,ht⟩ := surjective_boundaryAngle hq p hp (y/q)
    exact ⟨t,by dsimp [B]; rw [ht,mul_comm q,div_mul_cancel₀ _ hq.ne']⟩
  refine ⟨?_,?_,?_⟩
  · ext y
    obtain ⟨t,rfl⟩ := hSurj y
    change (B t ∈ Ico (B cut) (B cut+2*Real.pi*q) ∧ 0 < scaledTrace hq p hp (B t)) ↔ _
    have hMem : t ∈ {s ∈ Ico cut (cut+2*Real.pi) | 0 < zeroRadius q p s} ↔
        t ∈ Ico cut (cut+2*Real.pi) ∧ 0 < zeroRadius q p t := Iff.rfl
    rw [hWindow,hAt,← hMem,hCover]
    simp only [mem_iUnion]
    exact ⟨fun ⟨i,hi⟩ => ⟨i,(hArc i t).mpr hi⟩,
      fun ⟨i,hi⟩ => ⟨i,(hArc i t).mp hi⟩⟩
  · intro i y hy
    obtain ⟨t,rfl⟩ := hSurj y
    exact (hWindow t).mpr (hInside i ((hArc i t).mp hy))
  · intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    obtain ⟨t,rfl⟩ := hSurj y
    exact Set.disjoint_left.mp (hDisj hij) ((hArc i t).mp hyi) ((hArc j t).mp hyj)
end Krzyz.Proofs.ActualCapSupport
end Replay_ActualCapSupport
noncomputable section Replay_BoundaryCapPoisson
open Set Complex Krzyz.AtomMotion
open scoped Topology
namespace Krzyz.BoundaryTrace
open BoundaryClosed
def periodicPoisson {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℝ}
    (hq : 0 < q) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (z : ℂ) : ℝ :=
  (2 * Real.pi * q)⁻¹ * ∫ y : ℝ in 0..2 * Real.pi * q,
    poissonKernel 0 (Complex.exp (z / (q : ℂ))) (site (y / q)) *
      scaledTrace hq p hp y
theorem periodicPoisson_eq_real_part {q : ℝ} (hq : 0 < q) {B : ℂ → ℂ}
    (hB : DiffContOnCl ℂ B disk) {z : ℂ} (hz : z.re < 0) :
    (2 * Real.pi * q)⁻¹ * (∫ y : ℝ in 0..2 * Real.pi * q,
      poissonKernel 0 (Complex.exp (z / (q : ℂ))) (site (y / q)) * (B (site (y / q))).re) =
        (B (Complex.exp (z / (q : ℂ)))).re := by
  let w := Complex.exp (z / (q : ℂ))
  have hw : w ∈ disk := by
    rw [mem_disk]
    change ‖Complex.exp (z / (q : ℂ))‖ < 1
    rw [norm_exp, Real.exp_lt_one_iff, Complex.div_ofReal_re]
    exact div_neg_of_neg_of_pos hz hq
  let K := poissonKernel 0 w
  have hK : ContinuousOn K (Metric.sphere (0 : ℂ) 1) := by
    unfold K
    rw [funext (poissonKernel_def 0 w)]
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro u hu
      apply pow_ne_zero
      apply norm_ne_zero_iff.mpr
      rw [sub_zero, sub_zero]
      intro he
      have hnu : ‖u‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hu
      exact (mem_disk.mp hw).ne (by rwa [sub_eq_zero.mp he] at hnu)
  have hBcont : ContinuousOn B (Metric.sphere (0 : ℂ) 1) := by
    apply hB.2.mono
    change Metric.sphere (0 : ℂ) 1 ⊆ closure (Metric.ball 0 1)
    rw [closure_ball _ one_ne_zero]
    exact Metric.sphere_subset_closedBall
  have hInt := ContinuousOn.circleIntegrable (show (0 : ℝ) ≤ 1 from zero_le_one)
    (hK.smul hBcont)
  have hReal := Complex.reCLM.circleAverage_comp_comm hInt
  have hP : Real.circleAverage (K • B) 0 1 = B w :=
    hB.circleAverage_poissonKernel_smul hw
  rw [hP] at hReal
  let f := fun θ : ℝ => poissonKernel 0 w (site θ) * (B (site θ)).re
  have hcircle (θ : ℝ) : circleMap 0 1 θ = site θ := by
    simp only [circleMap, ofReal_one, one_mul, zero_add, site]
  have hbase : (2 * Real.pi)⁻¹ * (∫ θ : ℝ in 0..2 * Real.pi, f θ) = (B w).re := by
    simpa only [Real.circleAverage_def, hcircle, Function.comp_apply, Pi.smul_apply',
      Complex.reCLM_apply, Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul, K, f]
      using hReal
  have hscale : (∫ y : ℝ in 0..2 * Real.pi * q, f (y / q)) =
      q * (∫ θ : ℝ in 0..2 * Real.pi, f θ) := by
    have h := intervalIntegral.integral_comp_div (a := 0) (b := 2 * Real.pi * q) f hq.ne'
    rw [zero_div, mul_div_cancel_right₀ _ hq.ne', smul_eq_mul] at h
    exact h
  change (2 * Real.pi * q)⁻¹ * (∫ y : ℝ in 0..2 * Real.pi * q, f (y / q)) = (B w).re
  rw [hscale, ← hbase]
  field_simp [hq.ne', Real.pi_ne_zero]
theorem periodicPoisson_eq_left_exponent {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℝ}
    (hq : 0 < q) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {z : ℂ} (hz : z.re < 0) :
    periodicPoisson hq p hp z = (logOnClosedDisk hq p hp (Complex.exp (z / (q : ℂ)))).re :=
  periodicPoisson_eq_real_part hq (diffContOnCl_logOnClosedDisk hq p hp) hz
theorem left_radial_potential_eq_periodicPoisson {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℝ}
    (hq : 0 < q) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {z : ℂ} (hz : z.re < 0) :
    -q * Real.log ‖closedInverse hq p hp (Complex.exp (z / (q : ℂ)))‖ =
      -z.re + periodicPoisson hq p hp z := by
  let w := Complex.exp (z / (q : ℂ))
  let v := closedInverse hq p hp w
  have hw : w ∈ disk := by
    rw [mem_disk]
    change ‖Complex.exp (z / (q : ℂ))‖ < 1
    rw [norm_exp, Real.exp_lt_one_iff, Complex.div_ofReal_re]
    exact div_neg_of_neg_of_pos hz hq
  have hJ : BoundaryRadial.diskMap q p v = w :=
    (closedInverse_spec hq p hp (mem_closedDisk.mpr (mem_disk.mp hw).le)).2
  have hnorm : ‖v‖ * Real.exp ((exponent p v).re / q) = Real.exp (z.re / q) := by
    simpa only [BoundaryRadial.diskMap, norm_mul, Complex.norm_exp, Complex.div_ofReal_re, w]
      using congrArg norm hJ
  have hv : ‖v‖ ≠ 0 := by
    intro he
    rw [he, zero_mul] at hnorm
    exact (Real.exp_pos _).ne' hnorm.symm
  have hlog := congrArg Real.log hnorm
  rw [Real.log_mul hv (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
  have he : ((exponent p v).re - z.re) / q = -Real.log ‖v‖ := by
    rw [sub_div]
    linarith only [hlog]
  rw [periodicPoisson_eq_left_exponent hq p hp hz]
  change -q * Real.log ‖v‖ = -z.re + (exponent p v).re
  calc
    _ = -Real.log ‖v‖ * q := by ring
    _ = (exponent p v).re - z.re := ((div_eq_iff hq.ne').mp he).symm
    _ = _ := by ring
end Krzyz.BoundaryTrace
end Replay_BoundaryCapPoisson
noncomputable section Replay_BoundaryCapLineKernel
open Filter Set Complex
open scoped Topology
namespace Krzyz.BoundaryCapMap
def cayleyToDisk (z : ℂ) : ℂ := (z - 1) / (z + 1)
theorem normSq_add_one_sub_normSq_sub_one (z : ℂ) :
    normSq (z + 1) - normSq (z - 1) = 4 * z.re := by
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, one_re, one_im, add_zero, sub_zero]
  ring
theorem normSq_cayley_difference (w z : ℂ) (hw : w + 1 ≠ 0) (hz : z + 1 ≠ 0) :
    normSq (cayleyToDisk w - cayleyToDisk z) =
      4 * normSq (w - z) / (normSq (w + 1) * normSq (z + 1)) := by
  have he : cayleyToDisk w - cayleyToDisk z =
      (2 * (w - z)) / ((w + 1) * (z + 1)) := by
    unfold cayleyToDisk
    field_simp [hw, hz]
    ring
  rw [he, map_div₀, map_mul, map_mul]
  have htwo : normSq (2 : ℂ) = 4 := by norm_num [normSq_apply]
  rw [htwo]
theorem poissonKernel_cayley_boundary {w z : ℂ} (hw : w.re = 0) (hz : 0 < z.re) :
    poissonKernel 0 (cayleyToDisk z) (cayleyToDisk w) =
      z.re * normSq (w + 1) / normSq (w - z) := by
  have hw1 : w + 1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    rw [add_re, hw, one_re, zero_add, zero_re] at h
    exact one_ne_zero h
  have hz1 : z + 1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    rw [add_re, one_re, zero_re] at h
    linarith only [h, hz]
  have hwz : w - z ≠ 0 := by
    intro he
    have h := congrArg Complex.re (sub_eq_zero.mp he)
    rw [hw] at h
    exact hz.ne' h.symm
  have hsw : normSq (w + 1) ≠ 0 := (normSq_pos.mpr hw1).ne'
  have hsz : normSq (z + 1) ≠ 0 := (normSq_pos.mpr hz1).ne'
  have hswz : normSq (w - z) ≠ 0 := (normSq_pos.mpr hwz).ne'
  have hunit : normSq (cayleyToDisk w) = 1 := by
    rw [cayleyToDisk, map_div₀]
    have h := normSq_add_one_sub_normSq_sub_one w
    rw [hw, mul_zero, sub_eq_zero] at h
    rw [← h, div_self hsw]
  have hrad : 1 - normSq (cayleyToDisk z) = (4 * z.re) / normSq (z + 1) := by
    rw [cayleyToDisk, map_div₀, ← normSq_add_one_sub_normSq_sub_one]
    simpa only [div_self hsz] using
      (sub_div (normSq (z + 1)) (normSq (z - 1)) (normSq (z + 1))).symm
  simp only [poissonKernel_def, sub_zero, ← normSq_eq_norm_sq]
  rw [hunit, hrad, normSq_cayley_difference w z hw1 hz1]
  field_simp [hsw, hsz, hswz]
def cayleyFromDisk (w : ℂ) : ℂ := (1 + w) / (1 - w)
theorem cayleyFromDisk_re (w : ℂ) :
    (cayleyFromDisk w).re = (1 - normSq w) / normSq (1 - w) := by
  rw [cayleyFromDisk, Complex.div_re, ← add_div]
  congr 1
  simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, zero_add, zero_sub, normSq_apply]
  ring
theorem cayleyFromDisk_re_pos {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (cayleyFromDisk w).re := by
  rw [cayleyFromDisk_re, normSq_eq_norm_sq]
  apply div_pos
  · have hpos : 0 < 1 + ‖w‖ := by linarith only [norm_nonneg w]
    nlinarith only [mul_pos (sub_pos.mpr hw) hpos]
  · apply normSq_pos.mpr
    intro he
    have h := sub_eq_zero.mp he
    rw [← h, norm_one] at hw
    exact lt_irrefl _ hw
theorem cayleyFromDisk_re_eq_zero {w : ℂ} (hw : ‖w‖ = 1) :
    (cayleyFromDisk w).re = 0 := by
  rw [cayleyFromDisk_re, normSq_eq_norm_sq, hw, one_pow, sub_self, zero_div]
theorem tendsto_norm_cayleyFromDisk_at_one :
    Filter.Tendsto (fun w => ‖cayleyFromDisk w‖) (𝓝[≠] (1 : ℂ)) Filter.atTop := by
  have hnorm : (fun w => ‖cayleyFromDisk w‖) =
      fun w : ℂ => ‖1 + w‖ * ‖1 - w‖⁻¹ := by
    funext w
    rw [cayleyFromDisk, norm_div, div_eq_mul_inv]
  rw [hnorm]
  have hnum : Filter.Tendsto (fun w : ℂ => ‖1 + w‖) (𝓝[≠] (1 : ℂ)) (𝓝 2) := by
    have hv : ContinuousAt (fun w : ℂ => ‖1 + w‖) 1 := by fun_prop
    simpa only [one_add_one_eq_two, Complex.norm_two] using hv.tendsto.mono_left nhdsWithin_le_nhds
  have hinv : Filter.Tendsto (fun w : ℂ => ‖1 - w‖⁻¹) (𝓝[≠] (1 : ℂ)) Filter.atTop := by
    have hd : Tendsto (fun w : ℂ => ‖1 - w‖) (𝓝[≠] (1 : ℂ)) (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hc : ContinuousAt (fun w : ℂ => ‖1 - w‖) 1 := by fun_prop
        simpa only [sub_self, norm_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw))
    exact tendsto_inv_nhdsGT_zero.comp hd
  exact hnum.pos_mul_atTop (by norm_num) hinv
theorem cayleyToDisk_norm_lt_one {z : ℂ} (hz : 0 < z.re) : ‖cayleyToDisk z‖ < 1 := by
  have hdelta := normSq_add_one_sub_normSq_sub_one z
  have hstrict : normSq (z - 1) < normSq (z + 1) := by
    linarith only [hdelta, hz]
  simp only [normSq_eq_norm_sq] at hstrict
  have hn : ‖z - 1‖ < ‖z + 1‖ := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg (norm_nonneg (z - 1)) (norm_nonneg (z + 1)))
    nlinarith only [hstrict, hprod]
  have hpos := (norm_nonneg (z - 1)).trans_lt hn
  rw [cayleyToDisk, norm_div, div_lt_one hpos]
  exact hn
theorem cayleyFromDisk_toDisk {z : ℂ} (hz : z + 1 ≠ 0) :
    cayleyFromDisk (cayleyToDisk z) = z := by
  have hplus : 1 + cayleyToDisk z = (2 * z) / (z + 1) := by
    unfold cayleyToDisk
    field_simp [hz]
    ring
  have hminus : 1 - cayleyToDisk z = 2 / (z + 1) := by
    unfold cayleyToDisk
    field_simp [hz]
    ring
  rw [cayleyFromDisk, hplus, hminus, div_div_div_cancel_right₀ hz,
    mul_comm (2 : ℂ), mul_div_cancel_right₀ _ two_ne_zero]
theorem cayleyToDisk_norm_eq_one {z : ℂ} (hz : z.re = 0) : ‖cayleyToDisk z‖ = 1 := by
  have h₁ : z + 1 ≠ 0 := by
    intro h
    have e := congrArg Complex.re h
    rw [add_re, hz, one_re, zero_add, zero_re] at e
    exact one_ne_zero e
  have hdelta := normSq_add_one_sub_normSq_sub_one z
  rw [hz, mul_zero, sub_eq_zero, normSq_eq_norm_sq, normSq_eq_norm_sq] at hdelta
  have hnorm : ‖z + 1‖ = ‖z - 1‖ := by
    have he : (‖z + 1‖ - ‖z - 1‖) * (‖z + 1‖ + ‖z - 1‖) = 0 := by
      nlinarith only [hdelta]
    have hpos := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h₁) (norm_nonneg (z - 1))
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hpos.ne')
  rw [cayleyToDisk, norm_div, ← hnorm, div_self (norm_ne_zero_iff.mpr h₁)]
theorem cayleyToDisk_ne_one {z : ℂ} (hz : z + 1 ≠ 0) : cayleyToDisk z ≠ 1 := by
  intro he
  have h := (div_eq_iff hz).mp he
  rw [one_mul] at h
  have h₂ : (2 : ℂ) = 0 := by calc
      (2 : ℂ) = (z + 1) - (z - 1) := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  exact two_ne_zero h₂
end Krzyz.BoundaryCapMap
end Replay_BoundaryCapLineKernel
noncomputable section Replay_BoundaryCapCayleyAngle
open Complex Set MeasureTheory
namespace Krzyz.BoundaryCapMap
def cayleyCircleAngle (y : ℝ) : ℝ := Real.pi - 2 * Real.arctan y
theorem hasDerivAt_cayleyCircleAngle (y : ℝ) :
    HasDerivAt cayleyCircleAngle (-(2 / (1 + y ^ 2))) y := by
  change HasDerivAt (fun x : ℝ => Real.pi - 2 * Real.arctan x) (-(2 / (1 + y ^ 2))) y
  simpa only [mul_one_div] using
    ((Real.hasDerivAt_arctan y).const_mul (2 : ℝ)).const_sub Real.pi
theorem cayleyCircleAngle_mem (y : ℝ) :
    cayleyCircleAngle y ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
  obtain ⟨hl, hr⟩ := Real.arctan_mem_Ioo y
  exact ⟨by unfold cayleyCircleAngle; linarith only [hr],
    by unfold cayleyCircleAngle; linarith only [hl]⟩
theorem poissonKernel_cayley_mul_abs_angle_deriv (y : ℝ) {z : ℂ} (hz : 0 < z.re) :
    poissonKernel 0 (cayleyToDisk z) (cayleyToDisk ((y : ℂ) * I)) *
        |-(2 / (1 + y ^ 2))| =
      2 * z.re / normSq ((y : ℂ) * I - z) := by
  have hreal : (((y : ℂ) * I)).re = 0 := by simp
  have hnorm : normSq ((y : ℂ) * I + 1) = 1 + y ^ 2 := by
    simp only [normSq_apply, add_re, add_im, mul_I_re, mul_I_im, ofReal_im, ofReal_re,
      neg_zero, one_re, one_im, zero_add, add_zero]
    ring
  have hpos : 0 < 1 + y ^ 2 := by positivity
  rw [poissonKernel_cayley_boundary hreal hz, hnorm, abs_neg, abs_of_pos (div_pos two_pos hpos)]
  field_simp
theorem cayleyToDisk_imaginary_eq_exp (y : ℝ) :
    cayleyToDisk ((y : ℂ) * I) = exp ((cayleyCircleAngle y : ℂ) * I) := by
  have hpos : 0 < 1 + y ^ 2 := by positivity
  have hs := Real.sq_sqrt hpos.le
  have hcos : Real.cos (Real.arctan y) ^ 2 = 1 / (1 + y ^ 2) := by
    rw [Real.cos_arctan, div_pow, one_pow, hs]
  have hprod : Real.sin (Real.arctan y) * Real.cos (Real.arctan y) =
      y / (1 + y ^ 2) := by
    rw [Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, mul_one, ← pow_two, hs]
  have hre : Real.cos (cayleyCircleAngle y) = (y ^ 2 - 1) / (1 + y ^ 2) := by
    rw [cayleyCircleAngle, Real.cos_pi_sub, Real.cos_two_mul, hcos]
    field_simp [hpos.ne']
    ring
  have him : Real.sin (cayleyCircleAngle y) = 2 * y / (1 + y ^ 2) := by
    rw [cayleyCircleAngle, Real.sin_pi_sub, Real.sin_two_mul, mul_assoc, hprod, mul_div_assoc]
  rw [cayleyToDisk, exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hre, him]
  apply Complex.ext
  · simp only [Complex.div_re, add_re, add_im, sub_im, mul_I_re, mul_I_im, ofReal_im, ofReal_re,
      neg_zero, sub_re, one_re, one_im, zero_sub, zero_add, add_zero, sub_zero,
      normSq_apply]
    ring
  · simp only [Complex.div_im, add_im, mul_I_re, mul_I_im, ofReal_im, ofReal_re,
      neg_zero, sub_re, sub_im, add_re, one_re, one_im, zero_sub, zero_add,
      add_zero, sub_zero, normSq_apply]
    ring
theorem cayleyCircleAngle_strictAnti : StrictAnti cayleyCircleAngle := by
  intro x y hxy
  unfold cayleyCircleAngle
  have h := Real.arctan_strictMono hxy
  linarith only [h]
theorem range_cayleyCircleAngle : range cayleyCircleAngle = Ioo 0 (2 * Real.pi) := by
  ext θ
  constructor
  · rintro ⟨y, rfl⟩
    exact cayleyCircleAngle_mem y
  · intro hθ
    let t := (Real.pi - θ) / 2
    have ht : t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor
      · dsimp only [t]
        linarith only [hθ.2]
      · dsimp only [t]
        linarith only [hθ.1]
    refine ⟨Real.tan t, ?_⟩
    rw [cayleyCircleAngle, Real.arctan_tan ht.1 ht.2]
    dsimp only [t]
    ring
theorem integral_cayleyCircleAngle (f : ℝ → ℝ) :
    (∫ θ : ℝ in 0..2 * Real.pi, f θ) =
      ∫ y : ℝ, |-(2 / (1 + y ^ 2))| * f (cayleyCircleAngle y) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := (univ : Set ℝ))
    MeasurableSet.univ (fun y _ => (hasDerivAt_cayleyCircleAngle y).hasDerivWithinAt)
    cayleyCircleAngle_strictAnti.injective.injOn f
  rw [image_univ, range_cayleyCircleAngle, Measure.restrict_univ] at h
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  simpa only [smul_eq_mul] using h
theorem re_eq_linePoisson_cayley {A : ℂ → ℂ}
    (hA : DiffContOnCl ℂ A (Metric.ball 0 1)) {z : ℂ} (hz : 0 < z.re) :
    (A (cayleyToDisk z)).re =
      Real.pi⁻¹ * ∫ y : ℝ, z.re / normSq ((y : ℂ) * I - z) *
        (A (cayleyToDisk ((y : ℂ) * I))).re := by
  let w := cayleyToDisk z
  have hwn : ‖w‖ < 1 := cayleyToDisk_norm_lt_one hz
  have hw : w ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hwn
  let K := poissonKernel 0 w
  have hK : ContinuousOn K (Metric.sphere (0 : ℂ) 1) := by
    unfold K
    rw [funext (poissonKernel_def 0 w)]
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro u hu
      apply pow_ne_zero
      apply norm_ne_zero_iff.mpr
      rw [sub_zero, sub_zero]
      intro he
      have hnu : ‖u‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hu
      exact hwn.ne (by rwa [sub_eq_zero.mp he] at hnu)
  have hAc : ContinuousOn A (Metric.sphere (0 : ℂ) 1) := by
    apply hA.2.mono
    rw [closure_ball _ one_ne_zero]
    exact Metric.sphere_subset_closedBall
  have hInt := ContinuousOn.circleIntegrable (show (0 : ℝ) ≤ 1 from zero_le_one)
    (hK.smul hAc)
  have hReal := Complex.reCLM.circleAverage_comp_comm hInt
  have hP : Real.circleAverage (K • A) 0 1 = A w := hA.circleAverage_poissonKernel_smul hw
  rw [hP] at hReal
  let f := fun θ : ℝ => K (exp ((θ : ℂ) * I)) * (A (exp ((θ : ℂ) * I))).re
  have hcircle (θ : ℝ) : circleMap 0 1 θ = exp ((θ : ℂ) * I) := by
    simp only [circleMap, ofReal_one, one_mul, zero_add]
  have hbase : (2 * Real.pi)⁻¹ * (∫ θ : ℝ in 0..2 * Real.pi, f θ) = (A w).re := by
    simpa only [Real.circleAverage_def, hcircle, Function.comp_apply, Pi.smul_apply',
      Complex.reCLM_apply, Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul, f] using hReal
  have hsub (y : ℝ) :
      |-(2 / (1 + y ^ 2))| * f (cayleyCircleAngle y) =
        2 * (z.re / normSq ((y : ℂ) * I - z) * (A (cayleyToDisk ((y : ℂ) * I))).re) := by
    rw [show f (cayleyCircleAngle y) =
        K (cayleyToDisk ((y : ℂ) * I)) * (A (cayleyToDisk ((y : ℂ) * I))).re from by
        unfold f
        rw [cayleyToDisk_imaginary_eq_exp]]
    rw [← mul_assoc, mul_comm |-(2 / (1 + y ^ 2))|, poissonKernel_cayley_mul_abs_angle_deriv y hz]
    ring
  rw [← hbase, integral_cayleyCircleAngle f]
  simp_rw [hsub]
  rw [MeasureTheory.integral_const_mul, ← mul_assoc]
  have hscale : (2 * Real.pi)⁻¹ * 2 = Real.pi⁻¹ := by field_simp [Real.pi_ne_zero]
  rw [hscale]
end Krzyz.BoundaryCapMap
end Replay_BoundaryCapCayleyAngle
noncomputable section Replay_BoundaryCapTraceMatch
open Filter Set Complex Krzyz.AtomMotion
open scoped BigOperators Topology
namespace Krzyz.BoundaryCapMap
open BoundaryClosed
theorem analyticAt_cap_coordinate {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Shape ι) {c : ℝ} {w : ℂ} (hw : w ∈ sector c)
    (hsite : ∀ i, site (p.1 i) ≠ w) :
    AnalyticAt ℂ (coordinate c n p) w := by
  have hH : AnalyticAt ℂ (exponent p) w := by
    unfold exponent
    apply Finset.analyticAt_fun_sum
    intro i _
    unfold kernel
    exact analyticAt_const.mul ((analyticAt_const.add analyticAt_id).div
      (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr (hsite i)))
  exact (analyticAt_const.mul (analyticOnNhd_rotatedLog c w hw)).add hH
theorem exists_local_inverse_disk_match {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {c : ℝ} {w : ℂ}
    (hw : w ∈ sector c) (hD : w ∈ disk)
    (hsite : ∀ i, site (p.1 i) ≠ w) (hcrit : ContourAtomMotion.phaseDeriv n p w ≠ 0) :
    ∃ W : ℂ → ℂ, AnalyticAt ℂ W (coordinate c n p w) ∧ W (coordinate c n p w) = w ∧
      HasDerivAt W (((n : ℂ) / w * ContourAtomMotion.phaseDeriv n p w)⁻¹)
        (coordinate c n p w) ∧
      (∀ᶠ z in 𝓝 (coordinate c n p w), coordinate c n p (W z) = z) ∧
      (∀ᶠ v in 𝓝 w, W (coordinate c n p v) = v) ∧
      (∀ᶠ z in 𝓝[{v : ℂ | v.re < 0}] coordinate c n p w,
        W z = closedInverse (q := (n : ℝ)) (Nat.cast_pos.mpr hn) p hp
          (Complex.exp (z / (n : ℂ)))) := by
  let F := coordinate c n p
  let y := F w
  have hw0 : w ≠ 0 := by
    rw [← exp_rotatedLog hw]
    exact exp_ne_zero _
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hA : AnalyticAt ℂ F w := analyticAt_cap_coordinate n p hw hsite
  have hF := hasDerivAt_coordinate n hn p hw hsite
  have hder : deriv F w ≠ 0 := hF.deriv.trans_ne (mul_ne_zero (div_ne_zero hq0 hw0) hcrit)
  let W := hA.hasStrictDerivAt.localInverse F _ w hder
  have hleft : ∀ᶠ v in 𝓝 w, W (F v) = v := hA.hasStrictDerivAt.eventually_left_inverse hder
  have hright : ∀ᶠ z in 𝓝 y, F (W z) = z := hA.hasStrictDerivAt.eventually_right_inverse hder
  have hW0 : W y = w := hleft.self_of_nhds
  have hWA : AnalyticAt ℂ W y := hA.analyticAt_localInverse hder
  have hWd : HasDerivAt W ((deriv F w)⁻¹) y :=
    (hA.hasStrictDerivAt.to_localInverse hder).hasDerivAt
  have hWd' : HasDerivAt W (((n : ℂ) / w * ContourAtomMotion.phaseDeriv n p w)⁻¹) y :=
    hWd.congr_deriv (congrArg Inv.inv hF.deriv)
  have hWlim : Tendsto W (𝓝 y) (𝓝 w) := by
    simpa only [hW0] using hWA.continuousAt.tendsto
  have hWS := hWlim.eventually ((isOpen_sector c).mem_nhds hw)
  have hWD := hWlim.eventually (Metric.isOpen_ball.mem_nhds hD)
  refine ⟨W, hWA, hW0, hWd', hright, hleft, ?_⟩
  filter_upwards [hWS.filter_mono nhdsWithin_le_nhds, hWD.filter_mono nhdsWithin_le_nhds,
    hright.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hzS hzD hzF hzL
  have hJ : BoundaryRadial.diskMap (n : ℝ) p (W z) = Complex.exp (z / (n : ℂ)) := by
    have h := (exp_coordinate_div n hn p hzS).symm
    change W z * Complex.exp (exponent p (W z) / (n : ℂ)) =
      Complex.exp (F (W z) / (n : ℂ)) at h
    rw [hzF] at h
    simpa only [BoundaryRadial.diskMap, Complex.ofReal_natCast] using h
  have hJdisk : Complex.exp (z / (n : ℂ)) ∈ disk := by
    rw [mem_disk, norm_exp, Real.exp_lt_one_iff, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
    exact div_neg_of_neg_of_pos hzL hq
  have hdom : W z ∈ BoundaryInverse.domain (n : ℝ) p := by
    refine ⟨hzD, ?_⟩
    rw [hJ]
    exact hJdisk
  rw [← hJ]
  exact (closedInverse_diskMap hq p hp (Or.inl hdom)).symm
theorem rotatedLog_re_eq_log_norm {c : ℝ} {w : ℂ} (hw : w ∈ sector c) :
    (rotatedLog c w).re = Real.log ‖w‖ := by
  have h := congrArg norm (exp_rotatedLog hw)
  rw [Complex.norm_exp] at h
  exact (Real.log_exp _).symm.trans (congrArg Real.log h)
theorem coordinate_rightCapInverse_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    {z : ℂ} (hz : z ∈ rightHalfPlane) :
    coordinate ((a + b) / 2) n p
      (rightCapInverse n p (rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij) z) = z := by
  let e := rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij
  change coordinate ((a + b) / 2) n p (rightCapInverse n p e z) = z
  rw [rightCapInverse, dif_pos hz]
  exact congrArg (fun y : rightHalfPlane => (y : ℂ)) (e.apply_symm_apply ⟨z, hz⟩)
theorem mem_cap_of_positive_real_coordinate {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    {v : ℂ} (hv : v ∈ sector ((a + b) / 2)) (hvD : v ∈ disk)
    (harg : (rotatedLog ((a + b) / 2) v).im ∈ Ioo a b)
    (hreal : 0 < (coordinate ((a + b) / 2) n p v).re) :
    v ∈ rightCap (n : ℝ) p a b := by
  let L := rotatedLog ((a + b) / 2) v
  let s := -L.re
  have hv0 : v ≠ 0 := by rw [← exp_rotatedLog hv]; exact exp_ne_zero _
  have hs : 0 < s := neg_pos.mpr (by
    change L.re < 0
    rw [show L.re = Real.log ‖v‖ from rotatedLog_re_eq_log_norm hv]
    exact Real.log_neg (norm_pos_iff.mpr hv0) (mem_disk.mp hvD))
  have hpolar : BoundaryRadial.point (site L.im) s = v := by
    unfold BoundaryRadial.point site
    rw [Complex.ofReal_exp, ← Complex.exp_add, show -s = L.re by exact neg_neg _, Complex.re_add_im]
    exact exp_rotatedLog hv
  have hJ : 1 < ‖BoundaryRadial.diskMap (n : ℝ) p (BoundaryRadial.point (site L.im) s)‖ := by
    rw [hpolar]
    simpa only [BoundaryRadial.diskMap, Complex.ofReal_natCast] using
      (coordinate_re_pos_iff n hn p hv).mp hreal
  rw [BoundaryInverse.diskMap_point_eq_point, BoundaryRadial.norm_point (norm_site _),
    ← Real.exp_zero, Real.exp_lt_exp] at hJ
  have hsr := (radial_neg_iff_lt_zeroRadius (Nat.cast_pos.mpr hn) p hp L.im hs).mp (neg_pos.mp hJ)
  exact (mem_rightCap_iff (n : ℝ) p hwidth hpos v).mpr ⟨hv, harg, hs, hsr⟩
theorem exists_shared_local_inverse_at_inner_arc {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b θ : ℝ}
    (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t) (hθ : θ ∈ Ioo a b)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hregular : ContourAtomMotion.phaseDeriv n p (boundaryPoint (n : ℝ) p θ) ≠ 0) :
    let w := boundaryPoint (n : ℝ) p θ
    let y := coordinate ((a + b) / 2) n p w
    ∃ W : ℂ → ℂ, AnalyticAt ℂ W y ∧ W y = w ∧
      HasDerivAt W (((n : ℂ) / w * ContourAtomMotion.phaseDeriv n p w)⁻¹) y ∧
      (∀ᶠ z in 𝓝 y, coordinate ((a + b) / 2) n p (W z) = z) ∧
      (∀ᶠ z in 𝓝[{v : ℂ | v.re < 0}] y,
        W z = closedInverse (q := (n : ℝ)) (Nat.cast_pos.mpr hn) p hp
          (Complex.exp (z / (n : ℂ)))) ∧
      (∀ᶠ z in 𝓝[rightHalfPlane] y,
        W z = rightCapInverse n p (rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij) z) := by
  dsimp only
  let w := boundaryPoint (n : ℝ) p θ
  let c := (a + b) / 2
  let y := coordinate c n p w
  let ρ := zeroRadius (n : ℝ) p θ
  have hwPolar : w = Complex.exp (((-ρ : ℝ) : ℂ) + (θ : ℂ) * I) := by
    simp only [w, boundaryPoint, ρ, BoundaryRadial.point, site, Complex.exp_add, ← Complex.ofReal_exp]
  have hw : w ∈ sector c := by
    rw [hwPolar]
    exact (sector_and_rotatedLog_of_angle (x := -ρ) hwidth hθ.1.le hθ.2.le).1
  have hA0 : (rotatedLog c w).im = θ := by
    rw [hwPolar, (sector_and_rotatedLog_of_angle (x := -ρ) hwidth hθ.1.le hθ.2.le).2]
    simp
  have hD : w ∈ disk := by
    rw [mem_disk]
    change ‖BoundaryRadial.point (site θ) ρ‖ < 1
    rw [BoundaryRadial.norm_point (norm_site _), Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (hpos θ hθ)
  have hsite (i : ι) : site (p.1 i) ≠ w := by
    intro he
    have hd := mem_disk.mp hD
    rw [← he, norm_site] at hd
    exact lt_irrefl _ hd
  obtain ⟨W, hWA, hW0, hWd, hF, _, hleft⟩ :=
    exists_local_inverse_disk_match n hn p hp hw hD hsite hregular
  refine ⟨W, hWA, hW0, hWd, hF, hleft, ?_⟩
  have hWlim : Tendsto W (𝓝 y) (𝓝 w) := by
    simpa only [hW0] using hWA.continuousAt.tendsto
  have hargLim : Tendsto (fun z => (rotatedLog c (W z)).im) (𝓝 y) (𝓝 θ) := by
    rw [← hA0]
    exact (Complex.continuous_im.continuousAt.tendsto.comp
      (hasDerivAt_rotatedLog hw).continuousAt.tendsto).comp hWlim
  have harg := hargLim.eventually (isOpen_Ioo.mem_nhds hθ)
  have hWD := hWlim.eventually (Metric.isOpen_ball.mem_nhds hD)
  have hWS := hWlim.eventually ((isOpen_sector c).mem_nhds hw)
  filter_upwards [harg.filter_mono nhdsWithin_le_nhds, hWD.filter_mono nhdsWithin_le_nhds,
    hWS.filter_mono nhdsWithin_le_nhds, hF.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hzA hzD hzS hzF hzR
  have hzReal : 0 < (coordinate c n p (W z)).re := by
    rw [hzF]
    exact hzR
  have hzCap := mem_cap_of_positive_real_coordinate n hn p hp hwidth hpos hzS hzD hzA hzReal
  let e := rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij
  let v : rightCap (n : ℝ) p a b := ⟨W z, hzCap⟩
  have he : e v = ⟨z, hzR⟩ := Subtype.ext hzF
  change W z = rightCapInverse n p e z
  rw [rightCapInverse, dif_pos hzR, ← he]
  exact (congrArg (fun u : rightCap (n : ℝ) p a b => (u : ℂ)) (e.symm_apply_apply v)).symm
theorem coordinate_inner_arc_eq_imaginary {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b θ : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hθ : θ ∈ Icc a b) :
    coordinate ((a + b) / 2) n p (boundaryPoint (n : ℝ) p θ) =
      ((((n : ℝ) * boundaryAngle (n : ℝ) p θ : ℝ) : ℂ) * I) := by
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS : boundaryPoint (n : ℝ) p θ ∈ sector ((a + b) / 2) := by
    simpa only [boundaryPoint, BoundaryRadial.point, site, Complex.exp_add, ← Complex.ofReal_exp] using
      (sector_and_rotatedLog_of_angle (x := -zeroRadius (n : ℝ) p θ) hwidth hθ.1 hθ.2).1
  have hnorm : ‖BoundaryRadial.diskMap (n : ℝ) p (boundaryPoint (n : ℝ) p θ)‖ = 1 := by
    rw [diskMap_boundaryPoint hq p hp, norm_site]
  have hreal := (coordinate_re_eq_zero_iff n hn p hS).mpr
    (by simpa only [BoundaryRadial.diskMap, Complex.ofReal_natCast] using hnorm)
  have himag := coordinate_im_inner_arc n hn p hwidth hθ
  apply Complex.ext
  · simpa only [Complex.mul_I_re, ofReal_im, neg_zero] using hreal
  · simpa only [capParam, one_mul, boundaryPoint, Complex.mul_I_im, ofReal_re] using himag
theorem hasDerivAt_shared_radial_potential {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) {c : ℝ} {w y : ℂ} {W : ℂ → ℂ}
    (hw : w ∈ sector c) (hcrit : ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hW0 : W y = w)
    (hW : HasDerivAt W (((n : ℂ) / w * ContourAtomMotion.phaseDeriv n p w)⁻¹) y) :
    HasDerivAt (fun z => -(n : ℂ) * rotatedLog c (W z))
      (-(ContourAtomMotion.phaseDeriv n p w)⁻¹) y := by
  have hw0 : w ≠ 0 := by
    rw [← exp_rotatedLog hw]
    exact exp_ne_zero _
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hLog : HasDerivAt (rotatedLog c) (W y)⁻¹ (W y) := by
    rw [hW0]
    exact hasDerivAt_rotatedLog hw
  have h := ((hLog.comp y hW).const_mul (-(n : ℂ)))
  refine h.congr_deriv ?_
  rw [hW0]
  field_simp [hw0, hn0, hcrit]
theorem hasDerivAt_shared_radial_normal {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) {c : ℝ} {w y : ℂ} {W : ℂ → ℂ}
    (hw : w ∈ sector c) (hcrit : ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hW0 : W y = w)
    (hW : HasDerivAt W (((n : ℂ) / w * ContourAtomMotion.phaseDeriv n p w)⁻¹) y) :
    HasDerivAt (fun X : ℝ => -(n : ℝ) * Real.log ‖W (y + (X : ℂ))‖)
      (-(ContourAtomMotion.phaseDeriv n p w)⁻¹).re 0 := by
  let A := fun z => -(n : ℂ) * rotatedLog c (W z)
  have hA : HasDerivAt A (-(ContourAtomMotion.phaseDeriv n p w)⁻¹) y :=
    hasDerivAt_shared_radial_potential n hn p hw hcrit hW0 hW
  have hid : HasDerivAt (fun z : ℂ => z) 1 0 := hasDerivAt_id (0 : ℂ)
  have hshift : HasDerivAt (fun z : ℂ => y + z) 1 0 := hid.const_add y
  have hAz : HasDerivAt (fun z : ℂ => A (y + z)) (-(ContourAtomMotion.phaseDeriv n p w)⁻¹) 0 := by
    have hA0 : HasDerivAt A (-(ContourAtomMotion.phaseDeriv n p w)⁻¹) (y + 0) := by
      rwa [add_zero]
    simpa only [mul_one, Function.comp_def] using hA0.comp 0 hshift
  have hAz' : HasDerivAt (fun z : ℂ => A (y + z)) (-(ContourAtomMotion.phaseDeriv n p w)⁻¹)
      ((0 : ℝ) : ℂ) := by simpa only [ofReal_zero] using hAz
  have hAr := hAz'.comp_ofReal
  have hdiff : HasDerivAt (fun X : ℝ => (A (y + (X : ℂ))).re)
      (-(ContourAtomMotion.phaseDeriv n p w)⁻¹).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hAr
  have hWc : ContinuousAt (fun X : ℝ => W (y + (X : ℂ))) 0 := by
    have harg : ContinuousAt (fun X : ℝ => y + (X : ℂ)) 0 :=
      continuousAt_const.add Complex.continuous_ofReal.continuousAt
    exact ContinuousAt.comp_of_eq (f := fun X : ℝ => y + (X : ℂ)) (g := W)
      hW.continuousAt harg (by simp)
  have hs : ∀ᶠ X : ℝ in 𝓝 0, W (y + (X : ℂ)) ∈ sector c := by
    have hval : W (y + ((0 : ℝ) : ℂ)) = w := by simp only [ofReal_zero, add_zero, hW0]
    exact hWc.tendsto.eventually (hval.symm ▸ (isOpen_sector c).mem_nhds hw)
  apply hdiff.congr_of_eventuallyEq
  filter_upwards [hs] with X hX
  simp only [A, neg_mul, Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, rotatedLog_re_eq_log_norm hX]
theorem actual_normal_derivatives_at_inner_arc_of_shared {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b θ : ℝ}
    (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t) (hθ : θ ∈ Ioo a b)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hregular : ContourAtomMotion.phaseDeriv n p (boundaryPoint (n : ℝ) p θ) ≠ 0)
    {F : ℂ → ℝ} {D : ℝ}
    (hNormalAt :
      let w := boundaryPoint (n : ℝ) p θ
      let y := coordinate ((a + b) / 2) n p w
      ∀ W : ℂ → ℂ, W y = w →
        HasDerivAt W (((n : ℂ) / w * ContourAtomMotion.phaseDeriv n p w)⁻¹) y →
        HasDerivAt (fun X : ℝ => F (W (y + (X : ℂ)))) D 0) :
    let w := boundaryPoint (n : ℝ) p θ
    let y := coordinate ((a + b) / 2) n p w
    let u := F w
    let left := fun X : ℝ => if X = 0 then u else
      F (closedInverse (q := (n : ℝ)) (Nat.cast_pos.mpr hn) p hp
        (Complex.exp ((y + (X : ℂ)) / (n : ℂ))))
    let right := fun X : ℝ => if X = 0 then u else
      F (rightCapInverse n p
        (rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij) (y + (X : ℂ)))
    HasDerivWithinAt left D (Iio 0) 0 ∧ HasDerivWithinAt right D (Ioi 0) 0 := by
  dsimp only
  let w := boundaryPoint (n : ℝ) p θ
  let c := (a + b) / 2
  let y := coordinate c n p w
  have hy : y.re = 0 := by
    have h := coordinate_inner_arc_eq_imaginary n hn p hp hwidth ⟨hθ.1.le, hθ.2.le⟩
    simpa only [Complex.mul_I_re, ofReal_im, neg_zero] using congrArg Complex.re h
  obtain ⟨W, _, hW0, hWd, _, hWleft, hWright⟩ :=
    exists_shared_local_inverse_at_inner_arc n hn p hp hwidth hpos hθ hcrit hbij hregular
  have hNormal := hNormalAt W hW0 hWd
  have harg : Tendsto (fun X : ℝ => y + (X : ℂ)) (𝓝 0) (𝓝 y) := by
    have hc : ContinuousAt (fun X : ℝ => y + (X : ℂ)) 0 :=
      continuousAt_const.add Complex.continuous_ofReal.continuousAt
    simpa only [ofReal_zero, add_zero] using hc.tendsto
  have hLo : ∀ᶠ X : ℝ in 𝓝[Iio (0 : ℝ)] 0, X < 0 := self_mem_nhdsWithin
  have hHi : ∀ᶠ X : ℝ in 𝓝[Ioi (0 : ℝ)] 0, 0 < X := self_mem_nhdsWithin
  have hleft : Tendsto (fun X : ℝ => y + (X : ℂ)) (𝓝[Iio 0] 0)
      (𝓝[{v : ℂ | v.re < 0}] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨harg.mono_left nhdsWithin_le_nhds, ?_⟩
    exact hLo.mono fun X hX => by simpa only [mem_setOf_eq, Complex.add_re, ofReal_re, hy, zero_add] using hX
  have hright : Tendsto (fun X : ℝ => y + (X : ℂ)) (𝓝[Ioi 0] 0) (𝓝[rightHalfPlane] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨harg.mono_left nhdsWithin_le_nhds, ?_⟩
    exact hHi.mono fun X hX => by
      simpa only [rightHalfPlane, mem_setOf_eq, Complex.add_re, ofReal_re, hy, zero_add] using hX
  constructor
  · refine hNormal.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hLo, hleft.eventually hWleft] with X hX he
      simp only [if_neg hX.ne]
      exact congrArg F he.symm
    · simp only [if_true, ofReal_zero, add_zero, hW0]
  · refine hNormal.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hHi, hright.eventually hWright] with X hX he
      simp only [if_neg hX.ne']
      exact congrArg F he.symm
    · simp only [if_true, ofReal_zero, add_zero, hW0]
theorem actual_radial_normal_derivatives_at_inner_arc {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) {a b θ : ℝ}
    (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t) (hθ : θ ∈ Ioo a b)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hregular : ContourAtomMotion.phaseDeriv n p (boundaryPoint (n : ℝ) p θ) ≠ 0) :
    let w := boundaryPoint (n : ℝ) p θ
    let y := coordinate ((a + b) / 2) n p w
    let u := -(n : ℝ) * Real.log ‖w‖
    let D := (-(ContourAtomMotion.phaseDeriv n p w)⁻¹).re
    let left := fun X : ℝ => if X = 0 then u else
      -(n : ℝ) * Real.log ‖closedInverse (q := (n : ℝ)) (Nat.cast_pos.mpr hn) p hp
        (Complex.exp ((y + (X : ℂ)) / (n : ℂ)))‖
    let right := fun X : ℝ => if X = 0 then u else
      -(n : ℝ) * Real.log ‖rightCapInverse n p
        (rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij) (y + (X : ℂ))‖
    HasDerivWithinAt left D (Iio 0) 0 ∧ HasDerivWithinAt right D (Ioi 0) 0 := by
  have hw : boundaryPoint (n : ℝ) p θ ∈ sector ((a + b) / 2) := by
    simpa only [boundaryPoint, BoundaryRadial.point, site, Complex.exp_add, ← Complex.ofReal_exp] using
      (sector_and_rotatedLog_of_angle (x := -zeroRadius (n : ℝ) p θ) hwidth hθ.1.le hθ.2.le).1
  exact actual_normal_derivatives_at_inner_arc_of_shared n hn p hp hwidth hpos hθ hcrit hbij hregular
    (F := fun w => -(n : ℝ) * Real.log ‖w‖)
    (D := (-(ContourAtomMotion.phaseDeriv n p (boundaryPoint (n : ℝ) p θ))⁻¹).re)
    (fun _ hW0 hWd => hasDerivAt_shared_radial_normal n hn p hw hregular hW0 hWd)
end Krzyz.BoundaryCapMap
end Replay_BoundaryCapTraceMatch
noncomputable section Replay_BoundaryCapRightPotential
open Filter Set Complex Krzyz.AtomMotion
open scoped Topology
namespace Krzyz.BoundaryCapMap
open BoundaryClosed
def rightRadialPotential {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι)
    {a b : ℝ} (e : rightCap (n : ℝ) p a b ≃ₜ rightHalfPlane) (z : ℂ) : ℝ :=
  -(n : ℝ) * Real.log ‖rightCapInverse n p e z‖
theorem rightCapInverse_mem {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι)
    {a b : ℝ} (e : rightCap (n : ℝ) p a b ≃ₜ rightHalfPlane)
    {z : ℂ} (hz : z ∈ rightHalfPlane) :
    rightCapInverse n p e z ∈ rightCap (n : ℝ) p a b := by
  rw [rightCapInverse, dif_pos hz]
  exact (e.symm ⟨z, hz⟩).property
theorem tendsto_rightCapInverse_at_infinity {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hsector : closure (rightCap (n : ℝ) p a b) ⊆ sector ((a + b) / 2))
    (hsole : ∀ j, j ≠ i → site (p.1 j) ∉ closure (rightCap (n : ℝ) p a b)) :
    Tendsto (rightCapInverse n p (rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij))
      ((Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 rightHalfPlane) (𝓝 (site (p.1 i))) := by
  let D := rightCap (n : ℝ) p a b
  let a₀ := site (p.1 i)
  let F := coordinate ((a + b) / 2) n p
  let e := rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij
  let G := rightCapInverse n p e
  let l := (Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 rightHalfPlane
  have hD : Bornology.IsBounded D := Metric.isBounded_ball.subset
    (rightCap_subset_disk_and_mapsTo n hn p hp hwidth hpos).1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := closure D \ Metric.ball a₀ ε
  have hK : IsCompact K := hD.isCompact_closure.diff Metric.isOpen_ball
  have hF : ContinuousOn F K := by
    intro w hw
    have haway (j : ι) : site (p.1 j) ≠ w := by
      intro he
      by_cases hj : j = i
      · subst j
        exact hw.2 (he ▸ Metric.mem_ball_self hε)
      · exact hsole j hj (he.symm ▸ hw.1)
    exact (hasDerivAt_coordinate n hn p (hsector hw.1) haway).continuousAt.continuousWithinAt
  obtain ⟨R, hR⟩ := (hK.image_of_continuousOn hF).isBounded.exists_norm_le
  have hLarge' : ∀ᶠ z : ℂ in Filter.comap (norm : ℂ → ℝ) atTop, R + 1 ≤ ‖z‖ :=
    preimage_mem_comap (Ici_mem_atTop (R + 1))
  have hLarge : ∀ᶠ z : ℂ in l, R + 1 ≤ ‖z‖ :=
    Eventually.filter_mono inf_le_left hLarge'
  have hRight : ∀ᶠ z : ℂ in l, z ∈ rightHalfPlane :=
    Eventually.filter_mono inf_le_right (mem_principal_self rightHalfPlane)
  filter_upwards [hLarge, hRight] with z hz hzr
  have hGz : G z ∈ D := rightCapInverse_mem n p e hzr
  by_contra hb
  have hk : G z ∈ K := ⟨subset_closure hGz, hb⟩
  have hv : F (G z) = z := coordinate_rightCapInverse_apply n hn p hp hwidth hpos hcrit hbij hzr
  have hle := hR z ⟨G z, hk, hv⟩
  linarith
theorem sector_of_outer_ray {a b θ : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hθ : θ ∈ Icc a b) :
    site θ ∈ sector ((a + b) / 2) := by
  simpa only [site, ofReal_zero, zero_add] using
    (sector_and_rotatedLog_of_angle (x := 0) hwidth hθ.1 hθ.2).1
theorem coordinate_outer_ray_re_zero {ι : Type*} [Fintype ι] (n : ℕ) (hn : 0 < n)
    (p : Shape ι) {c θ : ℝ} (hs : site θ ∈ sector c) :
    (coordinate c n p (site θ)).re = 0 := by
  have hk (j : ι) : (kernel (p.1 j) (site θ)).re = 0 := by
    have h := BoundaryRadial.re_atomKernel_along_ray (norm_site θ) (p.1 j) 0
    simpa only [BoundaryRadial.point, neg_zero, Real.exp_zero, ofReal_one,
      one_mul, Real.sinh_zero, zero_div] using h
  have hH : (exponent p (site θ)).re = 0 := by
    simp only [exponent, Complex.re_sum, Complex.re_ofReal_mul, hk, mul_zero, Finset.sum_const_zero]
  apply (coordinate_re_eq_zero_iff n hn p hs).mpr
  rw [norm_mul, norm_site, one_mul, norm_exp, ← Complex.ofReal_natCast, Complex.div_ofReal_re,
    hH, zero_div, Real.exp_zero]
theorem tendsto_abs_outerPhase_at_pole {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (i : ι) {a b θi : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hθi : θi ∈ Icc a b)
    (hsitei : site θi = site (p.1 i)) (hi : 0 < p.2 i)
    (hdistinct : ∀ j, j ≠ i → site (p.1 j) ≠ site (p.1 i)) {J : Set ℝ}
    (hJ : J ⊆ Icc a b) (haway : ∀ θ ∈ J, site θ ≠ site (p.1 i)) :
    Tendsto (fun θ => |(coordinate ((a + b) / 2) n p (site θ)).im|)
      (𝓝[J] θi) atTop := by
  let F := coordinate ((a + b) / 2) n p
  have hsite : Continuous site := Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hArg : Tendsto site (𝓝[J] θi) (𝓝[≠] site (p.1 i)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← hsitei]
      exact (hsite.tendsto θi).mono_left nhdsWithin_le_nhds
    · have hm : ∀ᶠ θ in 𝓝[J] θi, θ ∈ J := self_mem_nhdsWithin
      exact hm.mono fun θ hθ => haway θ hθ
  have hPole : site (p.1 i) ∈ sector ((a + b) / 2) := by
    rw [← hsitei]
    exact sector_of_outer_ray hwidth hθi
  have hmag := (tendsto_norm_coordinate_at_site n p i hPole hdistinct hi).comp hArg
  apply hmag.congr'
  have hm : ∀ᶠ θ in 𝓝[J] θi, θ ∈ J := self_mem_nhdsWithin
  filter_upwards [hm] with θ hθ
  have hzero : (F (site θ)).re = 0 :=
    coordinate_outer_ray_re_zero n hn p (sector_of_outer_ray hwidth (hJ hθ))
  change ‖F (site θ)‖ = |(F (site θ)).im|
  calc
    _ = ‖(0 : ℂ) + ((F (site θ)).im : ℂ) * I‖ := by
      rw [← ofReal_zero, ← hzero, Complex.re_add_im]
    _ = _ := by rw [zero_add, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
theorem tendsto_atBot_of_abs_tendsto_atTop_of_upper {α : Type*} {l : Filter α}
    {f : α → ℝ} (hmag : Tendsto (fun x => |f x|) l atTop)
    {M : ℝ} (hupper : ∀ᶠ x in l, f x ≤ M) : Tendsto f l atBot := by
  apply tendsto_atBot.mpr
  intro m
  filter_upwards [hupper, tendsto_atTop.mp hmag (max (|m|) (|M|) + 1)] with x hx hbig
  by_contra! h
  have hle : |f x| ≤ max (|m|) (|M|) :=
    abs_le.mpr ⟨by linarith [neg_abs_le m, le_max_left (|m|) (|M|)],
      hx.trans ((le_abs_self M).trans (le_max_right (|m|) (|M|)))⟩
  linarith only [hle, hbig]
theorem outerPhase_signed_limits_at_pole {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (i : ι) {a b θi : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hθi : θi ∈ Ioo a b)
    (hsitei : site θi = site (p.1 i)) (hi : 0 < p.2 i)
    (hdistinct : ∀ j, j ≠ i → site (p.1 j) ≠ site (p.1 i))
    (hawayL : ∀ θ ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site θ)
    (hawayR : ∀ θ ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site θ)
    (hnegL : ∀ θ ∈ Ioo a θi, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hnegR : ∀ θ ∈ Ioo θi b, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0) :
    let g := fun θ => (coordinate ((a + b) / 2) n p (site θ)).im
    Tendsto g (𝓝[Ioo a θi] θi) atBot ∧ Tendsto g (𝓝[Ioo θi b] θi) atTop := by
  dsimp only
  let g := fun θ => (coordinate ((a + b) / 2) n p (site θ)).im
  have hsubL : Ico a θi ⊆ Icc a b := fun _ h => ⟨h.1, (h.2.trans hθi.2).le⟩
  have hsubR : Ioc θi b ⊆ Icc a b := fun _ h => ⟨(hθi.1.trans h.1).le, h.2⟩
  have hmonoL := strictAntiOn_outerPhase n hn p hwidth (convex_Ico a θi) hsubL hawayL
    (by rwa [interior_Ico])
  have hmonoR := strictAntiOn_outerPhase n hn p hwidth (convex_Ioc θi b) hsubR hawayR
    (by rwa [interior_Ioc])
  have hcl : θi ∈ Icc a b := ⟨hθi.1.le, hθi.2.le⟩
  have hmagL : Tendsto (fun θ => |g θ|) (𝓝[Ioo a θi] θi) atTop :=
    tendsto_abs_outerPhase_at_pole n hn p i hwidth hcl hsitei hi hdistinct
      (fun _ h => hsubL ⟨h.1.le, h.2⟩) (fun θ h => (hawayL θ ⟨h.1.le, h.2⟩ i).symm)
  have hmagR : Tendsto (fun θ => |g θ|) (𝓝[Ioo θi b] θi) atTop :=
    tendsto_abs_outerPhase_at_pole n hn p i hwidth hcl hsitei hi hdistinct
      (fun _ h => hsubR ⟨h.1, h.2.le⟩) (fun θ h => (hawayR θ ⟨h.1, h.2.le⟩ i).symm)
  have hmemL : ∀ᶠ θ in 𝓝[Ioo a θi] θi, θ ∈ Ioo a θi := self_mem_nhdsWithin
  have hmemR : ∀ᶠ θ in 𝓝[Ioo θi b] θi, θ ∈ Ioo θi b := self_mem_nhdsWithin
  constructor
  · exact tendsto_atBot_of_abs_tendsto_atTop_of_upper hmagL
      (hmemL.mono fun θ h => (hmonoL ⟨le_rfl, hθi.1⟩ ⟨h.1.le, h.2⟩ h.1).le)
  · have hneg : Tendsto (fun θ => -g θ) (𝓝[Ioo θi b] θi) atBot := by
      apply tendsto_atBot_of_abs_tendsto_atTop_of_upper (M := -g b)
      · simpa only [abs_neg] using hmagR
      · exact hmemR.mono fun θ h => neg_le_neg (hmonoR ⟨h.1, h.2.le⟩ ⟨hθi.2, le_rfl⟩ h.2).le
    simpa only [Function.comp_def, neg_neg] using tendsto_neg_atBot_atTop.comp hneg
theorem outerPhase_surjOn_rays {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) {a b θi : ℝ}
    (hwidth : b - a < 2 * Real.pi) (hθi : θi ∈ Ioo a b)
    (hawayL : ∀ θ ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site θ)
    (hawayR : ∀ θ ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site θ)
    (hL : Tendsto (fun θ => (coordinate ((a + b) / 2) n p (site θ)).im)
      (𝓝[Ioo a θi] θi) atBot)
    (hR : Tendsto (fun θ => (coordinate ((a + b) / 2) n p (site θ)).im)
      (𝓝[Ioo θi b] θi) atTop) :
    let g := fun θ => (coordinate ((a + b) / 2) n p (site θ)).im
    SurjOn g (Ico a θi) (Iic (g a)) ∧ SurjOn g (Ioc θi b) (Ici (g b)) := by
  dsimp only
  let g := fun θ => (coordinate ((a + b) / 2) n p (site θ)).im
  constructor
  · intro y hy
    haveI : NeBot (𝓝[Ioo a θi] θi) := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo hθi.1.ne]
      exact ⟨hθi.1.le, le_rfl⟩)
    have hmem : ∀ᶠ t in 𝓝[Ioo a θi] θi, t ∈ Ioo a θi := self_mem_nhdsWithin
    obtain ⟨t, ht, hyt⟩ := (hmem.and (tendsto_atBot.mp hL y)).exists
    have htC : Icc a t ⊆ Ico a θi := fun _ hz => ⟨hz.1, hz.2.trans_lt ht.2⟩
    have hc : ContinuousOn g (Icc a t) := by
      intro θ hθ
      have hm := htC hθ
      have h := hasDerivAt_coordinate_im_outer_arc n hn p hwidth
        ⟨hm.1, (hm.2.trans hθi.2).le⟩ (hawayL θ hm)
      exact h.continuousAt.continuousWithinAt
    obtain ⟨θ, hθ, hval⟩ := intermediate_value_Icc' ht.1.le hc ⟨hyt, hy⟩
    exact ⟨θ, htC hθ, hval⟩
  · intro y hy
    haveI : NeBot (𝓝[Ioo θi b] θi) := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo hθi.2.ne]
      exact ⟨le_rfl, hθi.2.le⟩)
    have hmem : ∀ᶠ t in 𝓝[Ioo θi b] θi, t ∈ Ioo θi b := self_mem_nhdsWithin
    obtain ⟨t, ht, hyt⟩ := (hmem.and (tendsto_atTop.mp hR y)).exists
    have htC : Icc t b ⊆ Ioc θi b := fun _ hz => ⟨ht.1.trans_le hz.1, hz.2⟩
    have hc : ContinuousOn g (Icc t b) := by
      intro θ hθ
      have hm := htC hθ
      have h := hasDerivAt_coordinate_im_outer_arc n hn p hwidth
        ⟨(hθi.1.trans hm.1).le, hm.2⟩ (hawayR θ hm)
      exact h.continuousAt.continuousWithinAt
    obtain ⟨θ, hθ, hval⟩ := intermediate_value_Icc' ht.2.le hc ⟨hy, hyt⟩
    exact ⟨θ, htC hθ, hval⟩
end Krzyz.BoundaryCapMap
end Replay_BoundaryCapRightPotential
noncomputable section Replay_BoundaryCapAxis
open Filter Set Complex Krzyz.AtomMotion
open scoped Topology
namespace Krzyz.BoundaryCapMap
open BoundaryClosed
theorem capParam_outer (n : ℕ) {ι : Type*} [Fintype ι] (p : Shape ι) (θ : ℝ) :
    capParam (n : ℝ) p (θ, 0) = site θ := by
  simp only [capParam, zero_mul, BoundaryRadial.point, neg_zero, Real.exp_zero, ofReal_one, one_mul]
theorem capParam_inner (n : ℕ) {ι : Type*} [Fintype ι] (p : Shape ι) (θ : ℝ) :
    capParam (n : ℝ) p (θ, 1) = boundaryPoint (n : ℝ) p θ := by
  simp only [capParam, one_mul, boundaryPoint]
theorem capParam_collapsed (n : ℕ) {ι : Type*} [Fintype ι] (p : Shape ι)
    {θ : ℝ} (h : zeroRadius (n : ℝ) p θ = 0) (t : ℝ) :
    capParam (n : ℝ) p (θ, t) = site θ := by
  simp only [capParam, h, mul_zero, BoundaryRadial.point, neg_zero, Real.exp_zero, ofReal_one, one_mul]
theorem rightCap_axis_preimage_mem_arcs {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    {w : ℂ} (hw : w ∈ closure (rightCap (n : ℝ) p a b))
    (haway : w ≠ site (p.1 i))
    (hreal : (coordinate ((a + b) / 2) n p w).re = 0) :
    w ∈ boundaryPoint (n : ℝ) p '' Icc a b ∨
      w ∈ site '' Ioo a θi ∨ w ∈ site '' Ioo θi b := by
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [closure_rightCap_eq_closed_rectangle hq p hp (hθi.1.trans hθi.2)] at hw
  obtain ⟨⟨θ, t⟩, ⟨hθ, ht⟩, rfl⟩ := hw
  have hinner (he : capParam (n : ℝ) p (θ, t) = capParam (n : ℝ) p (θ, 1)) :
      capParam (n : ℝ) p (θ, t) ∈ boundaryPoint (n : ℝ) p '' Icc a b :=
    ⟨θ, hθ, (capParam_inner n p θ).symm.trans he.symm⟩
  by_cases hθopen : θ ∈ Ioo a b
  · by_cases htopen : t ∈ Ioo (0 : ℝ) 1
    · have hright := (rightCap_subset_disk_and_mapsTo n hn p hp hwidth hpos).2
        (show capParam (n : ℝ) p (θ, t) ∈ rightCap (n : ℝ) p a b from
          ⟨(θ, t), ⟨hθopen, htopen⟩, rfl⟩)
      change 0 < (coordinate ((a + b) / 2) n p (capParam (n : ℝ) p (θ, t))).re at hright
      rw [hreal] at hright
      exact (lt_irrefl _ hright).elim
    · rcases ht.1.eq_or_lt with h0 | h0
      · change 0 = t at h0
        subst t
        rw [capParam_outer] at haway ⊢
        rcases lt_trichotomy θ θi with hl | he | hr
        · exact Or.inr (Or.inl ⟨θ, ⟨hθopen.1, hl⟩, rfl⟩)
        · exact (haway (he.symm ▸ hsitei)).elim
        · exact Or.inr (Or.inr ⟨θ, ⟨hr, hθopen.2⟩, rfl⟩)
      · have h1 : t = 1 := le_antisymm ht.2 (le_of_not_gt fun h => htopen ⟨h0, h⟩)
        exact Or.inl (hinner (by rw [h1]))
  · have hρ : zeroRadius (n : ℝ) p θ = 0 := by
      rcases hθ.1.eq_or_lt with he | hl
      · change a = θ at he
        exact he ▸ ha
      · have he : θ = b := le_antisymm hθ.2 (le_of_not_gt fun h => hθopen ⟨hl, h⟩)
        exact he.symm ▸ hb
    exact Or.inl (hinner ((capParam_collapsed n p hρ t).trans
      (capParam_collapsed n p hρ 1).symm))
theorem rightCap_axis_preimage_unique {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    (hawayL : ∀ θ ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site θ)
    (hawayR : ∀ θ ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site θ)
    (hnegL : ∀ θ ∈ Ioo a θi, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hnegR : ∀ θ ∈ Ioo θi b, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    {w v : ℂ} (hw : w ∈ closure (rightCap (n : ℝ) p a b))
    (hv : v ∈ closure (rightCap (n : ℝ) p a b))
    (hwp : w ≠ site (p.1 i)) (hvp : v ≠ site (p.1 i))
    (hreal : (coordinate ((a + b) / 2) n p w).re = 0)
    (heq : coordinate ((a + b) / 2) n p w = coordinate ((a + b) / 2) n p v) :
    w = v := by
  let F := coordinate ((a + b) / 2) n p
  let L := fun θ => (n : ℝ) * boundaryAngle (n : ℝ) p θ
  let g := fun θ => (F (site θ)).im
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hab := (hθi.1.trans hθi.2).le
  have hL : StrictMono L := fun _ _ h =>
    mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp h) hq
  have hInner (θ : ℝ) (hθ : θ ∈ Icc a b) :
      (F (boundaryPoint (n : ℝ) p θ)).im = L θ := by
    change (coordinate ((a + b) / 2) n p (boundaryPoint (n : ℝ) p θ)).im = L θ
    rw [coordinate_inner_arc_eq_imaginary n hn p hp hwidth hθ]
    simp only [L, Complex.mul_I_im, ofReal_re]
  have hcross (θ : ℝ) (hθ : θ ∈ Icc a b) (hρ : zeroRadius (n : ℝ) p θ = 0) :
      g θ = L θ := by
    have hpoint := (capParam_inner n p θ).symm.trans (capParam_collapsed n p hρ 1)
    simpa only [hpoint] using hInner θ hθ
  have hsubL : Ico a θi ⊆ Icc a b := fun _ h => ⟨h.1, (h.2.trans hθi.2).le⟩
  have hsubR : Ioc θi b ⊆ Icc a b := fun _ h => ⟨(hθi.1.trans h.1).le, h.2⟩
  have hmonoL : StrictAntiOn g (Ico a θi) :=
    strictAntiOn_outerPhase n hn p hwidth (convex_Ico a θi) hsubL hawayL
      (by rwa [interior_Ico])
  have hmonoR : StrictAntiOn g (Ioc θi b) :=
    strictAntiOn_outerPhase n hn p hwidth (convex_Ioc θi b) hsubR hawayR
      (by rwa [interior_Ioc])
  have hlow (θ : ℝ) (hθ : θ ∈ Ioo a θi) : g θ < L a :=
    (hmonoL ⟨le_rfl, hθi.1⟩ ⟨hθ.1.le, hθ.2⟩ hθ.1).trans_eq
      (hcross a ⟨le_rfl, hab⟩ ha)
  have hhigh (θ : ℝ) (hθ : θ ∈ Ioo θi b) : L b < g θ :=
    (hcross b ⟨hab, le_rfl⟩ hb).symm.trans_lt
      (hmonoR ⟨hθ.1, hθ.2.le⟩ ⟨hθi.2, le_rfl⟩ hθ.2)
  have hrealv : (coordinate ((a + b) / 2) n p v).re = 0 := by
    rw [← heq]
    exact hreal
  have him : (F w).im = (F v).im := congrArg Complex.im heq
  have hw' := rightCap_axis_preimage_mem_arcs n hn p hp i hwidth hpos ha hb hθi hsitei hw hwp hreal
  have hv' := rightCap_axis_preimage_mem_arcs n hn p hp i hwidth hpos ha hb hθi hsitei hv hvp hrealv
  rcases hw' with ⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩
  all_goals rcases hv' with ⟨η, hη, rfl⟩ | ⟨η, hη, rfl⟩ | ⟨η, hη, rfl⟩
  · rw [hInner θ hθ, hInner η hη] at him
    exact congrArg _ (hL.injective him)
  · rw [hInner θ hθ] at him
    exact (not_lt_of_ge ((hL.monotone hθ.1).trans_eq him) (hlow η hη)).elim
  · rw [hInner θ hθ] at him
    exact (not_lt_of_ge (him.symm.trans_le (hL.monotone hθ.2)) (hhigh η hη)).elim
  · rw [hInner η hη] at him
    exact (not_lt_of_ge ((hL.monotone hη.1).trans_eq him.symm) (hlow θ hθ)).elim
  · exact congrArg site (hmonoL.injOn ⟨hθ.1.le, hθ.2⟩ ⟨hη.1.le, hη.2⟩ him)
  · have hlt := (hlow θ hθ).trans_le (hL.monotone hab)
    exact (ne_of_lt (hlt.trans (hhigh η hη)) him).elim
  · rw [hInner η hη] at him
    exact (not_lt_of_ge (him.trans_le (hL.monotone hη.2)) (hhigh θ hθ)).elim
  · have hlt := (hlow η hη).trans_le (hL.monotone hab)
    exact (ne_of_lt (hlt.trans (hhigh θ hθ)) him.symm).elim
  · exact congrArg site (hmonoR.injOn ⟨hθ.1, hθ.2.le⟩ ⟨hη.1, hη.2.le⟩ him)
theorem rightCap_axis_preimage_exists {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    (hdistinct : ∀ j, j ≠ i → site (p.1 j) ≠ site (p.1 i))
    (hawayL : ∀ θ ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site θ)
    (hawayR : ∀ θ ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site θ)
    (hnegL : ∀ θ ∈ Ioo a θi, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hnegR : ∀ θ ∈ Ioo θi b, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (y : ℝ) :
    ∃ w ∈ closure (rightCap (n : ℝ) p a b), w ≠ site (p.1 i) ∧
      coordinate ((a + b) / 2) n p w = (y : ℂ) * I := by
  let F := coordinate ((a + b) / 2) n p
  let L := fun θ => (n : ℝ) * boundaryAngle (n : ℝ) p θ
  let g := fun θ => (F (site θ)).im
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hab := (hθi.1.trans hθi.2).le
  have hcl := closure_rightCap_eq_closed_rectangle hq p hp (hθi.1.trans hθi.2)
  have houter (θ : ℝ) (hθ : θ ∈ Icc a b)
      (haway : ∀ j, site (p.1 j) ≠ site θ) (hy : g θ = y) :
      ∃ w ∈ closure (rightCap (n : ℝ) p a b), w ≠ site (p.1 i) ∧
        F w = (y : ℂ) * I := by
    refine ⟨site θ, ?_, (haway i).symm, ?_⟩
    · rw [hcl]
      exact ⟨(θ, 0), ⟨hθ, ⟨le_rfl, zero_le_one⟩⟩, capParam_outer n p θ⟩
    · have hs : site θ ∈ sector ((a + b) / 2) := by
        simpa only [site, ofReal_zero, zero_add] using
          (sector_and_rotatedLog_of_angle (x := 0) hwidth hθ.1 hθ.2).1
      apply Complex.ext
      · simpa only [Complex.mul_I_re, ofReal_im, neg_zero] using
          coordinate_outer_ray_re_zero n hn p hs
      · simpa only [g, Complex.mul_I_im, ofReal_re] using hy
  have hcross (θ : ℝ) (hθ : θ ∈ Icc a b) (hρ : zeroRadius (n : ℝ) p θ = 0) :
      g θ = L θ := by
    have hpoint := (capParam_inner n p θ).symm.trans (capParam_collapsed n p hρ 1)
    have he := congrArg Complex.im (coordinate_inner_arc_eq_imaginary n hn p hp hwidth hθ)
    simpa only [hpoint, g, L, Complex.mul_I_im, ofReal_re] using he
  have hA : g a = L a := hcross a ⟨le_rfl, hab⟩ ha
  have hB : g b = L b := hcross b ⟨hab, le_rfl⟩ hb
  obtain ⟨hLA, hRA⟩ := outerPhase_signed_limits_at_pole n hn p i hwidth hθi hsitei
    (hp i) hdistinct hawayL hawayR hnegL hnegR
  obtain ⟨hLC, hRC⟩ := outerPhase_surjOn_rays n hn p hwidth hθi hawayL hawayR hLA hRA
  by_cases hyL : y < L a
  · obtain ⟨θ, hθ, he⟩ := hLC (show y ∈ Iic (g a) from hA.symm ▸ hyL.le)
    exact houter θ ⟨hθ.1, (hθ.2.trans hθi.2).le⟩ (hawayL θ hθ) he
  by_cases hyR : L b < y
  · obtain ⟨θ, hθ, he⟩ := hRC (show y ∈ Ici (g b) from hB.symm ▸ hyR.le)
    exact houter θ ⟨(hθi.1.trans hθ.1).le, hθ.2⟩ (hawayR θ hθ) he
  have hLcont : Continuous L := continuous_const.mul (continuous_boundaryAngle hq p hp)
  obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc hab hLcont.continuousOn
    (show y ∈ Icc (L a) (L b) from ⟨le_of_not_gt hyL, le_of_not_gt hyR⟩)
  refine ⟨boundaryPoint (n : ℝ) p θ, ?_, ?_, ?_⟩
  · rw [hcl]
    exact ⟨(θ, 1), ⟨hθ, ⟨zero_le_one, le_rfl⟩⟩, capParam_inner n p θ⟩
  · by_cases hθopen : θ ∈ Ioo a b
    · have hnlt : ‖boundaryPoint (n : ℝ) p θ‖ < 1 := by
        rw [boundaryPoint, BoundaryRadial.norm_point (norm_site θ), ← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (hpos θ hθopen))
      intro h
      rw [h, norm_site] at hnlt
      exact lt_irrefl _ hnlt
    · have hθend : θ = a ∨ θ = b := by
        rcases hθ.1.eq_or_lt with hl | hl
        · exact Or.inl hl.symm
        · exact Or.inr (le_antisymm hθ.2 (le_of_not_gt fun hr => hθopen ⟨hl, hr⟩))
      rcases hθend with hθa | hθb
      · subst θ
        rw [← capParam_inner, capParam_collapsed n p ha 1]
        exact (hawayL a ⟨le_rfl, hθi.1⟩ i).symm
      · subst θ
        rw [← capParam_inner, capParam_collapsed n p hb 1]
        exact (hawayR b ⟨hθi.2, le_rfl⟩ i).symm
  · rw [coordinate_inner_arc_eq_imaginary n hn p hp hwidth hθ]
    change ((L θ : ℝ) : ℂ) * I = (y : ℂ) * I
    rw [he]
theorem tendsto_rightCapInverse_at_axis {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    (hawayL : ∀ θ ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site θ)
    (hawayR : ∀ θ ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site θ)
    (hnegL : ∀ θ ∈ Ioo a θi, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hnegR : ∀ θ ∈ Ioo θi b, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hsector : closure (rightCap (n : ℝ) p a b) ⊆ sector ((a + b) / 2))
    (hpole : site (p.1 i) ∈ closure (rightCap (n : ℝ) p a b))
    (hsole : ∀ j, j ≠ i → site (p.1 j) ∉ closure (rightCap (n : ℝ) p a b))
    (y : ℝ) :
    ∃ w ∈ closure (rightCap (n : ℝ) p a b), w ≠ site (p.1 i) ∧
      coordinate ((a + b) / 2) n p w = (y : ℂ) * I ∧
      Tendsto (rightCapInverse n p (rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij))
        (𝓝[rightHalfPlane] ((y : ℂ) * I)) (𝓝 w) := by
  have hdistinct (j : ι) (hj : j ≠ i) : site (p.1 j) ≠ site (p.1 i) :=
    fun he => hsole j hj (he.symm ▸ hpole)
  obtain ⟨w, hw, hwp, he⟩ := rightCap_axis_preimage_exists n hn p hp i hwidth hpos ha hb hθi
    hsitei hdistinct hawayL hawayR hnegL hnegR y
  refine ⟨w, hw, hwp, he, ?_⟩
  rw [← he]
  apply tendsto_rightCapInverse_at_endpoint n hn p hp i hwidth hpos hcrit hbij hsector hpole hsole
  intro v hv hvp hev
  exact (rightCap_axis_preimage_unique n hn p hp i hwidth hpos ha hb hθi hsitei
    hawayL hawayR hnegL hnegR hw hv hwp hvp
    (by simp only [he, Complex.mul_I_re, ofReal_im, neg_zero]) hev.symm).symm
end Krzyz.BoundaryCapMap
end Replay_BoundaryCapAxis
noncomputable section Replay_BoundaryCapCayleyExtension
open Filter Set Complex Krzyz.AtomMotion
open scoped Topology
namespace Krzyz.BoundaryCapMap
theorem mapsTo_cayleyFromDisk : MapsTo cayleyFromDisk disk rightHalfPlane :=
  fun _ hw => cayleyFromDisk_re_pos (mem_disk.mp hw)
theorem cayleyFromDisk_differentiableAt {w : ℂ} (hw : w ≠ 1) :
    DifferentiableAt ℂ cayleyFromDisk w := by
  unfold cayleyFromDisk
  have hId : DifferentiableAt ℂ (fun z : ℂ => z) w := differentiableAt_id
  have hOne : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) w := differentiableAt_const _
  exact (hOne.add hId).div (hOne.sub hId) (sub_ne_zero.mpr hw.symm)
theorem tendsto_cayleyFromDisk_within_halfPlane {w : ℂ} (hw : w ≠ 1) :
    Tendsto cayleyFromDisk (𝓝[disk] w) (𝓝[rightHalfPlane] cayleyFromDisk w) := by
  have hm : ∀ᶠ z : ℂ in 𝓝[disk] w, z ∈ disk := self_mem_nhdsWithin
  exact tendsto_nhdsWithin_iff.mpr
    ⟨(cayleyFromDisk_differentiableAt hw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      hm.mono fun _ hw' => mapsTo_cayleyFromDisk hw'⟩
theorem not_one_of_mem_disk {w : ℂ} (hw : w ∈ disk) : w ≠ 1 := by
  intro h
  have hnorm := mem_disk.mp hw
  rw [h, norm_one] at hnorm
  exact lt_irrefl _ hnorm
theorem tendsto_cayleyFromDisk_within_halfPlane_at_one :
    Tendsto cayleyFromDisk (𝓝[disk] (1 : ℂ))
      ((Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 rightHalfPlane) := by
  apply tendsto_inf.mpr
  constructor
  · apply tendsto_comap_iff.mpr
    apply tendsto_norm_cayleyFromDisk_at_one.mono_left
    exact nhdsWithin_mono _ (fun _ hw => not_one_of_mem_disk hw)
  · rw [tendsto_principal]
    have hm : ∀ᶠ z : ℂ in 𝓝[disk] (1 : ℂ), z ∈ disk := self_mem_nhdsWithin
    exact hm.mono fun _ hw => mapsTo_cayleyFromDisk hw
theorem diffContOnCl_extendFrom_cayley (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f rightHalfPlane)
    (hfinite : ∀ z : ℂ, z.re = 0 → ∃ v, Tendsto f (𝓝[rightHalfPlane] z) (𝓝 v))
    {valueInfinity : ℂ}
    (hinfinity : Tendsto f ((Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 rightHalfPlane)
      (𝓝 valueInfinity)) :
    DiffContOnCl ℂ (extendFrom disk (f ∘ cayleyFromDisk)) disk := by
  have hcay : DifferentiableOn ℂ cayleyFromDisk disk := fun _ hw =>
    (cayleyFromDisk_differentiableAt (not_one_of_mem_disk hw)).differentiableWithinAt
  have hcomp : DifferentiableOn ℂ (f ∘ cayleyFromDisk) disk :=
    hd.comp hcay mapsTo_cayleyFromDisk
  refine ⟨hcomp.congr (extendFrom_extends hcomp.continuousOn),
    continuousOn_extendFrom Subset.rfl ?_⟩
  intro w hw
  by_cases hwD : w ∈ disk
  · exact ⟨_, hcomp.continuousOn w hwD⟩
  by_cases hw1 : w = 1
  · subst w
    exact ⟨_, hinfinity.comp tendsto_cayleyFromDisk_within_halfPlane_at_one⟩
  have hwle : ‖w‖ ≤ 1 := by
    change w ∈ closure (Metric.ball 0 1) at hw
    rwa [closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_zero_right] at hw
  have hwEq : ‖w‖ = 1 := le_antisymm hwle (le_of_not_gt fun h => hwD (mem_disk.mpr h))
  obtain ⟨v, hv⟩ := hfinite _ (cayleyFromDisk_re_eq_zero hwEq)
  exact ⟨v, hv.comp (tendsto_cayleyFromDisk_within_halfPlane hw1)⟩
theorem extendFrom_cayley_eq_at_axis {f : ℂ → ℂ} {z v : ℂ} (hz : z.re = 0)
    (hl : Tendsto f (𝓝[rightHalfPlane] z) (𝓝 v)) :
    extendFrom disk (f ∘ cayleyFromDisk) (cayleyToDisk z) = v := by
  have hnon : z + 1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    rw [add_re, hz, one_re, zero_add, zero_re] at h
    exact one_ne_zero h
  have hw : cayleyToDisk z ∈ closure disk := by
    change cayleyToDisk z ∈ closure (Metric.ball 0 1)
    rw [closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_zero_right,
      cayleyToDisk_norm_eq_one hz]
  have ht := tendsto_cayleyFromDisk_within_halfPlane (cayleyToDisk_ne_one hnon)
  rw [cayleyFromDisk_toDisk hnon] at ht
  exact extendFrom_eq hw (hl.comp ht)
theorem exists_rightPotential_cayley_extension {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < BoundaryClosed.zeroRadius (n : ℝ) p θ)
    (ha : BoundaryClosed.zeroRadius (n : ℝ) p a = 0)
    (hb : BoundaryClosed.zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    (hawayL : ∀ θ ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site θ)
    (hawayR : ∀ θ ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site θ)
    (hnegL : ∀ θ ∈ Ioo a θi, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hnegR : ∀ θ ∈ Ioo θi b, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hsector : closure (rightCap (n : ℝ) p a b) ⊆ sector ((a + b) / 2))
    (hpole : site (p.1 i) ∈ closure (rightCap (n : ℝ) p a b))
    (hsole : ∀ j, j ≠ i → site (p.1 j) ∉ closure (rightCap (n : ℝ) p a b))
    (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F (closure (rightCap (n : ℝ) p a b))) :
    let e := rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij
    ∃ A : ℂ → ℂ, DiffContOnCl ℂ A disk ∧
      EqOn A (F ∘ rightCapInverse n p e ∘ cayleyFromDisk) disk ∧
      ∀ (y : ℝ) (w : ℂ), w ∈ closure (rightCap (n : ℝ) p a b) →
        w ≠ site (p.1 i) → coordinate ((a + b) / 2) n p w = (y : ℂ) * I →
        A (cayleyToDisk ((y : ℂ) * I)) = F w := by
  let e := rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij
  let G := rightCapInverse n p e
  let f := F ∘ G
  have hG : DifferentiableOn ℂ G rightHalfPlane :=
    differentiableOn_rightCapInverse n hn p hp hwidth hpos hcrit hbij
  have hmap : MapsTo G rightHalfPlane (closure (rightCap (n : ℝ) p a b)) :=
    fun _ hz => subset_closure (rightCapInverse_mem n p e hz)
  have hdiff : DifferentiableOn ℂ f rightHalfPlane :=
    hF.differentiableOn.comp hG hmap
  have hfinite (z : ℂ) (hz : z.re = 0) : ∃ v, Tendsto f (𝓝[rightHalfPlane] z) (𝓝 v) := by
    have he : (z.im : ℂ) * I = z := by
      apply Complex.ext <;> simp [hz]
    obtain ⟨w, hw, _, _, hGw⟩ := tendsto_rightCapInverse_at_axis n hn p hp i hwidth hpos
      ha hb hθi hsitei hawayL hawayR hnegL hnegR hcrit hbij hsector hpole hsole z.im
    rw [he] at hGw
    exact ⟨F w, (hF w hw).continuousAt.tendsto.comp hGw⟩
  have hinf : Tendsto f ((Filter.comap (norm : ℂ → ℝ) atTop) ⊓ 𝓟 rightHalfPlane)
      (𝓝 (F (site (p.1 i)))) :=
    (hF _ hpole).continuousAt.tendsto.comp
      (tendsto_rightCapInverse_at_infinity n hn p hp i hwidth hpos hcrit hbij hsector hsole)
  let A := extendFrom disk (f ∘ cayleyFromDisk)
  have hA : DiffContOnCl ℂ A disk := diffContOnCl_extendFrom_cayley f hdiff hfinite hinf
  refine ⟨A, hA, ?_, ?_⟩
  · have hd : DifferentiableOn ℂ cayleyFromDisk disk := fun v hv =>
      (cayleyFromDisk_differentiableAt (not_one_of_mem_disk hv)).differentiableWithinAt
    have hc := (hdiff.comp hd mapsTo_cayleyFromDisk).continuousOn
    exact extendFrom_extends hc
  · intro y w hw hwp he
    have hy : (((y : ℂ) * I)).re = 0 := by simp
    obtain ⟨v, hv, hvp, hve, hlimit⟩ := tendsto_rightCapInverse_at_axis n hn p hp i hwidth hpos
      ha hb hθi hsitei hawayL hawayR hnegL hnegR hcrit hbij hsector hpole hsole y
    have hvw := rightCap_axis_preimage_unique n hn p hp i hwidth hpos ha hb hθi hsitei
      hawayL hawayR hnegL hnegR hv hw hvp hwp (by rw [hve, hy]) (hve.trans he.symm)
    subst v
    exact extendFrom_cayley_eq_at_axis hy ((hF w hw).continuousAt.tendsto.comp hlimit)
theorem exists_rightRadialPotential_cayley_extension {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < BoundaryClosed.zeroRadius (n : ℝ) p θ)
    (ha : BoundaryClosed.zeroRadius (n : ℝ) p a = 0)
    (hb : BoundaryClosed.zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    (hawayL : ∀ θ ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site θ)
    (hawayR : ∀ θ ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site θ)
    (hnegL : ∀ θ ∈ Ioo a θi, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hnegR : ∀ θ ∈ Ioo θi b, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hsector : closure (rightCap (n : ℝ) p a b) ⊆ sector ((a + b) / 2))
    (hpole : site (p.1 i) ∈ closure (rightCap (n : ℝ) p a b))
    (hsole : ∀ j, j ≠ i → site (p.1 j) ∉ closure (rightCap (n : ℝ) p a b)) :
    let e := rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij
    ∃ A : ℂ → ℂ, DiffContOnCl ℂ A disk ∧
      EqOn (fun w => (A w).re) (rightRadialPotential n p e ∘ cayleyFromDisk) disk ∧
      ∀ (y : ℝ) (w : ℂ), w ∈ closure (rightCap (n : ℝ) p a b) →
        w ≠ site (p.1 i) → coordinate ((a + b) / 2) n p w = (y : ℂ) * I →
        (A (cayleyToDisk ((y : ℂ) * I))).re = -(n : ℝ) * Real.log ‖w‖ := by
  let e := rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij
  let L := fun w : ℂ => -(n : ℂ) * rotatedLog ((a + b) / 2) w
  have hL : AnalyticOnNhd ℂ L (closure (rightCap (n : ℝ) p a b)) :=
    fun w hw => analyticAt_const.mul (analyticOnNhd_rotatedLog ((a + b) / 2) w (hsector hw))
  obtain ⟨A, hA, hEq, hAx⟩ := exists_rightPotential_cayley_extension
    n hn p hp i hwidth hpos ha hb hθi hsitei hawayL hawayR hnegL hnegR hcrit hbij hsector hpole hsole L hL
  have hre (w : ℂ) (hw : w ∈ sector ((a + b) / 2)) : (L w).re = -(n : ℝ) * Real.log ‖w‖ := by
    simp only [L, neg_mul, Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, rotatedLog_re_eq_log_norm hw]
  refine ⟨A, hA, ?_, ?_⟩
  · intro w hw
    have hwS := hsector (subset_closure (rightCapInverse_mem n p e (mapsTo_cayleyFromDisk hw)))
    have he : A w = L (rightCapInverse n p e (cayleyFromDisk w)) := hEq hw
    show (A w).re = -(n : ℝ) * Real.log ‖rightCapInverse n p e (cayleyFromDisk w)‖
    rw [he, hre _ hwS]
  · intro y w hw hw0 he
    rw [hAx y w hw hw0 he, hre _ (hsector hw)]
theorem rightPotential_eq_linePoisson_of_cayley_extension
    {P : ℂ → ℝ} {A : ℂ → ℂ}
    (hA : DiffContOnCl ℂ A disk)
    (hRe : EqOn (fun w => (A w).re) (P ∘ cayleyFromDisk) disk)
    {z : ℂ} (hz : z ∈ rightHalfPlane) :
    P z =
      Real.pi⁻¹ * ∫ y : ℝ, z.re / normSq ((y : ℂ) * I - z) *
        (A (cayleyToDisk ((y : ℂ) * I))).re := by
  have hz' : 0 < z.re := hz
  have hnon : z + 1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    rw [add_re, one_re, zero_re] at h
    linarith only [h, hz']
  have hzD := mem_disk.mpr (cayleyToDisk_norm_lt_one hz')
  have hval := hRe hzD
  change (A (cayleyToDisk z)).re = P (cayleyFromDisk (cayleyToDisk z)) at hval
  rw [cayleyFromDisk_toDisk hnon] at hval
  rw [← hval]
  exact re_eq_linePoisson_cayley hA hz'
theorem rightRadialPotential_eq_linePoisson_of_cayley_extension
    {ι : Type*} [Fintype ι] (n : ℕ) (p : Shape ι) {a b : ℝ}
    (e : rightCap (n : ℝ) p a b ≃ₜ rightHalfPlane) {A : ℂ → ℂ}
    (hA : DiffContOnCl ℂ A disk)
    (hRe : EqOn (fun w => (A w).re) (rightRadialPotential n p e ∘ cayleyFromDisk) disk)
    {z : ℂ} (hz : z ∈ rightHalfPlane) :
    rightRadialPotential n p e z =
      Real.pi⁻¹ * ∫ y : ℝ, z.re / normSq ((y : ℂ) * I - z) *
        (A (cayleyToDisk ((y : ℂ) * I))).re :=
  rightPotential_eq_linePoisson_of_cayley_extension hA hRe hz
end Krzyz.BoundaryCapMap
end Replay_BoundaryCapCayleyExtension
noncomputable section Replay_BoundaryCapWeldedTrace
open Set Complex Krzyz.AtomMotion
namespace Krzyz.BoundaryCapMap
open BoundaryClosed BoundaryTrace
theorem cayley_trace_eq_restrict_source {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    (hdistinct : ∀ j, j ≠ i → site (p.1 j) ≠ site (p.1 i))
    (hawayL : ∀ θ ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site θ)
    (hawayR : ∀ θ ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site θ)
    (hnegL : ∀ θ ∈ Ioo a θi, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hnegR : ∀ θ ∈ Ioo θi b, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (F : ℂ → ℝ) (hFcircle : ∀ w : ℂ, ‖w‖ = 1 → F w = 0) {A : ℂ → ℂ}
    (hA : ∀ (y : ℝ) (w : ℂ), w ∈ closure (rightCap (n : ℝ) p a b) →
      w ≠ site (p.1 i) → coordinate ((a + b) / 2) n p w = (y : ℂ) * I →
      (A (cayleyToDisk ((y : ℂ) * I))).re = F w)
    (y : ℝ) :
    let hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    let L := fun θ => (n : ℝ) * boundaryAngle (n : ℝ) p θ
    (A (cayleyToDisk ((y : ℂ) * I))).re =
      if y ∈ Icc (L a) (L b) then F (closedInverse hq p hp (site (y / (n : ℝ)))) else 0 := by
  dsimp only
  let hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let L := fun θ => (n : ℝ) * boundaryAngle (n : ℝ) p θ
  have hL : StrictMono L := fun _ _ h =>
    mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp h) hq
  have hab := hθi.1.trans hθi.2
  have hLcont : Continuous L := continuous_const.mul (continuous_boundaryAngle hq p hp)
  have hinner (θ : ℝ) (hθ : θ ∈ Icc a b) :
      boundaryPoint (n : ℝ) p θ ∈ closure (rightCap (n : ℝ) p a b) := by
    rw [closure_rightCap_eq_closed_rectangle hq p hp hab]
    exact ⟨(θ, 1), ⟨hθ, ⟨zero_le_one, le_rfl⟩⟩, by simp only [capParam, one_mul, boundaryPoint]⟩
  have haway (θ : ℝ) (hθ : θ ∈ Icc a b) :
      boundaryPoint (n : ℝ) p θ ≠ site (p.1 i) := by
    intro he
    have hnorm := congrArg norm he
    rw [boundaryPoint, BoundaryRadial.norm_point (norm_site θ), norm_site, ← Real.exp_zero] at hnorm
    have hρ : zeroRadius (n : ℝ) p θ = 0 := neg_eq_zero.mp (Real.exp_injective hnorm)
    have hθopen : θ ∉ Ioo a b := fun hm => (hpos θ hm).ne' hρ
    have hsite : boundaryPoint (n : ℝ) p θ = site θ := by
      simp only [boundaryPoint, hρ, BoundaryRadial.point, neg_zero, Real.exp_zero, ofReal_one, one_mul]
    rcases hθ.1.eq_or_lt with haθ | haθ
    · change a = θ at haθ
      subst θ
      exact hawayL a ⟨le_rfl, hθi.1⟩ i (he.symm.trans hsite)
    · have hbθ : θ = b := le_antisymm hθ.2 (le_of_not_gt fun h => hθopen ⟨haθ, h⟩)
      subst θ
      exact hawayR b ⟨hθi.2, le_rfl⟩ i (he.symm.trans hsite)
  change (A (cayleyToDisk ((y : ℂ) * I))).re =
    if y ∈ Icc (L a) (L b) then F (closedInverse hq p hp (site (y / (n : ℝ)))) else 0
  by_cases hy : y ∈ Icc (L a) (L b)
  · obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc hab.le hLcont.continuousOn hy
    have hval := coordinate_inner_arc_eq_imaginary n hn p hp hwidth hθ
    change coordinate ((a + b) / 2) n p (boundaryPoint (n : ℝ) p θ) =
      ((L θ : ℝ) : ℂ) * I at hval
    rw [he] at hval
    have hquot : L θ / (n : ℝ) = boundaryAngle (n : ℝ) p θ :=
      mul_div_cancel_left₀ _ hq.ne'
    rw [if_pos hy, hA y _ (hinner θ hθ) (haway θ hθ) hval, ← he, hquot,
      closedInverse_on_boundary hq p hp]
  · rw [if_neg hy]
    obtain ⟨w, hw, hwp, he⟩ := rightCap_axis_preimage_exists n hn p hp i hwidth hpos ha hb hθi
      hsitei hdistinct hawayL hawayR hnegL hnegR y
    have hreal : (coordinate ((a + b) / 2) n p w).re = 0 := by
      simp only [he, mul_I_re, ofReal_im, neg_zero]
    have hw' := rightCap_axis_preimage_mem_arcs n hn p hp i hwidth hpos ha hb hθi hsitei hw hwp hreal
    rw [hA y w hw hwp he]
    rcases hw' with ⟨θ, hθ, rfl⟩ | ⟨θ, _, rfl⟩ | ⟨θ, _, rfl⟩
    · have hval := coordinate_inner_arc_eq_imaginary n hn p hp hwidth hθ
      have heq : L θ = y := by
        have h := congrArg Complex.im (hval.symm.trans he)
        simpa only [L, mul_I_im, ofReal_re] using h
      exact (hy (heq ▸ ⟨hL.monotone hθ.1, hL.monotone hθ.2⟩)).elim
    · exact hFcircle _ (norm_site θ)
    · exact hFcircle _ (norm_site θ)
theorem cayley_trace_eq_restrict_scaledTrace {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    (hdistinct : ∀ j, j ≠ i → site (p.1 j) ≠ site (p.1 i))
    (hawayL : ∀ θ ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site θ)
    (hawayR : ∀ θ ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site θ)
    (hnegL : ∀ θ ∈ Ioo a θi, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hnegR : ∀ θ ∈ Ioo θi b, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    {A : ℂ → ℂ}
    (hA : ∀ (y : ℝ) (w : ℂ), w ∈ closure (rightCap (n : ℝ) p a b) →
      w ≠ site (p.1 i) → coordinate ((a + b) / 2) n p w = (y : ℂ) * I →
      (A (cayleyToDisk ((y : ℂ) * I))).re = -(n : ℝ) * Real.log ‖w‖)
    (y : ℝ) :
    let hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    let L := fun θ => (n : ℝ) * boundaryAngle (n : ℝ) p θ
    (A (cayleyToDisk ((y : ℂ) * I))).re =
      if y ∈ Icc (L a) (L b) then scaledTrace hq p hp y else 0 := by
  have hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let F := fun w : ℂ => -(n : ℝ) * Real.log ‖w‖
  have hF (w : ℂ) (hw : ‖w‖ = 1) : F w = 0 := by simp only [F, hw, Real.log_one, mul_zero]
  have h := cayley_trace_eq_restrict_source n hn p hp i hwidth hpos ha hb hθi hsitei
    hdistinct hawayL hawayR hnegL hnegR F hF hA y
  simp only [scaledTrace, logTrace_eq_radial_log hq p hp, F] at h ⊢
  exact h
theorem rightRadialPotential_eq_linePoisson_scaledTrace {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ θ ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p θ)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i))
    (hawayL : ∀ θ ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site θ)
    (hawayR : ∀ θ ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site θ)
    (hnegL : ∀ θ ∈ Ioo a θi, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hnegR : ∀ θ ∈ Ioo θi b, (ContourAtomMotion.phaseDeriv n p (site θ)).re < 0)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hsector : closure (rightCap (n : ℝ) p a b) ⊆ sector ((a + b) / 2))
    (hpole : site (p.1 i) ∈ closure (rightCap (n : ℝ) p a b))
    (hsole : ∀ j, j ≠ i → site (p.1 j) ∉ closure (rightCap (n : ℝ) p a b))
    {z : ℂ} (hz : z ∈ rightHalfPlane) :
    let hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    let L := fun θ => (n : ℝ) * boundaryAngle (n : ℝ) p θ
    rightRadialPotential n p (rightCapHomeomorph n hn p hp hwidth hpos hcrit hbij) z =
      Real.pi⁻¹ * ∫ y : ℝ, z.re / normSq ((y : ℂ) * I - z) *
        (if y ∈ Icc (L a) (L b) then scaledTrace hq p hp y else 0) := by
  dsimp only
  have hdistinct (j : ι) (hj : j ≠ i) : site (p.1 j) ≠ site (p.1 i) :=
    fun he => hsole j hj (he.symm ▸ hpole)
  obtain ⟨A, hA, hRe, hboundary⟩ := exists_rightRadialPotential_cayley_extension
    n hn p hp i hwidth hpos ha hb hθi hsitei hawayL hawayR hnegL hnegR hcrit hbij hsector hpole hsole
  rw [rightRadialPotential_eq_linePoisson_of_cayley_extension n p _ hA hRe hz]
  simp_rw [cayley_trace_eq_restrict_scaledTrace n hn p hp i hwidth hpos ha hb hθi hsitei
    hdistinct hawayL hawayR hnegL hnegR hboundary]
end Krzyz.BoundaryCapMap
end Replay_BoundaryCapWeldedTrace
noncomputable section Replay_BoundaryCapPoissonNormals
open Filter Set Complex MeasureTheory Krzyz.AtomMotion
open scoped Topology
namespace Krzyz.BoundaryCapMap
open BoundaryClosed BoundaryTrace
def seamLinePoisson {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    (a b : ℝ) (z : ℂ) : ℝ :=
  Real.pi⁻¹ * ∫ t : ℝ, z.re / normSq ((t : ℂ) * I - z) *
    (if t ∈ Icc (q * boundaryAngle q p a) (q * boundaryAngle q p b)
     then scaledTrace hq p hp t else 0)
theorem periodic_and_linePoisson_normal_matching {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi θ : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i)) (hθ : θ ∈ Ioo a b)
    (hawayL : ∀ t ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site t)
    (hawayR : ∀ t ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site t)
    (hnegL : ∀ t ∈ Ioo a θi, (ContourAtomMotion.phaseDeriv n p (site t)).re < 0)
    (hnegR : ∀ t ∈ Ioo θi b, (ContourAtomMotion.phaseDeriv n p (site t)).re < 0)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hsector : closure (rightCap (n : ℝ) p a b) ⊆ sector ((a + b) / 2))
    (hpole : site (p.1 i) ∈ closure (rightCap (n : ℝ) p a b))
    (hsole : ∀ j, j ≠ i → site (p.1 j) ∉ closure (rightCap (n : ℝ) p a b))
    (hregular : ContourAtomMotion.phaseDeriv n p (boundaryPoint (n : ℝ) p θ) ≠ 0) :
    let hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    let y := (n : ℝ) * boundaryAngle (n : ℝ) p θ
    let v := scaledTrace hq p hp y
    let z := (y : ℂ) * I
    let left := fun X : ℝ => if X = 0 then v else periodicPoisson hq p hp (z + (X : ℂ))
    let right := fun X : ℝ => if X = 0 then v else seamLinePoisson hq p hp a b (z + (X : ℂ))
    let D := (-(ContourAtomMotion.phaseDeriv n p (boundaryPoint (n : ℝ) p θ))⁻¹).re
    HasDerivWithinAt left (D + 1) (Iio 0) 0 ∧
      HasDerivWithinAt right D (Ioi 0) 0 ∧
      derivWithin left (Iio 0) 0 - derivWithin right (Ioi 0) 0 = 1 := by
  dsimp only
  let hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let y := (n : ℝ) * boundaryAngle (n : ℝ) p θ
  let v := scaledTrace hq p hp y
  let z := (y : ℂ) * I
  let w := boundaryPoint (n : ℝ) p θ
  have hz : coordinate ((a + b) / 2) n p w = z :=
    coordinate_inner_arc_eq_imaginary n hn p hp hwidth ⟨hθ.1.le, hθ.2.le⟩
  have hv : -(n : ℝ) * Real.log ‖w‖ = v := by
    change -(n : ℝ) * Real.log ‖boundaryPoint (n : ℝ) p θ‖ =
      scaledTrace hq p hp ((n : ℝ) * boundaryAngle (n : ℝ) p θ)
    rw [scaledTrace_at_boundaryAngle hq p hp θ, boundaryPoint,
      BoundaryRadial.norm_point (norm_site θ), Real.log_exp, neg_mul_neg]
  have hx (X : ℝ) : (z + (X : ℂ)).re = X := by
    simp only [z, add_re, mul_I_re, ofReal_im, neg_zero, ofReal_re, zero_add]
  have hrad :=
    actual_radial_normal_derivatives_at_inner_arc n hn p hp hwidth hpos hθ hcrit hbij hregular
  dsimp only at hrad
  rw [show coordinate ((a + b) / 2) n p (boundaryPoint (n : ℝ) p θ) =
      (y : ℂ) * I from hz,
    show -(n : ℝ) * Real.log ‖boundaryPoint (n : ℝ) p θ‖ = v from hv] at hrad
  obtain ⟨hL, hR⟩ := hrad
  let left := fun X : ℝ => if X = 0 then v else periodicPoisson hq p hp (z + (X : ℂ))
  let right := fun X : ℝ => if X = 0 then v else seamLinePoisson hq p hp a b (z + (X : ℂ))
  let D := (-(ContourAtomMotion.phaseDeriv n p w)⁻¹).re
  have hleft : HasDerivWithinAt left (D + 1) (Iio 0) 0 := by
    refine (hL.fun_add (hasDerivWithinAt_id 0 (Iio 0))).congr_of_eventuallyEq ?_ ?_
    · have hneg : ∀ᶠ X : ℝ in 𝓝[Iio (0 : ℝ)] 0, X < 0 := self_mem_nhdsWithin
      filter_upwards [hneg] with X hX
      have hX' : (z + (X : ℂ)).re < 0 := by rwa [hx]
      have he := left_radial_potential_eq_periodicPoisson hq p hp hX'
      simp only [left, if_neg hX.ne, id_eq]
      have he' : -(n : ℝ) * Real.log ‖closedInverse hq p hp
          (Complex.exp ((z + (X : ℂ)) / (n : ℂ)))‖ =
          -X + periodicPoisson hq p hp (z + (X : ℂ)) := by
        simpa only [Complex.ofReal_natCast, hx] using he
      linarith only [he']
    · simp only [left, if_true, id_eq, add_zero]
  have hright : HasDerivWithinAt right D (Ioi 0) 0 := by
    refine hR.congr_of_eventuallyEq ?_ ?_
    · have hposX : ∀ᶠ X : ℝ in 𝓝[Ioi (0 : ℝ)] 0, 0 < X := self_mem_nhdsWithin
      filter_upwards [hposX] with X hX
      have hX' : z + (X : ℂ) ∈ rightHalfPlane := by
        change 0 < (z + (X : ℂ)).re
        rwa [hx]
      simp only [right, if_neg hX.ne']
      exact (rightRadialPotential_eq_linePoisson_scaledTrace n hn p hp i hwidth hpos ha hb
        hθi hsitei hawayL hawayR hnegL hnegR hcrit hbij hsector hpole hsole hX').symm
    · simp only [right, if_true]
  refine ⟨hleft, hright, ?_⟩
  change derivWithin left (Iio 0) 0 - derivWithin right (Ioi 0) 0 = 1
  rw [hleft.derivWithin (uniqueDiffWithinAt_Iio 0), hright.derivWithin (uniqueDiffWithinAt_Ioi 0)]
  ring
theorem normSq_vertical_sub_horizontal_add (t X y : ℝ) :
    normSq ((t : ℂ) * I - ((y : ℂ) * I + (X : ℂ))) = X ^ 2 + (t - y) ^ 2 := by
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, mul_I_re, mul_I_im,
    ofReal_im, ofReal_re, neg_zero, zero_add, add_zero, zero_sub]
  ring
theorem linePoisson_centered_quotient (u : ℝ → ℝ) (y : ℝ) {X : ℝ} (hX : 0 < X)
    (hK : Integrable (fun s : ℝ => X / (X ^ 2 + s ^ 2)))
    (hplus : Integrable (fun s : ℝ => X / (X ^ 2 + s ^ 2) * u (y + s)))
    (hminus : Integrable (fun s : ℝ => X / (X ^ 2 + s ^ 2) * u (y - s))) :
    (Real.pi⁻¹ * (∫ t : ℝ, X / normSq
        ((t : ℂ) * I - ((y : ℂ) * I + (X : ℂ))) * u t) - u y) / X =
      -(2 * Real.pi)⁻¹ * ∫ s : ℝ,
        (2 * u y - u (y + s) - u (y - s)) / (X ^ 2 + s ^ 2) := by
  let K := fun s : ℝ => X / (X ^ 2 + s ^ 2)
  let zp := (y : ℂ) * I + (X : ℂ)
  let original := fun t : ℝ => X / normSq ((t : ℂ) * I - zp) * u t
  let Q := ∫ s : ℝ, K s * u (y + s)
  let J := ∫ s : ℝ, (2 * u y - u (y + s) - u (y - s)) / (X ^ 2 + s ^ 2)
  have hcenter : (∫ t : ℝ, original t) = Q := by
    rw [← integral_add_right_eq_self original y]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by
      simp only [original, zp, normSq_vertical_sub_horizontal_add, add_sub_cancel_right, K]
      rw [add_comm s y]
  have hmirror : (∫ s : ℝ, K s * u (y - s)) = Q := by
    change (∫ s : ℝ, K s * u (y - s)) = ∫ s : ℝ, K s * u (y + s)
    rw [← integral_neg_eq_self (fun s : ℝ => K s * u (y - s)) volume]
    simp only [K, neg_sq, sub_neg_eq_add]
  have hmass : Real.pi⁻¹ * (∫ s : ℝ, K s) = 1 := by
    have hd : Differentiable ℂ (fun _ : ℂ => (1 : ℂ)) := differentiable_const _
    have hA : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (Metric.ball 0 1) := hd.diffContOnCl
    have hz : 0 < ((X : ℂ)).re := by simpa only [ofReal_re] using hX
    have he := (re_eq_linePoisson_cayley hA hz).symm
    have hnorm (s : ℝ) : normSq ((s : ℂ) * I - (X : ℂ)) = X ^ 2 + s ^ 2 := by
      simpa only [ofReal_zero, zero_mul, zero_add, sub_zero] using
        normSq_vertical_sub_horizontal_add s X 0
    simpa only [ofReal_re, one_re, mul_one, hnorm, K] using he
  have hm : (∫ s : ℝ, K s) = Real.pi := by
    have he := congrArg (fun c : ℝ => Real.pi * c) hmass
    simpa only [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul, mul_one] using he
  change Integrable (fun s : ℝ => K s * u (y + s)) at hplus
  change Integrable (fun s : ℝ => K s * u (y - s)) at hminus
  have hconst : Integrable (fun s : ℝ => K s * (2 * u y)) := hK.mul_const _
  have hsplit :
      (∫ s : ℝ, K s * (2 * u y - u (y + s) - u (y - s))) =
        Real.pi * (2 * u y) - Q - Q := by
    simp only [mul_sub]
    have hsub := integral_sub (hconst.sub hplus) hminus
    simp only [Pi.sub_apply] at hsub
    rw [hsub, integral_sub hconst hplus, integral_mul_const, hm, hmirror]
  have hrelation : X * J = Real.pi * (2 * u y) - Q - Q := by
    dsimp only [J]
    rw [← integral_const_mul, ← hsplit]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by unfold K; ring
  change (Real.pi⁻¹ * (∫ t : ℝ, original t) - u y) / X = -(2 * Real.pi)⁻¹ * J
  rw [hcenter]
  field_simp [hX.ne', Real.pi_ne_zero]
  nlinarith only [hrelation]
theorem poissonKernel_radius_eq_chord (r : ℝ) {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    poissonKernel 0 ((r : ℂ) * v) u =
      (1 - r ^ 2) / ((1 - r) ^ 2 + r * normSq (u - v)) := by
  have hU : normSq u = 1 := by rw [normSq_eq_norm_sq, hu, one_pow]
  have hV : normSq v = 1 := by rw [normSq_eq_norm_sq, hv, one_pow]
  have hD : normSq (u - (r : ℂ) * v) =
      (1 - r) ^ 2 + r * normSq (u - v) := by
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at hU hV ⊢
    linear_combination (1 - r) * hU + (r ^ 2 - r) * hV
  simp only [poissonKernel_def, sub_zero, hu, norm_mul, hv, mul_one, norm_real, Real.norm_eq_abs,
    sq_abs, one_pow, ← normSq_eq_norm_sq, hD]
theorem intervalIntegral_center_periodic {T : ℝ} {g : ℝ → ℝ}
    (hg : Function.Periodic g T) (y : ℝ) :
    (∫ t : ℝ in 0..T, g t) = ∫ s : ℝ in -(T / 2)..T / 2, g (s + y) := by
  rw [intervalIntegral.integral_comp_add_right]
  have he : -(T / 2) + y + T = T / 2 + y := by ring
  simpa only [zero_add, he] using hg.intervalIntegral_add_eq 0 (-(T / 2) + y)
theorem periodic_centered_quotient {T C X : ℝ} (hX : X ≠ 0)
    (k u : ℝ → ℝ) (y : ℝ) (hk_even : ∀ s, k (-s) = k s)
    (hK : IntervalIntegrable k volume (-(T / 2)) (T / 2))
    (hplus : IntervalIntegrable (fun s => k s * u (y + s)) volume (-(T / 2)) (T / 2))
    (hminus : IntervalIntegrable (fun s => k s * u (y - s)) volume (-(T / 2)) (T / 2))
    (hmass : C * (∫ s : ℝ in -(T / 2)..T / 2, k s) = 1) :
    (C * (∫ s : ℝ in -(T / 2)..T / 2, k s * u (y + s)) - u y) / X =
      -C / (2 * X) *
        ∫ s : ℝ in -(T / 2)..T / 2, k s * (2 * u y - u (y + s) - u (y - s)) := by
  let Q := ∫ s : ℝ in -(T / 2)..T / 2, k s * u (y + s)
  let K := ∫ s : ℝ in -(T / 2)..T / 2, k s
  have hmirror : (∫ s : ℝ in -(T / 2)..T / 2, k s * u (y - s)) = Q := by
    have h := intervalIntegral.integral_comp_neg (a := -(T / 2)) (b := T / 2)
      (fun s : ℝ => k s * u (y + s))
    simpa only [hk_even, ← sub_eq_add_neg, neg_neg, Q] using h
  have hconst : IntervalIntegrable (fun s : ℝ => k s * (2 * u y)) volume (-(T / 2)) (T / 2) :=
    hK.mul_const _
  have hsplit :
      (∫ s : ℝ in -(T / 2)..T / 2, k s * (2 * u y - u (y + s) - u (y - s))) =
        K * (2 * u y) - Q - Q := by
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (hconst.sub hplus) hminus,
      intervalIntegral.integral_sub hconst hplus, intervalIntegral.integral_mul_const, hmirror]
  change (C * Q - u y) / X = _
  rw [hsplit]
  field_simp [hX]
  change C * K = 1 at hmass
  linear_combination (2 * u y) * hmass
theorem tendsto_line_secondDifference_integral {delta : ℝ → ℝ}
    (hm : Measurable delta) (hi : Integrable (fun s : ℝ => delta s / s ^ 2)) :
    Tendsto (fun X : ℝ => ∫ s : ℝ, delta s / (X ^ 2 + s ^ 2))
      (𝓝[Ioi 0] 0) (𝓝 (∫ s : ℝ, delta s / s ^ 2)) := by
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
    rw [ae_iff]
    have he : {s : ℝ | ¬s ≠ 0} = {0} := by ext s; simp
    rw [he, measure_singleton]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ => ‖delta s / s ^ 2‖) ?_ ?_ hi.norm ?_
  · exact Eventually.of_forall fun X =>
      (hm.div ((measurable_const.add (measurable_id.pow_const 2)) :
        Measurable (fun s : ℝ => X ^ 2 + s ^ 2))).aestronglyMeasurable
  · exact Eventually.of_forall fun X => hne.mono fun s hs => by
      have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
      have hX : 0 < X ^ 2 + s ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg X) hs2
      rw [norm_div, norm_div, Real.norm_of_nonneg hX.le, Real.norm_of_nonneg hs2.le]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hs2 (le_add_of_nonneg_left (sq_nonneg X))
  · filter_upwards [hne] with s hs
    have hc : ContinuousAt (fun X : ℝ => delta s / (X ^ 2 + s ^ 2)) 0 := by
      apply continuousAt_const.div
      · fun_prop
      · simpa only [zero_pow two_ne_zero, zero_add] using pow_ne_zero 2 hs
    simpa only [zero_pow two_ne_zero, zero_add] using hc.tendsto.mono_left nhdsWithin_le_nhds
theorem tendsto_periodic_secondDifference_integral {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {delta d : α → ℝ}
    (hdelta : Measurable delta) (hd : Measurable d)
    (hpos : ∀ᵐ s ∂μ, 0 < d s) (hi : Integrable (fun s => delta s / d s) μ) :
    Tendsto (fun r : ℝ => ∫ s, delta s / ((1 - r) ^ 2 + r * d s) ∂μ)
      (𝓝[Iio 1] 1) (𝓝 (∫ s, delta s / d s ∂μ)) := by
  have hnear : ∀ᶠ r : ℝ in 𝓝[Iio (1 : ℝ)] 1, 1 / 2 < r :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => 2 * ‖delta s / d s‖) ?_ ?_ (hi.norm.const_mul 2) ?_
  · exact Eventually.of_forall fun r =>
      (hdelta.div ((measurable_const.add (measurable_const.mul hd)) :
        Measurable (fun s => (1 - r) ^ 2 + r * d s))).aestronglyMeasurable
  · exact hnear.mono fun r hr => hpos.mono fun s hs => by
      have hdenge : d s / 2 ≤ (1 - r) ^ 2 + r * d s := by
        nlinarith only [mul_le_mul_of_nonneg_right hr.le hs.le, sq_nonneg (1 - r)]
      have hhalf : 0 < d s / 2 := half_pos hs
      have hden := hhalf.trans_le hdenge
      rw [norm_div, norm_div, Real.norm_of_nonneg hden.le, Real.norm_of_nonneg hs.le]
      calc
        _ ≤ ‖delta s‖ / (d s / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) hhalf hdenge
        _ = _ := by ring
  · filter_upwards [hpos] with s hs
    have hc : ContinuousAt (fun r : ℝ => delta s / ((1 - r) ^ 2 + r * d s)) 1 := by
      apply continuousAt_const.div
      · fun_prop
      · simpa only [sub_self, zero_pow two_ne_zero, one_mul, zero_add] using hs.ne'
    simpa only [sub_self, zero_pow two_ne_zero, one_mul, zero_add] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
theorem welded_normal_eq_of_centered_quotients {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {left right : ℝ → ℝ} {deltaP d : α → ℝ} {deltaR : ℝ → ℝ}
    {radius coeff : ℝ → ℝ} {q J : ℝ}
    (hmatch : derivWithin left (Iio 0) 0 - derivWithin right (Ioi 0) 0 = J)
    (hdeltaP : Measurable deltaP) (hd : Measurable d) (hdpos : ∀ᵐ s ∂μ, 0 < d s)
    (hiP : Integrable (fun s => deltaP s / d s) μ)
    (hdeltaR : Measurable deltaR) (hiR : Integrable (fun s => deltaR s / s ^ 2))
    (hradius : Tendsto radius (𝓝[Iio 0] 0) (𝓝[Iio 1] 1))
    (hcoeff : Tendsto coeff (𝓝[Iio 0] 0) (𝓝 ((2 * Real.pi * q ^ 2)⁻¹)))
    (hleftQ : ∀ᶠ X in 𝓝[Iio (0 : ℝ)] 0,
      (left X - left 0) / X =
        coeff X * ∫ s, deltaP s / ((1 - radius X) ^ 2 + radius X * d s) ∂μ)
    (hrightQ : ∀ᶠ X in 𝓝[Ioi (0 : ℝ)] 0,
      (right X - right 0) / X =
        -(2 * Real.pi)⁻¹ * ∫ s : ℝ, deltaR s / (X ^ 2 + s ^ 2)) :
    (2 * Real.pi * q ^ 2)⁻¹ * (∫ s, deltaP s / d s ∂μ)
      + (2 * Real.pi)⁻¹ * (∫ s : ℝ, deltaR s / s ^ 2) = J := by
  have hP := (tendsto_periodic_secondDifference_integral hdeltaP hd hdpos hiP).comp hradius
  have hLt := (hcoeff.mul hP).congr' (Filter.Eventually.mono hleftQ fun _ h => h.symm)
  have hR := tendsto_line_secondDifference_integral hdeltaR hiR
  have hRt := (tendsto_const_nhds.mul hR).congr' (Filter.Eventually.mono hrightQ fun _ h => h.symm)
  have hLd : HasDerivWithinAt left
      ((2 * Real.pi * q ^ 2)⁻¹ * (∫ s, deltaP s / d s ∂μ)) (Iio 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mpr
    change Tendsto (fun X => slope left 0 X) _ _
    simpa only [slope_def_field, sub_zero] using hLt
  have hRd : HasDerivWithinAt right
      (-(2 * Real.pi)⁻¹ * (∫ s : ℝ, deltaR s / s ^ 2)) (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mpr
    change Tendsto (fun X => slope right 0 X) _ _
    simpa only [slope_def_field, sub_zero] using hRt
  rw [hLd.derivWithin (uniqueDiffWithinAt_Iio 0),
    hRd.derivWithin (uniqueDiffWithinAt_Ioi 0)] at hmatch
  linarith only [hmatch]
end Krzyz.BoundaryCapMap
end Replay_BoundaryCapPoissonNormals
noncomputable section Replay_BoundaryCapTraceIntegrability
open Filter Set Complex MeasureTheory Krzyz.AtomMotion
open scoped Topology
namespace Krzyz.BoundaryCapMap
theorem integrable_line_dividedDifference {delta : ℝ → ℝ} (hm : Measurable delta)
    {r B M : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hlocal : ∀ s, |s| ≤ r → |delta s| ≤ B * s ^ 2)
    (hglobal : ∀ s, |delta s| ≤ M) :
    Integrable (fun s : ℝ => delta s / s ^ 2) := by
  let C := max (B * (1 + r ^ 2)) (M * (1 + (r ^ 2)⁻¹))
  have hi : Integrable (fun s : ℝ => C / (1 + s ^ 2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C
  apply hi.mono' (hm.div (measurable_id.pow_const 2)).aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  change ‖delta s / s ^ 2‖ ≤ C / (1 + s ^ 2)
  have hden : 0 < 1 + s ^ 2 := by positivity
  have hC : 0 ≤ C :=
    (mul_nonneg hB (show 0 ≤ 1 + r ^ 2 by positivity)).trans (le_max_left _ _)
  by_cases hs0 : s = 0
  · subst s
    simpa only [zero_pow two_ne_zero, div_zero, norm_zero, add_zero, div_one] using hC
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs0
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hs2]
  apply (div_le_div_iff₀ hs2 hden).mpr
  by_cases hs : |s| ≤ r
  · have hsr : s ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs s]
      exact pow_le_pow_left₀ (abs_nonneg s) hs 2
    calc
      |delta s| * (1 + s ^ 2) ≤ (B * s ^ 2) * (1 + s ^ 2) :=
        mul_le_mul_of_nonneg_right (hlocal s hs) hden.le
      _ ≤ (B * s ^ 2) * (1 + r ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hsr) (mul_nonneg hB hs2.le)
      _ = B * (1 + r ^ 2) * s ^ 2 := by ring
      _ ≤ C * s ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) hs2.le
  · have hsr : r ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs s]
      exact pow_le_pow_left₀ hr.le (le_of_not_ge hs) 2
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr.ne'
    have hratio : 1 ≤ s ^ 2 / r ^ 2 := (one_le_div₀ hr2).mpr hsr
    calc
      |delta s| * (1 + s ^ 2) ≤ M * (1 + s ^ 2) :=
        mul_le_mul_of_nonneg_right (hglobal s) hden.le
      _ ≤ M * (s ^ 2 / r ^ 2 + s ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hratio le_rfl) hM
      _ = M * (1 + (r ^ 2)⁻¹) * s ^ 2 := by ring
      _ ≤ C * s ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hs2.le
open BoundaryTrace
theorem integrable_seam_line_trace_dividedDifference_of_quadratic
    {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℝ}
    (hq : 0 < q) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    {l r y ε B : ℝ} (hy : y ∈ Ioo l r) (hε : 0 < ε) (hB : 0 ≤ B)
    (hquad : ∀ s, |s| ≤ ε →
      |2 * scaledTrace hq p hp y - scaledTrace hq p hp (y + s) -
        scaledTrace hq p hp (y - s)| ≤ B * s ^ 2) :
    let u := fun t : ℝ => if t ∈ Icc l r then scaledTrace hq p hp t else 0
    Integrable (fun s : ℝ => (2 * u y - u (y + s) - u (y - s)) / s ^ 2) := by
  dsimp only
  let u := fun t : ℝ => if t ∈ Icc l r then scaledTrace hq p hp t else 0
  let delta := fun s : ℝ => 2 * u y - u (y + s) - u (y - s)
  let ρ := min ε (min (y - l) (r - y))
  have hρ : 0 < ρ := lt_min hε (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))
  have hcont := continuous_scaledTrace hq p hp
  have hT : 2 * Real.pi * q ≠ 0 := (mul_pos Real.two_pi_pos hq).ne'
  have hbounded := (periodic_scaledTrace hq p hp).isBounded_of_continuous hT hcont
  obtain ⟨M, hM⟩ := hbounded.exists_norm_le
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_range_self y))
  have huEq : u = (Icc l r).indicator (scaledTrace hq p hp) := by
    funext t
    by_cases ht : t ∈ Icc l r
    · simp only [u, if_pos ht, indicator_of_mem ht]
    · simp only [u, if_neg ht, indicator_of_notMem ht]
  have hu : Measurable u := huEq.symm ▸ hcont.measurable.indicator measurableSet_Icc
  have hdelta : Measurable delta :=
    (measurable_const.sub (hu.comp (measurable_const.add measurable_id))).sub
      (hu.comp (measurable_const.sub measurable_id))
  have huB (t : ℝ) : ‖u t‖ ≤ M := by
    by_cases ht : t ∈ Icc l r
    · simpa only [u, if_pos ht] using hM _ (mem_range_self t)
    · simpa only [u, if_neg ht, norm_zero] using hMn
  change Integrable (fun s : ℝ => delta s / s ^ 2)
  apply integrable_line_dividedDifference hdelta hρ hB (show 0 ≤ 4 * M by positivity)
  · intro s hs
    have hε' : |s| ≤ ε := hs.trans (min_le_left _ _)
    have hl : |s| ≤ y - l := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr : |s| ≤ r - y := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hplus : y + s ∈ Icc l r := by
      constructor
      · linarith only [(abs_le.mp hl).1]
      · linarith only [(abs_le.mp hr).2]
    have hminus : y - s ∈ Icc l r := by
      constructor
      · linarith only [(abs_le.mp hl).2]
      · linarith only [(abs_le.mp hr).1]
    have hyClosed : y ∈ Icc l r := ⟨hy.1.le, hy.2.le⟩
    simpa only [delta, u, if_pos hyClosed, if_pos hplus, if_pos hminus] using hquad s hε'
  · intro s
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖2 * u y - u (y + s)‖ + ‖u (y - s)‖ := norm_sub_le _ _
      _ ≤ ‖2 * u y‖ + ‖u (y + s)‖ + ‖u (y - s)‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ 4 * M := by
        rw [norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        linarith only [huB y, huB (y + s), huB (y - s)]
theorem centered_chord_lower {q s : ℝ} (hq : 0 < q) (hs : |s| ≤ Real.pi * q) :
    (4 / (Real.pi ^ 2 * q ^ 2)) * s ^ 2 ≤ normSq (site (s / q) - 1) := by
  have hs' : |s / q| ≤ Real.pi := by
    rw [abs_div, abs_of_pos hq]
    exact (div_le_iff₀ hq).mpr hs
  have hcos := Real.cos_le_one_sub_mul_cos_sq hs'
  have he : normSq (site (s / q) - 1) = 2 - 2 * Real.cos (s / q) := by
    rw [site, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im, mul_I_re, mul_I_im,
      ofReal_re, ofReal_im, neg_zero, add_zero, zero_add, one_re, one_im, sub_zero]
    nlinarith only [Real.sin_sq_add_cos_sq (s / q)]
  rw [he]
  have hscale : 4 / (Real.pi ^ 2 * q ^ 2) * s ^ 2 =
      4 / Real.pi ^ 2 * (s / q) ^ 2 := by
    field_simp [Real.pi_ne_zero, hq.ne']
  rw [hscale]
  calc
    _ = 2 - 2 * (1 - 2 / Real.pi ^ 2 * (s / q) ^ 2) := by ring
    _ ≤ _ := by linarith only [hcos]
theorem integrableOn_periodic_chord_dividedDifference {delta : ℝ → ℝ}
    (hm : Measurable delta) (hi : Integrable (fun s : ℝ => delta s / s ^ 2))
    {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun s : ℝ => delta s / normSq (site (s / q) - 1))
      (Icc (-(Real.pi * q)) (Real.pi * q)) := by
  let A := Icc (-(Real.pi * q)) (Real.pi * q)
  let c := 4 / (Real.pi ^ 2 * q ^ 2)
  have hc : 0 < c := by unfold c; positivity
  have hbound : Integrable (fun s : ℝ => c⁻¹ * ‖delta s / s ^ 2‖) (volume.restrict A) :=
    (hi.norm.const_mul _).integrableOn
  have hmDen : Measurable (fun s : ℝ => normSq (site (s / q) - 1)) := by
    have hsite : Continuous site :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    exact (Complex.continuous_normSq.comp ((hsite.comp (continuous_id.div_const q)).sub
      continuous_const)).measurable
  apply hbound.mono' (hm.div hmDen).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (show MeasurableSet A from measurableSet_Icc)] with s hs
  change ‖delta s / normSq (site (s / q) - 1)‖ ≤ c⁻¹ * ‖delta s / s ^ 2‖
  by_cases hs0 : s = 0
  · subst s
    simp [site]
  have hcLower : c * s ^ 2 ≤ normSq (site (s / q) - 1) :=
    centered_chord_lower hq (abs_le.mpr hs)
  have hsq : 0 < s ^ 2 := sq_pos_of_ne_zero hs0
  have hcd : 0 < c * s ^ 2 := mul_pos hc hsq
  have hd : 0 < normSq (site (s / q) - 1) := hcd.trans_le hcLower
  rw [norm_div, norm_div, Real.norm_of_nonneg hd.le, Real.norm_of_nonneg hsq.le]
  calc
    _ ≤ ‖delta s‖ / (c * s ^ 2) :=
      div_le_div_of_nonneg_left (norm_nonneg _) hcd hcLower
    _ = _ := by ring
end Krzyz.BoundaryCapMap
end Replay_BoundaryCapTraceIntegrability
noncomputable section Replay_BoundaryCapTraceRegularity
open Filter Set Complex Krzyz.AtomMotion
open scoped Topology
namespace Krzyz.BoundaryCapMap
open BoundaryClosed BoundaryTrace
theorem tendsto_left_horizontal_axis {z : ℂ} (hz : z.re = 0) :
    Tendsto (fun X : ℝ => z + (X : ℂ)) (𝓝[Iio (0 : ℝ)] 0)
      (𝓝[{v : ℂ | v.re < 0}] z) := by
  have hc : ContinuousAt (fun X : ℝ => z + (X : ℂ)) 0 :=
    continuousAt_const.add Complex.continuous_ofReal.continuousAt
  have ht : Tendsto (fun X : ℝ => z + (X : ℂ)) (𝓝 0) (𝓝 z) := by
    simpa only [ofReal_zero, add_zero] using hc.tendsto
  have he : ∀ᶠ X : ℝ in 𝓝[Iio (0 : ℝ)] 0, X < 0 := self_mem_nhdsWithin
  refine tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds, ?_⟩
  exact he.mono fun X hX => by
    simpa only [mem_setOf_eq, add_re, hz, ofReal_re, zero_add] using hX
theorem continuous_axis_value_of_left_inverse {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 0 < q) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    {W : ℂ → ℂ} {t : ℝ} (hc : ContinuousAt W ((t : ℂ) * I))
    (he : ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] ((t : ℂ) * I),
      W z = closedInverse hq p hp (exp (z / (q : ℂ)))) :
    W ((t : ℂ) * I) = closedInverse hq p hp (site (t / q)) := by
  let z₀ := (t : ℂ) * I
  have hz : z₀.re = 0 := by simp [z₀]
  have hpath := tendsto_left_horizontal_axis hz
  have heq : exp (z₀ / (q : ℂ)) = site (t / q) := by
    unfold site
    congr 1
    push_cast
    unfold z₀
    ring
  have hExpC : ContinuousAt (fun z : ℂ => exp (z / (q : ℂ))) z₀ := by fun_prop
  have hExp : Tendsto (fun z : ℂ => exp (z / (q : ℂ))) (𝓝[{z : ℂ | z.re < 0}] z₀)
      (𝓝[closedDisk] site (t / q)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← heq]
      exact hExpC.tendsto.mono_left nhdsWithin_le_nhds
    · have hm : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | z.re < 0}] z₀, z.re < 0 := self_mem_nhdsWithin
      exact hm.mono fun z hz' => by
        apply mem_closedDisk.mpr
        rw [norm_exp, Complex.div_ofReal_re]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hz'.le hq.le)
  have hsite : site (t / q) ∈ closedDisk := mem_closedDisk.mpr (norm_site _).le
  have hClosed := (continuousOn_closedInverse hq p hp (site (t / q)) hsite).tendsto.comp hExp
  have hLeft := (hClosed.comp hpath).congr'
    (Filter.Eventually.mono (hpath.eventually he) fun _ hz' => hz'.symm)
  have hW := hc.tendsto.comp (hpath.mono_right nhdsWithin_le_nhds)
  exact tendsto_nhds_unique hW hLeft
theorem exists_shared_axis_inverse_with_deriv_at_inner_arc {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    {a b θ : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t) (hθ : θ ∈ Ioo a b)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hregular : ContourAtomMotion.phaseDeriv n p (boundaryPoint (n : ℝ) p θ) ≠ 0) :
    let hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    let y := (n : ℝ) * boundaryAngle (n : ℝ) p θ
    let w := boundaryPoint (n : ℝ) p θ
    ∃ W : ℂ → ℂ, AnalyticAt ℂ W ((y : ℂ) * I) ∧
      W ((y : ℂ) * I) = w ∧
      HasDerivAt W (((n : ℂ) / w * ContourAtomMotion.phaseDeriv n p w)⁻¹) ((y : ℂ) * I) ∧
      ∀ᶠ t : ℝ in 𝓝 y, W ((t : ℂ) * I) = closedInverse hq p hp (site (t / (n : ℝ))) := by
  dsimp only
  let hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let c := (a + b) / 2
  let w := boundaryPoint (n : ℝ) p θ
  let y := (n : ℝ) * boundaryAngle (n : ℝ) p θ
  let z := (y : ℂ) * I
  have hz : coordinate c n p w = z :=
    coordinate_inner_arc_eq_imaginary n hn p hp hwidth ⟨hθ.1.le, hθ.2.le⟩
  have hInv :=
    exists_shared_local_inverse_at_inner_arc n hn p hp hwidth hpos hθ hcrit hbij hregular
  dsimp only at hInv
  rw [show coordinate ((a + b) / 2) n p (boundaryPoint (n : ℝ) p θ) = z from hz] at hInv
  obtain ⟨W, hW, hWz, hWd, _, hWL, _⟩ := hInv
  have hWL' : ∀ᶠ v in 𝓝[{v : ℂ | v.re < 0}] z,
      W v = closedInverse hq p hp (exp (v / ((n : ℝ) : ℂ))) := by
    simpa only [ofReal_natCast] using hWL
  obtain ⟨U, hU, hUopen, hzU⟩ := eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hWL')
  refine ⟨W, hW, hWz, hWd, ?_⟩
  let axis := fun t : ℝ => (t : ℂ) * I
  have haxis : ContinuousAt axis y := by fun_prop
  filter_upwards [haxis.tendsto.eventually (hUopen.mem_nhds hzU),
    haxis.tendsto.eventually hW.eventually_analyticAt] with t htU htW
  have hmatch : ∀ᶠ v in 𝓝[{v : ℂ | v.re < 0}] (axis t),
      W v = closedInverse hq p hp (exp (v / ((n : ℝ) : ℂ))) := by
    apply eventually_nhdsWithin_iff.mpr
    have hmem : ∀ᶠ v in 𝓝 (axis t), v ∈ U := hUopen.mem_nhds htU
    exact hmem.mono fun v hv => hU v hv
  exact continuous_axis_value_of_left_inverse hq p hp (t := t) htW.continuousAt hmatch
theorem exists_shared_axis_inverse_at_inner_arc {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    {a b θ : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t) (hθ : θ ∈ Ioo a b)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hregular : ContourAtomMotion.phaseDeriv n p (boundaryPoint (n : ℝ) p θ) ≠ 0) :
    let hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    let y := (n : ℝ) * boundaryAngle (n : ℝ) p θ
    ∃ W : ℂ → ℂ, AnalyticAt ℂ W ((y : ℂ) * I) ∧
      W ((y : ℂ) * I) = boundaryPoint (n : ℝ) p θ ∧
      ∀ᶠ t : ℝ in 𝓝 y, W ((t : ℂ) * I) = closedInverse hq p hp (site (t / (n : ℝ))) := by
  obtain ⟨W, hW, hWz, _, hEq⟩ :=
    exists_shared_axis_inverse_with_deriv_at_inner_arc n hn p hp hwidth hpos hθ hcrit hbij hregular
  exact ⟨W, hW, hWz, hEq⟩
theorem contDiffAt_re_analytic_along_imaginary_axis {A : ℂ → ℂ} {y : ℝ}
    (hA : AnalyticAt ℂ A ((y : ℂ) * I)) :
    ContDiffAt ℝ 2 (fun t : ℝ => (A ((t : ℂ) * I)).re) y := by
  let axis := fun t : ℝ => (t : ℂ) * I
  have hCast : ContDiffAt ℝ 2 (fun t : ℝ => (t : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt
  have haxisc : ContDiffAt ℝ 2 axis y := hCast.mul contDiffAt_const
  have hAcomplex : ContDiffAt ℂ 2 A (axis y) := hA.contDiffAt
  have hAreal : ContDiffAt ℝ 2 A (axis y) := hAcomplex.restrict_scalars ℝ
  exact (Complex.reCLM.contDiff.contDiffAt.comp y
    (hAreal.comp y haxisc)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
theorem contDiffAt_scaledTrace_open_seam {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    {a b θ : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t) (hθ : θ ∈ Ioo a b)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hregular : ContourAtomMotion.phaseDeriv n p (boundaryPoint (n : ℝ) p θ) ≠ 0) :
    ContDiffAt ℝ 2 (scaledTrace (Nat.cast_pos.mpr hn) p hp)
      ((n : ℝ) * boundaryAngle (n : ℝ) p θ) := by
  let hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let c := (a + b) / 2
  let w := boundaryPoint (n : ℝ) p θ
  let y := (n : ℝ) * boundaryAngle (n : ℝ) p θ
  let z := (y : ℂ) * I
  obtain ⟨W, hW, hWz, hAxisW⟩ :=
    exists_shared_axis_inverse_at_inner_arc n hn p hp hwidth hpos hθ hcrit hbij hregular
  have hwS : w ∈ sector c := by
    simpa only [w, boundaryPoint, BoundaryRadial.point, site, exp_add, ← ofReal_exp] using
      (sector_and_rotatedLog_of_angle (x := -zeroRadius (n : ℝ) p θ) hwidth hθ.1.le hθ.2.le).1
  have hWzS : W z ∈ sector c := hWz.symm ▸ hwS
  have hWS : ∀ᶠ v in 𝓝 z, W v ∈ sector c :=
    hW.continuousAt.tendsto.eventually ((isOpen_sector c).mem_nhds hWzS)
  let A := fun v : ℂ => -(n : ℂ) * rotatedLog c (W v)
  have hA : AnalyticAt ℂ A z :=
    analyticAt_const.mul ((analyticOnNhd_rotatedLog c (W z) hWzS).comp hW)
  let axis := fun t : ℝ => (t : ℂ) * I
  have haxis : ContinuousAt axis y := by fun_prop
  have hSmooth : ContDiffAt ℝ 2 (fun t : ℝ => (A (axis t)).re) y :=
    contDiffAt_re_analytic_along_imaginary_axis hA
  apply hSmooth.congr_of_eventuallyEq
  filter_upwards [hAxisW, haxis.tendsto.eventually hWS] with t he htS
  rw [scaledTrace, logTrace_eq_radial_log, ← he]
  simp only [A, axis, neg_mul, neg_re, mul_re, natCast_re, natCast_im,
    zero_mul, sub_zero, rotatedLog_re_eq_log_norm htS]
theorem exists_local_symmetric_quadratic_of_contDiffAt {f : ℝ → ℝ} {y : ℝ}
    (hf : ContDiffAt ℝ 2 f y) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 ≤ B ∧
      ∀ s, |s| ≤ ε → |2 * f y - f (y + s) - f (y - s)| ≤ B * s ^ 2 := by
  obtain ⟨U, hU, hfU⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp hU
  let S := Metric.ball y R
  have hyS : y ∈ S := Metric.mem_ball_self hR
  have hT := taylor_isLittleO (convex_ball y R) hyS (hfU.mono hRU)
  have hErr := hT.bound (show (0 : ℝ) < 1 by norm_num)
  have heq : 𝓝[S] y = 𝓝 y := nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hR)
  rw [heq] at hErr
  obtain ⟨δ, hδ, hδErr⟩ := Metric.eventually_nhds_iff_ball.mp hErr
  let L := iteratedDerivWithin 1 f S y
  let Q := (2 : ℝ)⁻¹ * iteratedDerivWithin 2 f S y
  have hPoly (s : ℝ) : taylorWithinEval f 2 S y (y + s) =
      f y + L * s + Q * s ^ 2 := by
    rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval,
      add_sub_cancel_left]
    norm_num [L, Q, smul_eq_mul]
    ring
  have hSmall (s : ℝ) (hs : |s| < δ) :
      |f (y + s) - (f y + L * s + Q * s ^ 2)| ≤ s ^ 2 := by
    have hm : y + s ∈ Metric.ball y δ := by
      simpa only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left] using hs
    have h := hδErr (y + s) hm
    change ‖f (y + s) - taylorWithinEval f 2 S y (y + s)‖ ≤ _ at h
    rw [hPoly s] at h
    simpa only [Real.norm_eq_abs, one_mul, add_sub_cancel_left,
      abs_of_nonneg (sq_nonneg s)] using h
  refine ⟨δ / 2, 2 + 2 * |Q|, half_pos hδ, by positivity, ?_⟩
  intro s hs
  have hsδ : |s| < δ := hs.trans_lt (half_lt_self hδ)
  have hA := hSmall s hsδ
  have hB := hSmall (-s) (by simpa only [abs_neg] using hsδ)
  let E := f (y + s) - (f y + L * s + Q * s ^ 2)
  let F := f (y - s) - (f y + L * (-s) + Q * s ^ 2)
  have he : |E| ≤ s ^ 2 := hA
  have hv : |F| ≤ s ^ 2 := by simpa only [F, sub_eq_add_neg, neg_sq] using hB
  rw [show 2 * f y - f (y + s) - f (y - s) = -(E + F + 2 * Q * s ^ 2) from by
    simp only [E, F]; ring]
  rw [abs_neg]
  calc
    _ ≤ (|E| + |F|) + |2 * Q * s ^ 2| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
        abs_of_nonneg (sq_nonneg s)]
      linarith only [he, hv]
theorem exists_local_symmetric_quadratic_scaledTrace {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i)
    {a b θ : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t) (hθ : θ ∈ Ioo a b)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hregular : ContourAtomMotion.phaseDeriv n p (boundaryPoint (n : ℝ) p θ) ≠ 0) :
    let y := (n : ℝ) * boundaryAngle (n : ℝ) p θ
    let u := scaledTrace (Nat.cast_pos.mpr hn) p hp
    ∃ ε B : ℝ, 0 < ε ∧ 0 ≤ B ∧
      ∀ s, |s| ≤ ε → |2 * u y - u (y + s) - u (y - s)| ≤ B * s ^ 2 :=
  exists_local_symmetric_quadratic_of_contDiffAt
    (contDiffAt_scaledTrace_open_seam n hn p hp hwidth hpos hθ hcrit hbij hregular)
end Krzyz.BoundaryCapMap
end Replay_BoundaryCapTraceRegularity
noncomputable section Replay_BoundarySymmetricDeficit
namespace Krzyz.BoundaryCapMap
def symmetricDeficit (u : ℝ → ℝ) (y s : ℝ) : ℝ :=
  2 * u y - u (y + s) - u (y - s)
end Krzyz.BoundaryCapMap
end Replay_BoundarySymmetricDeficit
noncomputable section Replay_BoundaryCapPhysicalOperator
open Filter Set Complex MeasureTheory Krzyz.AtomMotion
open scoped Topology
namespace Krzyz.BoundaryCapMap
theorem tendsto_periodic_physical_radius {q : ℝ} (hq : 0 < q) :
    Tendsto (fun X : ℝ => Real.exp (X / q)) (𝓝[Iio 0] 0) (𝓝[Iio 1] 1) := by
  have hc : ContinuousAt (fun X : ℝ => Real.exp (X / q)) 0 := by fun_prop
  have hleft : ∀ᶠ X : ℝ in 𝓝[Iio (0 : ℝ)] 0, X < 0 := self_mem_nhdsWithin
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, hleft.mono fun _ h =>
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos h hq)⟩
  simpa only [zero_div, Real.exp_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
theorem tendsto_periodic_physical_coefficient {q : ℝ} (hq : 0 < q) :
    Tendsto (fun X : ℝ => -((2 * Real.pi * q)⁻¹ * (1 - Real.exp (X / q) ^ 2)) / (2 * X))
      (𝓝[Iio 0] 0) (𝓝 ((2 * Real.pi * q ^ 2)⁻¹)) := by
  have hlinear : HasDerivAt (fun X : ℝ => (2 / q) * X) (2 / q) 0 :=
    hasDerivAt_const_mul (2 / q)
  have hexp : HasDerivAt (fun X : ℝ => Real.exp ((2 / q) * X)) (2 / q) 0 := by
    simpa only [mul_zero, Real.exp_zero, one_mul] using hlinear.exp
  have hSlope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    (hexp.hasDerivWithinAt (s := Iio (0 : ℝ)))
  have hSlope' : Tendsto (fun X : ℝ => (Real.exp ((2 / q) * X) - 1) / X)
      (𝓝[Iio 0] 0) (𝓝 (2 / q)) := by
    change Tendsto (fun X : ℝ => slope (fun t : ℝ => Real.exp ((2 / q) * t)) 0 X) _ _ at hSlope
    simpa only [slope_def_field, mul_zero, Real.exp_zero, sub_zero] using hSlope
  have hlimit : (2 * Real.pi * q)⁻¹ / 2 * (2 / q) = (2 * Real.pi * q ^ 2)⁻¹ := by
    field_simp [Real.pi_ne_zero, hq.ne']
  rw [← hlimit]
  refine (tendsto_const_nhds.mul hSlope').congr' (Eventually.of_forall fun X => ?_)
  have he : Real.exp ((2 / q) * X) = Real.exp (X / q) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  change (2 * Real.pi * q)⁻¹ / 2 * ((Real.exp ((2 / q) * X) - 1) / X) = _
  rw [he]
  ring
theorem site_add_coordinates (x y : ℝ) : site (x + y) = site x * site y := by
  simp only [site, ofReal_add, add_mul, exp_add]
theorem site_turn (x : ℝ) : site (x + 2 * Real.pi) = site x := by
  rw [site_add_coordinates]
  have ht : site (2 * Real.pi) = 1 := by
    unfold site
    push_cast
    exact exp_two_pi_mul_I
  rw [ht, mul_one]
theorem physical_poissonKernel_centered {q : ℝ} (_hq : 0 < q) (X y s : ℝ) :
    poissonKernel 0 (exp (((y : ℂ) * I + (X : ℂ)) / (q : ℂ))) (site ((s + y) / q)) =
      (1 - Real.exp (X / q) ^ 2) /
        ((1 - Real.exp (X / q)) ^ 2 + Real.exp (X / q) * normSq (site (s / q) - 1)) := by
  have hz : exp (((y : ℂ) * I + (X : ℂ)) / (q : ℂ)) =
      (Real.exp (X / q) : ℂ) * site (y / q) := by
    have hCast : ((X / q : ℝ) : ℂ) = (X : ℂ) / (q : ℂ) := Complex.ofReal_div X q
    rw [add_div, exp_add, mul_comm, site, ← hCast, ← ofReal_exp]
    push_cast
    congr 1
    ring
  have hs : site ((s + y) / q) = site (s / q) * site (y / q) := by
    rw [add_div, site_add_coordinates]
  have hc : normSq (site ((s + y) / q) - site (y / q)) = normSq (site (s / q) - 1) := by
    rw [hs, ← sub_one_mul, map_mul, normSq_eq_norm_sq (site (y / q)), norm_site,
      one_pow, mul_one]
  rw [hz, poissonKernel_radius_eq_chord (Real.exp (X / q)) (norm_site _) (norm_site _), hc]
theorem chord_even (x : ℝ) : normSq (site (-x) - 1) = normSq (site x - 1) := by
  have hprod : site (-x) * site x = 1 := by
    rw [← site_add_coordinates, neg_add_cancel]
    simp [site]
  calc
    _ = normSq ((site (-x) - 1) * site x) := by
      rw [map_mul, normSq_eq_norm_sq (site x), norm_site, one_pow, mul_one]
    _ = _ := by rw [sub_mul, hprod, one_mul, normSq_eq_norm_sq, normSq_eq_norm_sq, norm_sub_rev]
theorem periodicPoisson_physical_centered_quotient {q X : ℝ} (hq : 0 < q) (hX : X < 0)
    (u : ℝ → ℝ) (huc : Continuous u) (huT : Function.Periodic u (2 * Real.pi * q)) (y : ℝ) :
    ((2 * Real.pi * q)⁻¹ * (∫ t : ℝ in 0..2 * Real.pi * q,
        poissonKernel 0 (exp (((y : ℂ) * I + (X : ℂ)) / (q : ℂ))) (site (t / q)) * u t)
      - u y) / X =
      (-((2 * Real.pi * q)⁻¹ * (1 - Real.exp (X / q) ^ 2)) / (2 * X)) *
        ∫ s : ℝ in -(Real.pi * q)..Real.pi * q,
          (2 * u y - u (y + s) - u (y - s)) /
            ((1 - Real.exp (X / q)) ^ 2 + Real.exp (X / q) * normSq (site (s / q) - 1)) := by
  let T := 2 * Real.pi * q
  let z := (y : ℂ) * I + (X : ℂ)
  let r := Real.exp (X / q)
  let k := fun s : ℝ => ((1 - r) ^ 2 + r * normSq (site (s / q) - 1))⁻¹
  let C := T⁻¹ * (1 - r ^ 2)
  let K := fun t : ℝ => poissonKernel 0 (exp (z / (q : ℂ))) (site (t / q))
  have hz : z.re < 0 := by simpa [z] using hX
  have hKT : Function.Periodic K T := by
    intro t
    have ht : (t + T) / q = t / q + 2 * Real.pi := by
      unfold T
      rw [add_div, mul_div_cancel_right₀ _ hq.ne']
    simp only [K, ht, site_turn]
  have hhalf : T / 2 = Real.pi * q := by unfold T; ring
  have hKk (s : ℝ) : K (s + y) = (1 - r ^ 2) * k s :=
    (physical_poissonKernel_centered hq X y s).trans (by unfold r k; rw [div_eq_mul_inv])
  have hmass : C * (∫ s : ℝ in -(T / 2)..T / 2, k s) = 1 := by
    have hconst : Differentiable ℂ (fun _ : ℂ => (1 : ℂ)) := differentiable_const _
    have hd : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) disk := hconst.diffContOnCl
    have he : T⁻¹ * (∫ t : ℝ in 0..T, K t) = 1 := by
      simpa only [one_re, mul_one, K, T] using BoundaryTrace.periodicPoisson_eq_real_part hq hd hz
    rw [intervalIntegral_center_periodic hKT y] at he
    simp_rw [hKk] at he
    rwa [intervalIntegral.integral_const_mul, ← mul_assoc] at he
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hX hq)
  have hk : Continuous k := by
    have hs : Continuous site :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have hc : Continuous (fun s : ℝ => normSq (site (s / q) - 1)) :=
      Complex.continuous_normSq.comp ((hs.comp (continuous_id.div_const q)).sub continuous_const)
    exact (continuous_const.add (continuous_const.mul hc)).inv₀ (fun s =>
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hr.ne'))
        (mul_nonneg (Real.exp_pos _).le (normSq_nonneg _))).ne')
  have hplus : Continuous (fun s : ℝ => k s * u (y + s)) :=
    hk.mul (huc.comp (continuous_const.add continuous_id))
  have hminus : Continuous (fun s : ℝ => k s * u (y - s)) :=
    hk.mul (huc.comp (continuous_const.sub continuous_id))
  have hk_even (s : ℝ) : k (-s) = k s := by
    simp only [k, neg_div, chord_even]
  have hcenter := intervalIntegral_center_periodic (hKT.mul huT) y
  simp only [Pi.mul_apply] at hcenter
  change (T⁻¹ * (∫ t : ℝ in 0..T, K t * u t) - u y) / X = _
  rw [hcenter]
  simp_rw [hKk, add_comm _ y, mul_assoc]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc]
  have he := periodic_centered_quotient hX.ne k u y hk_even
    (hk.intervalIntegrable _ _) (hplus.intervalIntegrable _ _) (hminus.intervalIntegrable _ _) hmass
  rw [hhalf] at he ⊢
  simpa only [C, T, r, k, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using he
theorem integrable_linePoisson_offset {X : ℝ} (hX : 0 < X)
    {v : ℝ → ℝ} (hv : Measurable v) {M : ℝ} (hM : ∀ s, ‖v s‖ ≤ M) :
    Integrable (fun s : ℝ => X / (X ^ 2 + s ^ 2) * v s) := by
  have hi := (integrable_comp_div_iff (fun s : ℝ => (1 + s ^ 2)⁻¹) hX.ne').mpr
    integrable_inv_one_add_sq
  have hk : Integrable (fun s : ℝ => X / (X ^ 2 + s ^ 2)) := by
    have h := hi.const_mul X⁻¹
    convert h using 1
    funext s
    have hden : X ^ 2 + s ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero hX.ne') (sq_nonneg s)).ne'
    have hden' : 1 + (s / X) ^ 2 ≠ 0 := by positivity
    field_simp [hX.ne', hden, hden']
  have hc : Continuous (fun s : ℝ => X / (X ^ 2 + s ^ 2)) := by
    apply continuous_const.div (by fun_prop)
    intro s
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hX.ne') (sq_nonneg s)).ne'
  apply (hk.norm.mul_const M).mono' (hc.measurable.mul hv).aestronglyMeasurable
  exact Eventually.of_forall fun s => by
    change ‖(X / (X ^ 2 + s ^ 2)) * v s‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM s) (norm_nonneg _)
theorem measurable_symmetricDeficit {u : ℝ → ℝ} (hu : Measurable u) (y : ℝ) :
    Measurable (symmetricDeficit u y) :=
  (measurable_const.sub (hu.comp (measurable_const.add measurable_id))).sub
    (hu.comp (measurable_const.sub measurable_id))
theorem abs_symmetricDeficit_le {u : ℝ → ℝ} {M : ℝ}
    (hM : ∀ t, ‖u t‖ ≤ M) (y s : ℝ) : |symmetricDeficit u y s| ≤ 4 * M := by
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ‖2 * u y - u (y + s)‖ + ‖u (y - s)‖ := norm_sub_le _ _
    _ ≤ ‖2 * u y‖ + ‖u (y + s)‖ + ‖u (y - s)‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ _ := by
      rw [norm_mul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      linarith only [hM y, hM (y + s), hM (y - s)]
def weldedTraceOperator (q : ℝ) (u v : ℝ → ℝ) (y : ℝ) : ℝ :=
  (2 * Real.pi * q ^ 2)⁻¹ * (∫ s : ℝ in Ioc (-(Real.pi * q)) (Real.pi * q),
    symmetricDeficit u y s / normSq (site (s / q) - 1)) +
  (2 * Real.pi)⁻¹ * ∫ s : ℝ, symmetricDeficit v y s / s ^ 2
theorem weldedTraceOperator_eq_of_deriv_match {q y J : ℝ} (hq : 0 < q)
    {u v left right : ℝ → ℝ}
    (hu : Continuous u) (huT : Function.Periodic u (2 * Real.pi * q))
    (hv : Measurable v) {M : ℝ} (hM : ∀ s, ‖v s‖ ≤ M)
    (hleft0 : left 0 = u y) (hright0 : right 0 = v y)
    (hleft : ∀ X < 0, left X = (2 * Real.pi * q)⁻¹ * (∫ t : ℝ in 0..2 * Real.pi * q,
      poissonKernel 0 (exp (((y : ℂ) * I + (X : ℂ)) / (q : ℂ))) (site (t / q)) * u t))
    (hright : ∀ X > 0, right X = Real.pi⁻¹ * ∫ t : ℝ,
      X / normSq ((t : ℂ) * I - ((y : ℂ) * I + (X : ℂ))) * v t)
    (hiP : Integrable (fun s : ℝ => symmetricDeficit u y s / s ^ 2))
    (hiR : Integrable (fun s : ℝ => symmetricDeficit v y s / s ^ 2))
    (hJ : derivWithin left (Iio 0) 0 - derivWithin right (Ioi 0) 0 = J) :
    weldedTraceOperator q u v y = J := by
  let A := Ioc (-(Real.pi * q)) (Real.pi * q)
  let μ := (volume : Measure ℝ).restrict A
  let d := fun s : ℝ => normSq (site (s / q) - 1)
  let rad := fun X : ℝ => Real.exp (X / q)
  let coeff := fun X : ℝ => -((2 * Real.pi * q)⁻¹ * (1 - rad X ^ 2)) / (2 * X)
  have hA : MeasurableSet A := measurableSet_Ioc
  have hAd : ∀ᵐ s ∂μ, 0 < d s := by
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
      rw [ae_iff]
      have he : {s : ℝ | ¬s ≠ 0} = {0} := by ext s; simp
      rw [he, measure_singleton]
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hne] with s hs hn
    exact (mul_pos (by positivity : 0 < 4 / (Real.pi ^ 2 * q ^ 2)) (sq_pos_of_ne_zero hn)).trans_le
      (centered_chord_lower hq (abs_le.mpr ⟨hs.1.le, hs.2⟩))
  have hd : Measurable d := by
    have hs : Continuous site :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    exact (Complex.continuous_normSq.comp ((hs.comp (continuous_id.div_const q)).sub
      continuous_const)).measurable
  have hiP' : Integrable (fun s : ℝ => symmetricDeficit u y s / d s) μ :=
    (integrableOn_periodic_chord_dividedDifference
      (measurable_symmetricDeficit hu.measurable y) hiP hq).mono_set Ioc_subset_Icc_self
  have hhalf : -(Real.pi * q) ≤ Real.pi * q := neg_le_self (mul_nonneg Real.pi_pos.le hq.le)
  have hleftQ : ∀ᶠ X in 𝓝[Iio (0 : ℝ)] 0,
      (left X - left 0) / X =
        coeff X * ∫ s, symmetricDeficit u y s / ((1 - rad X) ^ 2 + rad X * d s) ∂μ := by
    have hneg : ∀ᶠ X : ℝ in 𝓝[Iio (0 : ℝ)] 0, X < 0 := self_mem_nhdsWithin
    exact hneg.mono fun X hX => by
      rw [hleft X hX, hleft0]
      simpa only [intervalIntegral.integral_of_le hhalf, coeff, rad, d, μ, A, symmetricDeficit] using
        periodicPoisson_physical_centered_quotient hq hX u hu huT y
  have hrightQ : ∀ᶠ X in 𝓝[Ioi (0 : ℝ)] 0,
      (right X - right 0) / X =
        -(2 * Real.pi)⁻¹ * ∫ s : ℝ, symmetricDeficit v y s / (X ^ 2 + s ^ 2) := by
    have hpos : ∀ᶠ X : ℝ in 𝓝[Ioi (0 : ℝ)] 0, 0 < X := self_mem_nhdsWithin
    exact hpos.mono fun X hX => by
      rw [hright X hX, hright0]
      have hk : Integrable (fun s : ℝ => X / (X ^ 2 + s ^ 2)) := by
        simpa only [mul_one] using integrable_linePoisson_offset hX
          (v := fun _ => 1) measurable_const (M := 1) (fun _ => by simp)
      exact linePoisson_centered_quotient v y hX hk
        (integrable_linePoisson_offset hX (hv.comp (measurable_const.add measurable_id)) (fun s => hM (y + s)))
        (integrable_linePoisson_offset hX (hv.comp (measurable_const.sub measurable_id)) (fun s => hM (y - s)))
  unfold weldedTraceOperator
  exact welded_normal_eq_of_centered_quotients hJ
    (measurable_symmetricDeficit hu.measurable y) hd hAd hiP'
    (measurable_symmetricDeficit hv y) hiR (tendsto_periodic_physical_radius hq)
    (tendsto_periodic_physical_coefficient hq) hleftQ hrightQ
open BoundaryClosed BoundaryTrace
theorem weldedTraceOperator_scaledTrace_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : 0 < n) (p : Shape ι) (hp : ∀ i, 0 < p.2 i) (i : ι)
    {a b θi θ : ℝ} (hwidth : b - a < 2 * Real.pi)
    (hpos : ∀ t ∈ Ioo a b, 0 < zeroRadius (n : ℝ) p t)
    (ha : zeroRadius (n : ℝ) p a = 0) (hb : zeroRadius (n : ℝ) p b = 0)
    (hθi : θi ∈ Ioo a b) (hsitei : site θi = site (p.1 i)) (hθ : θ ∈ Ioo a b)
    (hawayL : ∀ t ∈ Ico a θi, ∀ j, site (p.1 j) ≠ site t)
    (hawayR : ∀ t ∈ Ioc θi b, ∀ j, site (p.1 j) ≠ site t)
    (hnegL : ∀ t ∈ Ioo a θi, (ContourAtomMotion.phaseDeriv n p (site t)).re < 0)
    (hnegR : ∀ t ∈ Ioo θi b, (ContourAtomMotion.phaseDeriv n p (site t)).re < 0)
    (hcrit : ∀ w ∈ rightCap (n : ℝ) p a b, ContourAtomMotion.phaseDeriv n p w ≠ 0)
    (hbij : Function.Bijective (rightCapMap n hn p hp hwidth hpos))
    (hsector : closure (rightCap (n : ℝ) p a b) ⊆ sector ((a + b) / 2))
    (hpole : site (p.1 i) ∈ closure (rightCap (n : ℝ) p a b))
    (hsole : ∀ j, j ≠ i → site (p.1 j) ∉ closure (rightCap (n : ℝ) p a b))
    (hregular : ContourAtomMotion.phaseDeriv n p (boundaryPoint (n : ℝ) p θ) ≠ 0) :
    let hq : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    let L := fun t => (n : ℝ) * boundaryAngle (n : ℝ) p t
    let u := scaledTrace hq p hp
    let v := fun t => if t ∈ Icc (L a) (L b) then u t else 0
    weldedTraceOperator (n : ℝ) u v (L θ) = 1 := by
  dsimp only
  let q := (n : ℝ)
  let hq : 0 < q := Nat.cast_pos.mpr hn
  let L := fun t => q * boundaryAngle q p t
  let y := L θ
  let u := scaledTrace hq p hp
  let v := fun t => if t ∈ Icc (L a) (L b) then u t else 0
  let z := (y : ℂ) * I
  let left := fun X : ℝ => if X = 0 then u y else periodicPoisson hq p hp (z + (X : ℂ))
  let right := fun X : ℝ => if X = 0 then u y else seamLinePoisson hq p hp a b (z + (X : ℂ))
  have hJu : derivWithin left (Iio 0) 0 - derivWithin right (Ioi 0) 0 = 1 :=
    (periodic_and_linePoisson_normal_matching n hn p hp i hwidth hpos ha hb hθi hsitei hθ
      hawayL hawayR hnegL hnegR hcrit hbij hsector hpole hsole hregular).2.2
  have hy : y ∈ Ioo (L a) (L b) :=
    ⟨mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp hθ.1) hq,
      mul_lt_mul_of_pos_left (strictMono_boundaryAngle hq p hp hθ.2) hq⟩
  have hyv : v y = u y := by simp only [v, if_pos (show y ∈ Icc (L a) (L b) from ⟨hy.1.le, hy.2.le⟩)]
  have hu := continuous_scaledTrace hq p hp
  have huT := periodic_scaledTrace hq p hp
  have hv : Measurable v := Measurable.ite measurableSet_Icc hu.measurable measurable_const
  have hT : 2 * Real.pi * q ≠ 0 := (mul_pos Real.two_pi_pos hq).ne'
  obtain ⟨M, hM⟩ := (huT.isBounded_of_continuous hT hu).exists_norm_le
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_range_self y))
  have huM (t : ℝ) : ‖u t‖ ≤ M := hM _ (mem_range_self t)
  have hvM (t : ℝ) : ‖v t‖ ≤ M := by
    by_cases ht : t ∈ Icc (L a) (L b)
    · simpa only [v, if_pos ht] using huM t
    · simpa only [v, if_neg ht, norm_zero] using hMn
  obtain ⟨ε, B, hε, hB, hquad⟩ :=
    exists_local_symmetric_quadratic_scaledTrace n hn p hp hwidth hpos hθ hcrit hbij hregular
  have hiP : Integrable (fun s : ℝ => symmetricDeficit u y s / s ^ 2) :=
    integrable_line_dividedDifference (measurable_symmetricDeficit hu.measurable y) hε hB
      (by positivity : 0 ≤ 4 * M) hquad (abs_symmetricDeficit_le huM y)
  have hiR : Integrable (fun s : ℝ => symmetricDeficit v y s / s ^ 2) :=
    integrable_seam_line_trace_dividedDifference_of_quadratic hq p hp hy hε hB hquad
  change weldedTraceOperator q u v y = 1
  apply weldedTraceOperator_eq_of_deriv_match hq (left := left) (right := right)
    hu huT hv hvM (by simp only [left, if_true, u]) (by simpa only [right, if_true] using hyv.symm) _ _ hiP hiR hJu
  · intro X hX
    simp only [left, if_neg hX.ne, periodicPoisson, u, z]
  · intro X hX
    have hx : (z + (X : ℂ)).re = X := by simp [z]
    simp only [right, if_neg hX.ne', seamLinePoisson, hx, v, L, u, z]
end Krzyz.BoundaryCapMap
end Replay_BoundaryCapPhysicalOperator
noncomputable section Replay_ActualCapRadialOperator
namespace Krzyz.Proofs.ActualSourceCapChart
open Complex Set AtomMotion BoundaryClosed BoundaryTrace BoundaryCapMap
theorem Signs.welded_scaledTrace_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {p : Shape ι} {i : ι} {L R c : ℝ} (H : Signs n p i L R c)
    (hn : 0 < n) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hp : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i)) {y : ℝ} :
    let q := (n : ℝ)
    let B := fun t => q * boundaryAngle q p t
    let u := scaledTrace (Nat.cast_pos.mpr hn) p hp
    y ∈ Ioo (B L) (B R) →
      weldedTraceOperator q u (fun t => if t ∈ Icc (B L) (B R) then u t else 0) y = 1 := by
  dsimp only
  intro hy
  let q := (n : ℝ)
  let hq : 0 < q := Nat.cast_pos.mpr hn
  rw [← image_scaledBoundaryAngle_Ioo hq p hp L R] at hy
  obtain ⟨θ, hθ, rfl⟩ := hy
  obtain ⟨hPos, hL, hR⟩ := H.radii hn.ne' hp
  obtain ⟨hcrit, hregular⟩ := phase_nonzero_in_cap hn.ne' p hMax hp hSite hPos
  obtain ⟨hsector, hpole, hsole⟩ := H.closed_cap_geometry hn.ne' hp hSite
  exact weldedTraceOperator_scaledTrace_eq_one n hn p hp i H.width hPos hL hR
    ⟨H.left_lt, H.right_lt⟩ H.center hθ H.left_free H.right_free H.left_neg H.right_neg
    hcrit (H.bijective hn hMax hp hSite) hsector hpole hsole (hregular θ hθ)
end Krzyz.Proofs.ActualSourceCapChart
end Replay_ActualCapRadialOperator
