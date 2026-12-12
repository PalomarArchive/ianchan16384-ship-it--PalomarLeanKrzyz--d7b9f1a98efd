module

public import Krzyz.Extremals

/-! # Contour transport, the maximum principle and phase gaps -/

@[expose] public section

set_option maxHeartbeats 1600000

noncomputable section Replay_AtomicEuclideanChart
namespace Krzyz.AtomicEuclideanChart
open Filter Function AtomMotion AtomicLieJets
open scoped ContDiff Topology
def coordinates (ι : Type*) [Fintype ι] : Shape ι ≃L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) := by
  let e : EuclideanSpace ℝ (ι ⊕ ι) ≃L[ℝ] ((ι ⊕ ι) → ℝ) := EuclideanSpace.equiv (ι ⊕ ι) ℝ
  exact (ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι ι (fun _ => ℝ)).symm.trans e.symm
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def pushField (e : E ≃L[ℝ] F) (X : E → E) (z : F) : F := e (X (e.symm z))
theorem contDiffAt_pushField (e : E ≃L[ℝ] F) {X : E → E} {p : E}
    {n : WithTop ℕ∞} (hX : ContDiffAt ℝ n X p) :
    ContDiffAt ℝ n (pushField e X) (e p) := by
  have hX' : ContDiffAt ℝ n X (e.symm (e p)) := by
    rwa [e.symm_apply_apply]
  exact e.contDiff.contDiffAt.comp (e p) (hX'.comp (e p) e.symm.contDiff.contDiffAt)
theorem hasDerivAt_pushField (e : E ≃L[ℝ] F) {X : E → E} {α : ℝ → E} {t : ℝ}
    (h : HasDerivAt α (X (α t)) t) :
    HasDerivAt (fun s => e (α s)) (pushField e X (e (α t))) t := by
  rw [pushField, e.symm_apply_apply]
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
theorem fderiv_pullback (e : E ≃L[ℝ] F) {f : E → ℝ} {p : E}
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (f ∘ e.symm) (e p) = (fderiv ℝ f p).comp e.symm.toContinuousLinearMap := by
  have h : HasFDerivAt f (fderiv ℝ f p) (e.symm (e p)) := by
    simpa only [e.symm_apply_apply] using hf.hasFDerivAt
  exact (h.comp (e p) e.symm.toContinuousLinearMap.hasFDerivAt).fderiv
theorem along_one_pushField (e : E ≃L[ℝ] F) {X : E → E} {f : E → ℝ} {p : E}
    (hf : DifferentiableAt ℝ f p) :
    along (pushField e X) (f ∘ e.symm) 1 (e p) = along X f 1 p := by
  change fderiv ℝ (f ∘ e.symm) (e p) (e (X (e.symm (e p)))) = fderiv ℝ f p (X p)
  rw [fderiv_pullback e hf]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
theorem along_two_pushField (e : E ≃L[ℝ] F) {X : E → E} {f : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ 2 f p) (hX : DifferentiableAt ℝ X p) :
    along (pushField e X) (f ∘ e.symm) 2 (e p) = along X f 2 p := by
  have hAlg : DifferentiableAt ℝ (along X f 1) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.clm_apply hX
  have hnear : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q :=
    (hf.eventually (by simp)).mono fun _ hq => hq.differentiableAt (by simp)
  have hT : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa only [e.symm_apply_apply] using
      (e.symm.continuous.continuousAt (x := e p)).tendsto
  have hEq : along (pushField e X) (f ∘ e.symm) 1 =ᶠ[𝓝 (e p)]
      along X f 1 ∘ e.symm := by
    filter_upwards [hT.eventually hnear] with z hz
    have h := along_one_pushField (X := X) e hz
    rw [e.apply_symm_apply] at h
    exact h
  change fderiv ℝ (along (pushField e X) (f ∘ e.symm) 1) (e p) (e (X (e.symm (e p)))) =
    fderiv ℝ (along X f 1) p (X p)
  rw [hEq.fderiv_eq (𝕜 := ℝ), fderiv_pullback e hAlg]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
theorem along_one_constant_sub {X : F → F} {f : F → ℝ} {M : ℝ} {z : F} :
    along X (fun y => M - f y) 1 z = -along X f 1 z := by
  change fderiv ℝ (fun y => M - f y) z (X z) = -fderiv ℝ f z (X z)
  simp only [fderiv_const_sub, neg_apply]
theorem along_two_constant_sub {X : F → F} {f : F → ℝ} {M : ℝ} {z : F} :
    along X (fun y => M - f y) 2 z = -along X f 2 z := by
  have hEq : along X (fun y => M - f y) 1 = -along X f 1 := by
    funext y
    exact along_one_constant_sub
  change fderiv ℝ (along X (fun y => M - f y) 1) z (X z) =
    -fderiv ℝ (along X f 1) z (X z)
  rw [hEq]
  simp only [fderiv_neg, neg_apply]
theorem along_one_smul {X : F → F} {f : F → ℝ} {a : ℝ} {z : F} :
    along (fun y => a • X y) f 1 z = a * along X f 1 z := by
  change fderiv ℝ f z (a • X z) = a * fderiv ℝ f z (X z)
  simp only [map_smul, smul_eq_mul]
theorem defect_equation_pushField (e : E ≃L[ℝ] F)
    {X Y D : E → E} {A : E → ℝ} {p : E} (M : ℝ)
    (hA : ContDiffAt ℝ 2 A p) (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p)
    (hEquation : along X A 2 p + along Y A 2 p = 4 * along D A 1 p) :
    let u := fun z => M - (A ∘ e.symm) z
    along (pushField e X) u 2 (e p) + along (pushField e Y) u 2 (e p) +
      along (fun z => (-4 : ℝ) • pushField e D z) u 1 (e p) = 0 := by
  have hx := along_two_pushField (X := X) e hA hX
  have hy := along_two_pushField (X := Y) e hA hY
  have hd := along_one_pushField (X := D) e (hA.differentiableAt (by simp))
  dsimp only
  simp only [along_two_constant_sub, along_one_smul, along_one_constant_sub, hx, hy, hd]
  linarith
end Krzyz.AtomicEuclideanChart
end Replay_AtomicEuclideanChart
section Replay_BonyDistance
open Filter Metric Set
open scoped InnerProductSpace NNReal Topology
namespace Krzyz.BonyDistance
theorem mapsTo_of_nearest_orthogonal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    {a b : ℝ} {x : ℝ → E} {X : E → E} {L : ℝ≥0}
    (hcont : ContinuousOn x (Icc a b))
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt x (X (x t)) (Ici t) t)
    (hstart : x a ∈ K)
    (hL : LipschitzOnWith L X (K ∪ x '' Icc a b))
    (horth : ∀ t ∈ Ico a b, ∀ y ∈ K, infDist (x t) K = dist (x t) y →
      ⟪x t - y, X y⟫_ℝ = 0) :
    MapsTo x (Icc a b) K := by
  let D : ℝ → ℝ := fun t => infDist (x t) K ^ 2
  have hDcont : ContinuousOn D (Icc a b) :=
    ((continuous_infDist_pt K).comp_continuousOn hcont).pow 2
  have hDstart : D a ≤ 0 := by
    simp [D, infDist_zero_of_mem hstart]
  have hDslope (t : ℝ) (ht : t ∈ Ico a b) (r : ℝ)
      (hr : 2 * (L : ℝ) * D t < r) :
      ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (D z - D t) < r := by
    obtain ⟨y, hy, hnearest⟩ := hK.exists_infDist_eq_dist hne (x t)
    let u : ℝ → ℝ := fun s => ‖x s - y‖ ^ 2
    have hDu (s : ℝ) : D s ≤ u s := by
      change (infDist (x s) K) ^ 2 ≤ ‖x s - y‖ ^ 2
      rw [← dist_eq_norm]
      exact pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem hy) 2
    have hDtu : D t = u t := by
      simp only [D, u, hnearest, dist_eq_norm]
    have hu : HasDerivWithinAt u (2 * ⟪x t - y, X (x t)⟫_ℝ) (Ici t) t :=
      ((hderiv t ht).sub_const y).norm_sq
    have hxt : x t ∈ K ∪ x '' Icc a b :=
      Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
    have hyK : y ∈ K ∪ x '' Icc a b := Or.inl hy
    have hLnorm : ‖X (x t) - X y‖ ≤ (L : ℝ) * ‖x t - y‖ := by
      simpa only [dist_eq_norm] using hL.dist_le_mul (x t) hxt y hyK
    have hinner : ⟪x t - y, X (x t) - X y⟫_ℝ = ⟪x t - y, X (x t)⟫_ℝ := by
      rw [inner_sub_right, horth t ht y hy hnearest, sub_zero]
    have hubound : 2 * ⟪x t - y, X (x t)⟫_ℝ ≤ 2 * (L : ℝ) * D t :=
      calc
        2 * ⟪x t - y, X (x t)⟫_ℝ = 2 * ⟪x t - y, X (x t) - X y⟫_ℝ := by rw [hinner]
        _ ≤ 2 * (‖x t - y‖ * ‖X (x t) - X y‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)
        _ ≤ 2 * (‖x t - y‖ * ((L : ℝ) * ‖x t - y‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hLnorm (norm_nonneg _)) (by positivity)
        _ = 2 * (L : ℝ) * D t := by
          rw [hDtu]
          change _ = 2 * (L : ℝ) * ‖x t - y‖ ^ 2
          rw [pow_two]
          ac_rfl
    refine ((hu.liminf_right_slope_le (hubound.trans_lt hr)).and_eventually
      (eventually_mem_nhdsWithin (s := Ioi t))).mono ?_
    rintro z ⟨hslope, hz⟩
    have htz : t < z := hz
    have hnonneg : 0 ≤ (z - t)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr htz.le)
    have hle : (z - t)⁻¹ * (D z - D t) ≤ (z - t)⁻¹ * (u z - u t) := by
      rw [hDtu]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hDu z) _) hnonneg
    apply hle.trans_lt
    simpa only [slope_def_field, div_eq_inv_mul] using hslope
  have hbound : ∀ t ∈ Icc a b, D t ≤ gronwallBound 0 (2 * (L : ℝ)) 0 (t - a) :=
    le_gronwallBound_of_liminf_deriv_right_le hDcont hDslope hDstart (by simp)
  intro t ht
  have hzero : D t = 0 :=
    le_antisymm (by simpa only [gronwallBound_ε0_δ0] using hbound t ht) (sq_nonneg _)
  obtain ⟨y, hy, hnearest⟩ := hK.exists_infDist_eq_dist hne (x t)
  have hdist : dist (x t) y = 0 := by
    rw [← hnearest]
    exact sq_eq_zero_iff.mp hzero
  rwa [dist_eq_zero.mp hdist]
end Krzyz.BonyDistance
end Replay_BonyDistance
noncomputable section Replay_BonyBarrier
open Filter Function Metric Set
open scoped ContDiff InnerProductSpace NNReal Topology
namespace Krzyz.BonyBarrier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def along (X : E → E) (u : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ u x (X x)
def sumSquares (X Y B : E → E) (u : E → ℝ) (x : E) : ℝ :=
  along X (along X u) x + along Y (along Y u) x + along B u x
theorem deriv_deriv_nonneg_of_localMin {u : ℝ → ℝ} {t : ℝ}
    (hmin : IsLocalMin u t) (hc : ContinuousAt u t) : 0 ≤ deriv (deriv u) t := by
  by_contra! hneg
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hc
  have hlow : ∀ᶠ s in 𝓝 t, u t ≤ u s := hmin
  have hupp : ∀ᶠ s in 𝓝 t, u s ≤ u t := hmax
  have heq : u =ᶠ[𝓝 t] (fun _ => u t) := by
    filter_upwards [hlow, hupp] with s hs ht
    exact le_antisymm ht hs
  have hzero : deriv (deriv u) t = 0 := by
    simpa only [deriv_const', deriv_const] using heq.deriv.deriv_eq
  exact hneg.ne hzero
theorem contDiffAt_along_one {u : E → ℝ} {X : E → E} {p : E}
    (hu : ContDiffAt ℝ 2 u p) (hX : ContDiffAt ℝ 1 X p) :
    ContDiffAt ℝ 1 (along X u) p :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply hX
theorem difAt_along {u : E → ℝ} {X : E → E} {p : E}
    (hu : ContDiffAt ℝ 2 u p) (hX : DifferentiableAt ℝ X p) :
    DifferentiableAt ℝ (along X u) p :=
  (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.clm_apply hX
theorem along_along_nonneg_of_localMin {u : E → ℝ} {X : E → E} {p : E}
    (hmin : IsLocalMin u p) (hu : ContDiffAt ℝ 2 u p) (hX : DifferentiableAt ℝ X p) :
    0 ≤ along X (along X u) p := by
  let v := X p
  let line : ℝ → E := fun t => p + t • v
  have hline0 : line 0 = p := by simp [line]
  have hline (t : ℝ) : HasDerivAt line v t := by
    simpa only [line, zero_add, one_smul] using
      (hasDerivAt_const t p).fun_add ((hasDerivAt_id' t).smul_const v)
  have htend : Tendsto line (𝓝 0) (𝓝 p) := by
    have ht : Tendsto line (𝓝 0) (𝓝 (line 0)) := (hline 0).continuousAt
    rwa [hline0] at ht
  have huEv : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z :=
    (hu.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by simp)
  have hcomp : deriv (u ∘ line) =ᶠ[𝓝 0] (fun t => fderiv ℝ u (line t) v) := by
    filter_upwards [htend.eventually huEv] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have hmin0 : IsLocalMin u (line 0) := by rwa [hline0]
  have hminline : IsLocalMin (u ∘ line) 0 :=
    hmin0.comp_continuous (hline 0).continuousAt
  have hu0 : ContinuousAt u (line 0) := by
    rw [hline0]
    exact hu.continuousAt
  have hcline : ContinuousAt (u ∘ line) 0 := hu0.comp (hline 0).continuousAt
  have hdiag : 0 ≤ deriv (deriv (u ∘ line)) 0 :=
    deriv_deriv_nonneg_of_localMin hminline hcline
  have h2 := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have h2line : DifferentiableAt ℝ (fderiv ℝ u) (line 0) := by rwa [hline0]
  have hdiagDeriv : HasDerivAt (fun t => fderiv ℝ u (line t) v)
      ((fderiv ℝ (fderiv ℝ u) p v) v) 0 := by
    have hc := h2line.hasFDerivAt.comp_hasDerivAt 0 (hline 0)
    have hcv := hc.clm_apply (hasDerivAt_const (0 : ℝ) v)
    simpa only [hline0, Function.comp_apply, map_zero, add_zero] using hcv
  rw [hcomp.deriv_eq, hdiagDeriv.deriv] at hdiag
  have hdir := h2.hasFDerivAt.clm_apply hX.hasFDerivAt
  unfold along
  rw [hdir.fderiv, hmin.fderiv_eq_zero]
  simpa only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, zero_add,
    ContinuousLinearMap.flip_apply, v] using hdiag
theorem sumSquares_nonneg_of_localMin {u : E → ℝ} {X Y B : E → E} {p : E}
    (hmin : IsLocalMin u p) (hu : ContDiffAt ℝ 2 u p)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) :
    0 ≤ sumSquares X Y B u p := by
  have hB : along B u p = 0 := by rw [along, hmin.fderiv_eq_zero]; simp
  rw [sumSquares, hB, add_zero]
  exact add_nonneg (along_along_nonneg_of_localMin hmin hu hX)
    (along_along_nonneg_of_localMin hmin hu hY)
theorem along_sub_mul {u v : E → ℝ} {p : E} (X : E → E) (ε : ℝ)
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    along X (fun z => u z - ε * v z) p = along X u p - ε * along X v p := by
  unfold along
  rw [(hu.hasFDerivAt.fun_sub (hv.hasFDerivAt.const_mul ε)).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul]
theorem along_along_sub_mul {u v : E → ℝ} {p : E} {X : E → E} (ε : ℝ)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) (hX : DifferentiableAt ℝ X p) :
    along X (along X (fun z => u z - ε * v z)) p =
      along X (along X u) p - ε * along X (along X v) p := by
  have heq : along X (fun z => u z - ε * v z) =ᶠ[𝓝 p]
      (fun z => along X u z - ε * along X v z) := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with z huz hvz
    exact along_sub_mul X ε (huz.differentiableAt (by norm_num)) (hvz.differentiableAt (by norm_num))
  calc
    along X (along X (fun z => u z - ε * v z)) p =
        along X (fun z => along X u z - ε * along X v z) p :=
      DFunLike.congr_fun (heq.fderiv_eq (𝕜 := ℝ)) (X p)
    _ = along X (along X u) p - ε * along X (along X v) p :=
      along_sub_mul X ε (difAt_along hu hX) (difAt_along hv hX)
theorem sumSquares_sub_mul {u v : E → ℝ} {p : E} {X Y B : E → E} (ε : ℝ)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) :
    sumSquares X Y B (fun z => u z - ε * v z) p =
      sumSquares X Y B u p - ε * sumSquares X Y B v p := by
  simp only [sumSquares, along_along_sub_mul ε hu hv hX, along_along_sub_mul ε hu hv hY,
    along_sub_mul B ε (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))]
  ring
theorem le_on_compact_of_barrier {u v : E → ℝ} {X Y B : E → E} {K : Set E}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    (hcu : ContinuousOn u K) (hcv : ContinuousOn v K)
    (hu : ∀ z ∈ interior K, ContDiffAt ℝ 2 u z)
    (hv : ∀ z ∈ interior K, ContDiffAt ℝ 2 v z)
    (hX : ∀ z ∈ interior K, DifferentiableAt ℝ X z)
    (hY : ∀ z ∈ interior K, DifferentiableAt ℝ Y z)
    (hLu : ∀ z ∈ interior K, sumSquares X Y B u z ≤ 0)
    (hLv : ∀ z ∈ interior K, 0 < sumSquares X Y B v z)
    (hbound : ∀ z ∈ K, z ∉ interior K → ε * v z ≤ u z) :
    ∀ z ∈ K, ε * v z ≤ u z := by
  intro z hz
  by_contra! hbad
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn ⟨z, hz⟩
    (hcu.sub ((continuousOn_const (c := ε)).mul hcv))
  have hbadp : u p - ε * v p < 0 := lt_of_le_of_lt (hmin hz) (sub_neg.mpr hbad)
  have hpInt : p ∈ interior K := by
    by_contra hpNot
    exact (not_lt_of_ge (sub_nonneg.mpr (hbound p hp hpNot))) hbadp
  have hlocal := hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hpInt)
  have hdiff : ContDiffAt ℝ 2 (fun z => u z - ε * v z) p :=
    (hu p hpInt).sub (contDiffAt_const.mul (hv p hpInt))
  have hL := sumSquares_nonneg_of_localMin (B := B) hlocal hdiff (hX p hpInt) (hY p hpInt)
  change 0 ≤ sumSquares X Y B (fun z => u z - ε * v z) p at hL
  rw [sumSquares_sub_mul ε (hu p hpInt) (hv p hpInt) (hX p hpInt) (hY p hpInt)] at hL
  exact (not_le_of_gt (mul_pos hε (hLv p hpInt))) (le_trans (le_of_sub_nonneg hL) (hLu p hpInt))
theorem along_exp_mul_sub_const (X : E → E) {q : E → ℝ} (hq : Differentiable ℝ q)
    (scale a : ℝ) :
    along X (fun z => Real.exp (scale * q z) - a) =
      fun z => (scale * Real.exp (scale * q z)) * along X q z := by
  funext z
  have hd := ((((hq z).hasFDerivAt.const_mul scale).exp).sub_const a)
  rw [along, hd.fderiv]
  simp only [smul_apply, smul_eq_mul, along]
  ring
theorem along_along_exp_mul_sub_const {X : E → E} {q : E → ℝ} {p : E}
    (hq : ContDiff ℝ 2 q) (hX : DifferentiableAt ℝ X p) (scale a : ℝ) :
    along X (along X (fun z => Real.exp (scale * q z) - a)) p =
      (scale * Real.exp (scale * q p)) * (along X (along X q) p + scale * (along X q p) ^ 2) := by
  have hqd := hq.differentiable (by norm_num)
  rw [along_exp_mul_sub_const X hqd scale a]
  have hE := (((hqd p).hasFDerivAt.const_mul scale).exp).const_mul scale
  have hD := (difAt_along hq.contDiffAt hX).hasFDerivAt
  have hd := hE.fun_mul hD
  change fderiv ℝ (fun z => (scale * Real.exp (scale * q z)) * along X q z) p (X p) = _
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, along]
  ring
theorem sumSquares_exp_mul_sub_const {X Y B : E → E} {q : E → ℝ} {p : E}
    (hq : ContDiff ℝ 2 q) (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p)
    (scale a : ℝ) :
    sumSquares X Y B (fun z => Real.exp (scale * q z) - a) p =
      (scale * Real.exp (scale * q p)) *
        (sumSquares X Y B q p + scale * ((along X q p) ^ 2 + (along Y q p) ^ 2)) := by
  simp only [sumSquares, along_along_exp_mul_sub_const hq hX, along_along_exp_mul_sub_const hq hY,
    along_exp_mul_sub_const B (hq.differentiable (by norm_num))]
  ring
def radialPotential (c : E) (x : E) : ℝ := -‖x - c‖ ^ 2
theorem contDiff_radialPotential (c : E) : ContDiff ℝ 2 (radialPotential c) :=
  ((contDiff_id.sub (contDiff_const (c := c))).norm_sq ℝ).neg
theorem along_radialPotential (X : E → E) (c x : E) :
    along X (radialPotential c) x = -2 * ⟪x - c, X x⟫_ℝ := by
  have h := (((hasFDerivAt_id x).sub_const c).norm_sq).fun_neg
  have heq := h.fderiv
  simp only [id_eq] at heq
  unfold along radialPotential
  rw [heq]
  simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply]
  ring
theorem exists_pos_radialBarrier {X Y B : E → E} {c p : E}
    (hX : ContDiffAt ℝ 1 X p) (hY : ContDiffAt ℝ 1 Y p) (hB : ContinuousAt B p)
    (htransverse : ⟪p - c, X p⟫_ℝ ≠ 0 ∨ ⟪p - c, Y p⟫_ℝ ≠ 0) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ a : ℝ, ∀ᶠ z in 𝓝 p,
      0 < sumSquares X Y B (fun x => Real.exp (scale * radialPotential c x) - a) z := by
  let q := radialPotential c
  let s : E → ℝ := fun z => along X q z ^ 2 + along Y q z ^ 2
  have hq : ContDiff ℝ 2 q := contDiff_radialPotential c
  have hs : 0 < s p := by
    change 0 < along X (radialPotential c) p ^ 2 + along Y (radialPotential c) p ^ 2
    rw [along_radialPotential, along_radialPotential]
    rcases htransverse with htransverse | htransverse
    · exact add_pos_of_pos_of_nonneg
        (sq_pos_of_ne_zero (mul_ne_zero (by norm_num) htransverse)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (mul_ne_zero (by norm_num) htransverse))
  let scale : ℝ := (|sumSquares X Y B q p| + 1) / s p
  have hscale : 0 < scale := div_pos (by positivity) hs
  have hvalue : 0 < sumSquares X Y B q p + scale * s p := by
    dsimp [scale]
    rw [div_mul_cancel₀ _ hs.ne']
    linarith [neg_abs_le (sumSquares X Y B q p)]
  have hqAt : ContDiffAt ℝ 2 q p := hq.contDiffAt
  have hx1 := contDiffAt_along_one hqAt hX
  have hy1 := contDiffAt_along_one hqAt hY
  have hxx : ContinuousAt (along X (along X q)) p :=
    (hx1.continuousAt_fderiv (by norm_num)).clm_apply hX.continuousAt
  have hyy : ContinuousAt (along Y (along Y q)) p :=
    (hy1.continuousAt_fderiv (by norm_num)).clm_apply hY.continuousAt
  have hb : ContinuousAt (along B q) p :=
    (hqAt.continuousAt_fderiv (by norm_num)).clm_apply hB
  have hl : ContinuousAt (sumSquares X Y B q) p := (hxx.add hyy).add hb
  have hsc : ContinuousAt s p := (hx1.continuousAt.pow 2).add (hy1.continuousAt.pow 2)
  have hvaluec : ContinuousAt (fun z => sumSquares X Y B q z + scale * s z) p :=
    hl.add (continuousAt_const.mul hsc)
  have hnear : ∀ᶠ z in 𝓝 p, 0 < sumSquares X Y B q z + scale * s z :=
    continuousAt_const.eventually_lt hvaluec hvalue
  have hxNear : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ X z :=
    (hX.eventually (by simp)).mono fun _ hz => hz.differentiableAt_one
  have hyNear : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ Y z :=
    (hY.eventually (by simp)).mono fun _ hz => hz.differentiableAt_one
  refine ⟨scale, hscale, fun a => ?_⟩
  filter_upwards [hnear, hxNear, hyNear] with z hz hxd hyd
  change 0 < sumSquares X Y B (fun x => Real.exp (scale * q x) - a) z
  rw [sumSquares_exp_mul_sub_const hq hxd hyd]
  exact mul_pos (mul_pos hscale (Real.exp_pos _)) hz
theorem radial_orthogonal_of_tangentBall [ProperSpace E]
    {u : E → ℝ} {X Y B : E → E} {Ω : Set E} {c p : E} {R : ℝ}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hR : dist p c = R) (hRpos : 0 < R)
    (hmin : ∀ z ∈ Ω, 0 ≤ u z) (hzero : u p = 0)
    (hLu : ∀ z ∈ Ω, sumSquares X Y B u z ≤ 0)
    (hu : ∀ z ∈ Ω, ContDiffAt ℝ 2 u z)
    (hX : ∀ z ∈ Ω, ContDiffAt ℝ 1 X z)
    (hY : ∀ z ∈ Ω, ContDiffAt ℝ 1 Y z) (hB : ContinuousAt B p)
    (hcontact : ∀ z ∈ closedBall c R, z ∈ Ω → u z = 0 → z = p) :
    ⟪p - c, X p⟫_ℝ = 0 ∧ ⟪p - c, Y p⟫_ℝ = 0 := by
  by_contra horth
  have htransverse : ⟪p - c, X p⟫_ℝ ≠ 0 ∨ ⟪p - c, Y p⟫_ℝ ≠ 0 := by
    by_cases h : ⟪p - c, X p⟫_ℝ = 0
    · exact Or.inr (fun h' => horth ⟨h, h'⟩)
    · exact Or.inl h
  obtain ⟨scale, hscale, hpos⟩ :=
    exists_pos_radialBarrier (c := c) (hX p hp) (hY p hp) hB htransverse
  let a := Real.exp (scale * (-R ^ 2))
  let v : E → ℝ := fun x => Real.exp (scale * radialPotential c x) - a
  have hvc : ContDiff ℝ 2 v :=
    ((contDiff_const.mul (contDiff_radialPotential c)).exp).sub contDiff_const
  have hnear : ∀ᶠ z in 𝓝 p, z ∈ Ω ∧ 0 < sumSquares X Y B v z := by
    filter_upwards [hΩ.mem_nhds hp, hpos a] with z hz hz'
    exact ⟨hz, hz'⟩
  obtain ⟨ρ, hρ, hlocal⟩ := Metric.mem_nhds_iff.mp hnear
  let K := closedBall c R ∩ closedBall p (ρ / 2)
  let C := closedBall c R ∩ sphere p (ρ / 2)
  have hK : IsCompact K := (isCompact_closedBall c R).inter_right isClosed_closedBall
  have hC : IsCompact C := (isCompact_closedBall c R).inter_right isClosed_sphere
  have hKlocal {z : E} (hz : z ∈ K) : z ∈ Ω ∧ 0 < sumSquares X Y B v z :=
    hlocal (closedBall_subset_ball (half_lt_self hρ) hz.2)
  have hCK : C ⊆ K := fun _ hz => ⟨hz.1, sphere_subset_closedBall hz.2⟩
  have hcu : ContinuousOn u K := fun z hz => (hu z (hKlocal hz).1).continuousAt.continuousWithinAt
  have hpC : p ∉ C := by
    intro h
    exact (half_pos hρ).ne (by simpa only [mem_sphere, dist_self] using h.2)
  have hCpos {z : E} (hz : z ∈ C) : 0 < u z := by
    have hzΩ := (hKlocal (hCK hz)).1
    refine lt_of_le_of_ne (hmin z hzΩ) (fun h => hpC ?_)
    rwa [hcontact z hz.1 hzΩ h.symm] at hz
  have hεC : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ C, ε ≤ u z := by
    by_cases hne : C.Nonempty
    · obtain ⟨z, hz, hleast⟩ := hC.exists_isMinOn hne (hcu.mono hCK)
      exact ⟨u z, hCpos hz, fun _ hw => hleast hw⟩
    · exact ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨ε, hε, hεC⟩ := hεC
  have hvUpper (z : E) : v z ≤ 1 := by
    change Real.exp (scale * radialPotential c z) - a ≤ 1
    refine (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_one_iff.mpr ?_)
    exact mul_nonpos_of_nonneg_of_nonpos hscale.le (neg_nonpos.mpr (sq_nonneg _))
  have hbound (z : E) (hz : z ∈ K) (hzInt : z ∉ interior K) : ε * v z ≤ u z := by
    by_cases hzB : z ∈ ball c R
    · have hzP : z ∉ ball p (ρ / 2) := by
        intro hp'
        apply hzInt
        apply mem_interior_iff_mem_nhds.mpr
        filter_upwards [isOpen_ball.mem_nhds hzB, isOpen_ball.mem_nhds hp'] with w hwB hwP
        exact ⟨ball_subset_closedBall hwB, ball_subset_closedBall hwP⟩
      have hzC : z ∈ C :=
        ⟨hz.1, mem_sphere.mpr (le_antisymm hz.2 (le_of_not_gt hzP))⟩
      calc
        ε * v z ≤ ε * 1 := mul_le_mul_of_nonneg_left (hvUpper z) hε.le
        _ = ε := mul_one _
        _ ≤ u z := hεC z hzC
    · have hd : dist z c = R := le_antisymm hz.1 (le_of_not_gt hzB)
      have hv0 : v z = 0 := by
        simp only [v, a, radialPotential, ← dist_eq_norm, hd, sub_self]
      simpa only [hv0, mul_zero] using hmin z (hKlocal hz).1
  have hcomp : ∀ z ∈ K, ε * v z ≤ u z :=
    le_on_compact_of_barrier hK hε hcu hvc.continuous.continuousOn
      (fun z hz => hu z (hKlocal (interior_subset hz)).1)
      (fun _ _ => hvc.contDiffAt)
      (fun z hz => (hX z (hKlocal (interior_subset hz)).1).differentiableAt_one)
      (fun z hz => (hY z (hKlocal (interior_subset hz)).1).differentiableAt_one)
      (fun z hz => hLu z (hKlocal (interior_subset hz)).1)
      (fun _ hz => (hKlocal (interior_subset hz)).2) hbound
  let line : ℝ → E := fun t => p + t • (c - p)
  have hline0 : line 0 = p := by simp [line]
  have hline (t : ℝ) : HasDerivAt line (c - p) t := by
    simpa only [line, zero_add, one_smul] using
      (hasDerivAt_const t p).fun_add ((hasDerivAt_id' t).smul_const (c - p))
  have hlineP : ∀ᶠ t in 𝓝[>] (0 : ℝ), line t ∈ ball p (ρ / 2) := by
    have hT : Tendsto line (𝓝 0) (𝓝 p) := by
      have ht : Tendsto line (𝓝 0) (𝓝 (line 0)) := (hline 0).continuousAt
      rwa [hline0] at ht
    exact (hT.eventually (isOpen_ball.mem_nhds (mem_ball_self (half_pos hρ)))).filter_mono
      nhdsWithin_le_nhds
  have hlineK : ∀ᶠ t in 𝓝[>] (0 : ℝ), line t ∈ K := by
    filter_upwards [hlineP, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t htP ht
    refine ⟨?_, ball_subset_closedBall htP⟩
    have hadd : line t - c = (1 - t) • (p - c) := by
      calc
        line t - c = (p - c) + t • (c - p) := by dsimp only [line]; abel
        _ = (1 - t) • (p - c) := by
          rw [← neg_sub p c, smul_neg, sub_smul, one_smul]
          exact (sub_eq_add_neg _ _).symm
    rw [mem_closedBall, dist_eq_norm, hadd, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le),
      ← dist_eq_norm, hR]
    exact mul_le_of_le_one_left hRpos.le (by linarith [ht.1])
  have hLocalMin : IsLocalMin u p := by
    filter_upwards [hΩ.mem_nhds hp] with z hz
    rw [hzero]
    exact hmin z hz
  have hdU : HasDerivAt (u ∘ line) 0 0 := by
    have h := (hu p hp).differentiableAt (by norm_num) |>.hasFDerivAt
    rw [hLocalMin.fderiv_eq_zero] at h
    simpa only [zero_apply] using
      h.comp_hasDerivAt_of_eq 0 (hline 0) hline0.symm
  have hdVpos : 0 < fderiv ℝ v p (c - p) := by
    change 0 < along (fun _ => c - p) v p
    dsimp only [v]
    rw [along_exp_mul_sub_const _ ((contDiff_radialPotential c).differentiable (by norm_num))]
    apply mul_pos (mul_pos hscale (Real.exp_pos _))
    rw [along_radialPotential, ← neg_sub p c, inner_neg_right, real_inner_self_eq_norm_sq]
    have hpc : 0 < ‖p - c‖ := by rwa [← dist_eq_norm, hR]
    nlinarith [sq_pos_of_ne_zero hpc.ne']
  have hdV := ((hvc.differentiable (by norm_num)) p).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hline 0) hline0.symm
  let w : ℝ → ℝ := fun t => u (line t) - ε * v (line t)
  have hdW : HasDerivAt w (-(ε * fderiv ℝ v p (c - p))) 0 := by
    simpa only [zero_sub, Function.comp_apply] using hdU.fun_sub (hdV.const_mul ε)
  have hw0 : w 0 = 0 := by
    simp only [w, hline0, hzero, v, a, radialPotential, ← dist_eq_norm, hR, sub_self, mul_zero]
  have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope w 0 t := by
    filter_upwards [hlineK, self_mem_nhdsWithin] with t htK htPos
    simp only [slope_def_field, hw0, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hcomp _ htK)) (le_of_lt htPos)
  have hnegative : ∃ᶠ t in 𝓝[>] (0 : ℝ), slope w 0 t < 0 :=
    hdW.hasDerivWithinAt.liminf_right_slope_le (neg_lt_zero.mpr (mul_pos hε hdVpos))
  obtain ⟨_, hlt, hge⟩ := (hnegative.and_eventually hslope).exists
  exact (not_lt_of_ge hge) hlt
theorem nearest_orthogonal_of_supersolution [ProperSpace E]
    {u : E → ℝ} {X Y B : E → E} {Ω : Set E} {x y : E}
    (hΩ : IsOpen Ω) (hy : y ∈ Ω) (hzero : u y = 0)
    (hmin : ∀ z ∈ Ω, 0 ≤ u z) (hLu : ∀ z ∈ Ω, sumSquares X Y B u z ≤ 0)
    (hu : ∀ z ∈ Ω, ContDiffAt ℝ 2 u z)
    (hX : ∀ z ∈ Ω, ContDiffAt ℝ 1 X z)
    (hY : ∀ z ∈ Ω, ContDiffAt ℝ 1 Y z) (hB : ContinuousAt B y)
    (hnear : ∀ z ∈ Ω, u z = 0 → dist x y ≤ dist x z) :
    ⟪x - y, X y⟫_ℝ = 0 ∧ ⟪x - y, Y y⟫_ℝ = 0 := by
  by_cases hxy : x = y
  · simp [hxy]
  let v := (1 / 2 : ℝ) • (x - y)
  let c := y + v
  have hv_add : v + v = x - y := by
    dsimp only [v]
    rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  have hxc : x - c = v := by
    calc
      x - c = (x - y) - v := by dsimp only [c]; abel
      _ = v := by rw [← hv_add]; abel
  have hyc : y - c = -v := by dsimp only [c]; abel
  have hd : ‖x - y‖ = 2 * ‖v‖ := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    ring
  have hv_pos : 0 < ‖v‖ := by
    have hxypos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    linarith
  have hR : dist y c = ‖v‖ := by rw [dist_eq_norm, hyc, norm_neg]
  have hcontact (z : E) (hz : z ∈ closedBall c ‖v‖) (hzΩ : z ∈ Ω) (hz0 : u z = 0) :
      z = y := by
    by_contra hzy
    have hsub : (z - c) - v = z - x := by rw [← hxc]; abel
    have hadd : (z - c) + v = z - y := by dsimp only [c]; abel
    have hpara := parallelogram_law_with_norm ℝ (z - c) v
    have hnorm : ‖z - c‖ ≤ ‖v‖ := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hle := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hpos : 0 < ‖(z - c) + v‖ ^ 2 := by
      rw [hadd]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzy))
    have hfar : 2 * ‖v‖ ≤ ‖(z - c) - v‖ := by
      simpa only [dist_comm x z, dist_eq_norm, hd, hsub] using hnear z hzΩ hz0
    have hfarSq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ‖v‖) hfar 2
    nlinarith
  obtain ⟨hxorth, hyorth⟩ :=
    radial_orthogonal_of_tangentBall hΩ hy hR hv_pos hmin hzero hLu hu hX hY hB hcontact
  simp only [hyc, v, inner_neg_left, real_inner_smul_left] at hxorth hyorth
  exact ⟨by linarith, by linarith⟩
theorem mapsTo_of_supersolution [ProperSpace E]
    {u : E → ℝ} {X Y B : E → E} {Ω K : Set E}
    (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKZero : ∀ z ∈ K, u z = 0) (hΩZero : ∀ z ∈ Ω, u z = 0 → z ∈ K)
    (hmin : ∀ z ∈ Ω, 0 ≤ u z) (hLu : ∀ z ∈ Ω, sumSquares X Y B u z ≤ 0)
    (hu : ∀ z ∈ Ω, ContDiffAt ℝ 2 u z) (hX : ∀ z ∈ Ω, ContDiffAt ℝ 1 X z)
    (hY : ∀ z ∈ Ω, ContDiffAt ℝ 1 Y z) (hB : ∀ z ∈ Ω, ContinuousAt B z)
    {a b : ℝ} {x : ℝ → E} {L : ℝ≥0}
    (hcont : ContinuousOn x (Icc a b))
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt x (X (x t)) (Ici t) t)
    (hstart : x a ∈ K)
    (hL : LipschitzOnWith L X (K ∪ x '' Icc a b))
    (hnear : ∀ t ∈ Ico a b, ∀ y ∈ K, infDist (x t) K = dist (x t) y → y ∈ Ω) :
    MapsTo x (Icc a b) K := by
  refine Krzyz.BonyDistance.mapsTo_of_nearest_orthogonal hK ⟨x a, hstart⟩
    hcont hderiv hstart hL ?_
  intro t ht y hy hnearest
  have hyΩ := hnear t ht y hy hnearest
  exact (nearest_orthogonal_of_supersolution hΩ hyΩ (hKZero y hy)
    hmin hLu hu hX hY (hB y hyΩ)
    (fun z hz hz0 => hnearest ▸ infDist_le_dist_of_mem (hΩZero z hz hz0))).1
end Krzyz.BonyBarrier
end Replay_BonyBarrier
noncomputable section Replay_BonyLocalize
namespace Krzyz.BonyLocalize
open Filter Metric Set
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
theorem exists_interval_zero
    {u : E → ℝ} {X Y B : E → E} {Ω : Set E} {p : E}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hzero : u p = 0) (huc : Continuous u)
    (hmin : ∀ z ∈ Ω, 0 ≤ u z)
    (hL : ∀ z ∈ Ω, BonyBarrier.sumSquares X Y B u z ≤ 0)
    (hu : ∀ z ∈ Ω, ContDiffAt ℝ 2 u z)
    (hX : ∀ z ∈ Ω, ContDiffAt ℝ 1 X z)
    (hY : ∀ z ∈ Ω, ContDiffAt ℝ 1 Y z)
    (hB : ∀ z ∈ Ω, ContinuousAt B z)
    {α : ℝ → E} (hα : α 0 = p) {ε : ℝ} (hε : 0 < ε)
    (hODE : ∀ t ∈ Ioo (-ε) ε, HasDerivAt α (X (α t)) t) :
    ∃ δ > (0 : ℝ), ∀ t ∈ Icc 0 δ, u (α t) = 0 := by
  obtain ⟨L, S, hS, hlip⟩ := (hX p hp).exists_lipschitzOnWith
  obtain ⟨R, hR, hBall⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hΩ.mem_nhds hp) hS)
  let r := R / 4
  have hr : 0 < r := div_pos hR (by norm_num)
  have h3 : 3 * r < R := by dsimp [r]; linarith
  have hRsmall : closedBall p (3 * r) ⊆ Ω ∩ S :=
    (closedBall_subset_ball h3).trans hBall
  let Ω' := ball p (3 * r)
  let K := closedBall p (3 * r) ∩ u ⁻¹' {(0 : ℝ)}
  have hΩ' : IsOpen Ω' := isOpen_ball
  have hSub : Ω' ⊆ Ω := fun z hz => (hRsmall (ball_subset_closedBall hz)).1
  have hK : IsCompact K :=
    (isCompact_closedBall p (3 * r)).inter_right (isClosed_singleton.preimage huc)
  have hpK : p ∈ K := ⟨mem_closedBall_self (by positivity), hzero⟩
  have hKzero (z : E) (hz : z ∈ K) : u z = 0 := hz.2
  have hΩzero (z : E) (hz : z ∈ Ω') (hz0 : u z = 0) : z ∈ K :=
    ⟨ball_subset_closedBall hz, hz0⟩
  have hTime : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (neg_lt_zero.mpr hε) hε
  have hαc : ContinuousAt α 0 := (hODE 0 (mem_of_mem_nhds hTime)).continuousAt
  have hIn : ∀ᶠ t in 𝓝 (0 : ℝ), α t ∈ ball p r :=
    hαc (by rw [hα]; exact ball_mem_nhds _ hr)
  obtain ⟨η, hη, hSmall⟩ := Metric.eventually_nhds_iff_ball.mp (hIn.and hTime)
  let δ := η / 2
  have hδ : 0 < δ := div_pos hη (by norm_num)
  have hSmall' (t : ℝ) (ht : t ∈ Icc 0 δ) :
      α t ∈ ball p r ∧ t ∈ Ioo (-ε) ε := by
    apply hSmall t
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    have hlt : δ < η := by dsimp [δ]; linarith
    exact ht.2.trans_lt hlt
  have hcont : ContinuousOn α (Icc 0 δ) :=
    fun t ht => (hODE t (hSmall' t ht).2).continuousAt.continuousWithinAt
  have hderiv (t : ℝ) (ht : t ∈ Ico 0 δ) :
      HasDerivWithinAt α (X (α t)) (Ici t) t :=
    (hODE t (hSmall' t ⟨ht.1, ht.2.le⟩).2).hasDerivWithinAt
  have hLipschitz : LipschitzOnWith L X (K ∪ α '' Icc 0 δ) := by
    apply hlip.mono
    intro z hz
    rcases hz with hz | ⟨t, ht, rfl⟩
    · exact (hRsmall hz.1).2
    · have ht' : α t ∈ closedBall p (3 * r) :=
        closedBall_subset_closedBall (by linarith) (ball_subset_closedBall (hSmall' t ht).1)
      exact (hRsmall ht').2
  have hNear (t : ℝ) (ht : t ∈ Ico 0 δ) (y : E) (_hy : y ∈ K)
      (hnearest : infDist (α t) K = dist (α t) y) : y ∈ Ω' := by
    have hsmall := mem_ball.mp (hSmall' t ⟨ht.1, ht.2.le⟩).1
    have hd : dist (α t) y ≤ dist (α t) p :=
      hnearest ▸ infDist_le_dist_of_mem hpK
    have htriangle := dist_triangle y (α t) p
    rw [dist_comm y (α t)] at htriangle
    exact mem_ball.mpr (by linarith)
  have hstart : α 0 ∈ K := by rwa [hα]
  have hMap := BonyBarrier.mapsTo_of_supersolution hΩ' hK hKzero hΩzero
    (fun z hz => hmin z (hSub hz)) (fun z hz => hL z (hSub hz))
    (fun z hz => hu z (hSub hz)) (fun z hz => hX z (hSub hz))
    (fun z hz => hY z (hSub hz)) (fun z hz => hB z (hSub hz))
    hcont hderiv hstart hLipschitz hNear
  exact ⟨δ, hδ, fun t ht => hKzero (α t) (hMap ht)⟩
end Krzyz.BonyLocalize
end Replay_BonyLocalize
noncomputable section Replay_MixedContourResponse
namespace Krzyz.MixedContourResponse
open Complex Filter Metric Set
open AtomMotion ContourAtomMotion ContourReflection FourierDefectMotion
open MovingQuotientJets PhysicalCubic PhysicalCubicTransport PhysicalObjectiveJets
open PhysicalYForcing
open scoped ComplexConjugate ContDiff Topology
variable {ι σ : Type*} [Fintype ι] [Fintype σ]
def response (c : ℂ) (r : ℝ) (mark W : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C(c, r), mark z * W z / z
def annulusRegular (P : PairedPath ι σ) (t : ℝ) (i : σ) (R : ℝ) : Prop :=
  ∀ z ∈ closedBall (P.C i).center R \ ball (P.C i).center (P.C i).radius,
    z ≠ 0 ∧ (∀ j, site ((P.α t).1 j) ≠ z) ∧ phaseDeriv P.n (P.α t) z ≠ 0
theorem timeDeriv_pairedNumerator_eq (P : PairedPath ι σ) (F : ℂ → ℂ)
    (t : ℝ) (j : ℕ) (z : ℂ) :
    timeDeriv (fun s z => pairedNumerator P.n (P.α s) F z / phaseDeriv P.n (P.α s) z) t j z =
      (-I) * (F z * timeDeriv (quotient P) t j z / z) := by
  have he : (fun s => pairedNumerator P.n (P.α s) F z / phaseDeriv P.n (P.α s) z) =
      fun s => (-I) * (F z * quotient P s z * z⁻¹) := by
    funext s
    have hJ : (-I) * lowerSpatial P.n (P.α s) z =
        lowerMultiplier P.n (P.α s) z - conj (lowerMultiplier P.n (P.α s) (reflect z)) := by
      unfold lowerSpatial Yspatial sharp
      field_simp [I_ne_zero]
      ring
    unfold pairedNumerator quotient
    rw [← hJ]
    simp only [div_eq_mul_inv]
    ring
  unfold timeDeriv
  rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_mul_const_field,
    iteratedDeriv_const_mul_field, div_eq_mul_inv]
theorem differentiableAt_response_density (P : PairedPath ι σ) {t : ℝ}
    (ht : t ∈ P.T) {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z)
    (hz : z ≠ 0) (ha : ∀ j, site ((P.α t).1 j) ≠ z)
    (hd : phaseDeriv P.n (P.α t) z ≠ 0) :
    DifferentiableAt ℂ (fun w => F w * timeDeriv (quotient P) t 1 w / w) z :=
  (hF.mul ((spatial_jet_domains P ht hz ha hd).1 1).differentiableAt).div
    differentiableAt_id hz
theorem first_objective_eq_source_circle (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T) :
    deriv P.objective t =
      ∑ i, (response (P.C i).center (P.C i).radius (P.mark i) (quotient P t)).im := by
  have h := iteratedDeriv_objective_eq_contour P.G P.hn P.timeOpen ht P.smooth P.ode P.safe
    P.rpos P.rlt P.mark P.trace P.hol P.pos P.omitZero P.exterior P.reflectedExterior P.insideSources 0
  rw [zero_add, iteratedDeriv_one] at h
  change deriv (fun s => (coeff P.n (diskFunction (P.α s))).re) t = _
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [timeDeriv_pairedNumerator_eq, timeDeriv, iteratedDeriv_zero]
  unfold response
  rw [circleIntegral.integral_const_mul, mul_left_comm]
  simp [Complex.mul_re]
theorem second_objective_eq_evaluation_circle (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    (R : σ → ℝ) (hle : ∀ i, (P.C i).radius ≤ R i)
    (hann : ∀ i, annulusRegular P t i (R i))
    (hmark : ∀ i, ∀ z ∈ closedBall (P.C i).center (R i) \ ball (P.C i).center (P.C i).radius,
      DifferentiableAt ℂ (P.mark i) z) :
    iteratedDeriv 2 P.objective t =
      ∑ i, (response (P.C i).center (R i) (P.mark i) (timeDeriv (quotient P) t 1)).im := by
  change iteratedDeriv (1 + 1) (fun s => (coeff P.n (diskFunction (P.α s))).re) t = _
  rw [iteratedDeriv_objective_eq_contour P.G P.hn P.timeOpen ht P.smooth P.ode P.safe P.rpos
    P.rlt P.mark P.trace P.hol P.pos P.omitZero P.exterior P.reflectedExterior P.insideSources 1]
  apply Finset.sum_congr rfl
  intro i _
  let g : ℂ → ℂ := fun z => P.mark i z * timeDeriv (quotient P) t 1 z / z
  let A := closedBall (P.C i).center (R i) \ ball (P.C i).center (P.C i).radius
  have hgd (z : ℂ) (hz : z ∈ A) : DifferentiableAt ℂ g z := by
    obtain ⟨hz0, hza, hzd⟩ := hann i z hz
    exact differentiableAt_response_density P ht (hmark i z hz) hz0 hza hzd
  have hgc : ContinuousOn g A := fun z hz => (hgd z hz).continuousAt.continuousWithinAt
  have hcircle :
      (∮ z in C((P.C i).center, R i), g z) =
        ∮ z in C((P.C i).center, (P.C i).radius), g z := by
    apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      (P.pos i) (hle i) Set.countable_empty hgc
    intro z hz
    exact hgd z ⟨ball_subset_closedBall hz.1.1, fun hb => hz.1.2 (ball_subset_closedBall hb)⟩
  change (_ * (∮ z in C((P.C i).center, (P.C i).radius),
    timeDeriv (fun s z => pairedNumerator P.n (P.α s) (P.mark i) z /
      phaseDeriv P.n (P.α s) z) t 1 z)).re =
    ((2 * (Real.pi : ℂ) * I)⁻¹ * (∮ z in C((P.C i).center, R i), g z)).im
  rw [hcircle]
  simp_rw [timeDeriv_pairedNumerator_eq]
  change (_ * (∮ z in C((P.C i).center, (P.C i).radius), (-I) * g z)).re = _
  rw [circleIntegral.integral_const_mul, mul_left_comm]
  simp [Complex.mul_re]
theorem evalCircle_continuous_density (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    (i : σ) {R : ℝ} (hle : (P.C i).radius ≤ R) (hann : annulusRegular P t i R)
    (a : ℂ) :
    ContinuousOn (fun z => a * timeDeriv (quotient P) t 1 z / z) (sphere (P.C i).center R) := by
  intro z hz
  have hAnn : z ∈ closedBall (P.C i).center R \ ball (P.C i).center (P.C i).radius := by
    refine ⟨sphere_subset_closedBall hz, fun h => ?_⟩
    exact (not_lt_of_ge hle) ((mem_sphere.mp hz) ▸ (mem_ball.mp h))
  obtain ⟨hz0, hza, hzd⟩ := hann z hAnn
  have hd := differentiableAt_response_density P ht (differentiableAt_const a) hz0 hza hzd
  exact hd.continuousAt.continuousWithinAt
theorem second_objectives_real_pair_eq_evaluation_circle
    (P₁ Pᵢ : PairedPath ι Unit) {t₁ tᵢ : ℝ} (ht₁ : t₁ ∈ P₁.T) (htᵢ : tᵢ ∈ Pᵢ.T)
    (hC : Pᵢ.C () = P₁.C ()) (hm₁ : P₁.mark () = fun _ => 1) (hmᵢ : Pᵢ.mark () = fun _ => I)
    {R : ℝ} (hle : (P₁.C ()).radius ≤ R)
    (hann₁ : annulusRegular P₁ t₁ () R) (hannᵢ : annulusRegular Pᵢ tᵢ () R) :
    iteratedDeriv 2 P₁.objective t₁ + iteratedDeriv 2 Pᵢ.objective tᵢ =
      (response (P₁.C ()).center R (fun _ => 1)
        (fun z => timeDeriv (quotient P₁) t₁ 1 z + I * timeDeriv (quotient Pᵢ) tᵢ 1 z)).im := by
  have hleᵢ : (Pᵢ.C ()).radius ≤ R := by rwa [hC]
  have h₁ := second_objective_eq_evaluation_circle P₁ ht₁ (fun _ => R)
    (fun i => by cases i; exact hle) (fun i => by cases i; exact hann₁)
    (fun i z _ => by cases i; rw [hm₁]; exact differentiableAt_const (1 : ℂ))
  have hᵢ := second_objective_eq_evaluation_circle Pᵢ htᵢ (fun _ => R)
    (fun i => by cases i; exact hleᵢ) (fun i => by cases i; exact hannᵢ)
    (fun i z _ => by cases i; rw [hmᵢ]; exact differentiableAt_const I)
  rw [h₁, hᵢ]
  simp only [Fintype.sum_unique, hC, hm₁, hmᵢ, ← Complex.add_im]
  congr 1
  let W₁ := timeDeriv (quotient P₁) t₁ 1
  let Wᵢ := timeDeriv (quotient Pᵢ) tᵢ 1
  let c := (P₁.C ()).center
  have hR : 0 ≤ R := (P₁.pos ()).le.trans hle
  have hInt₁ : CircleIntegrable (fun z => 1 * W₁ z / z) c R :=
    (evalCircle_continuous_density P₁ ht₁ () hle hann₁ 1).circleIntegrable hR
  have hIntᵢ : CircleIntegrable (fun z => I * Wᵢ z / z) c R := by
    have h := evalCircle_continuous_density Pᵢ htᵢ () hleᵢ hannᵢ I
    rw [hC] at h
    exact h.circleIntegrable hR
  unfold response
  change _ * (∮ z in C(c, R), 1 * W₁ z / z) + _ * (∮ z in C(c, R), I * Wᵢ z / z) =
    _ * (∮ z in C(c, R), 1 * (W₁ z + I * Wᵢ z) / z)
  rw [← mul_add, ← circleIntegral.integral_add hInt₁ hIntᵢ]
  congr 1
  apply circleIntegral.integral_congr hR
  intro z _
  ring
end Krzyz.MixedContourResponse
end Replay_MixedContourResponse
noncomputable section Replay_MixedContourCancellation
namespace Krzyz.MixedContourCancellation
open Complex Filter Metric Set
open AtomMotion ContourAtomMotion ContourReflection FourierDefectMotion
open PhysicalCubic PhysicalInteriorPhase PhysicalYForcing PhysicalYFourier
open scoped ComplexConjugate Topology
variable {ι : Type*} [Fintype ι]
theorem project_const_mul (c : Contour) (a : ℂ) (f : ℂ → ℂ) (w : ℂ) :
    MeromorphicProjector.project c.center c.radius (fun z => a * f z) w =
      a * MeromorphicProjector.project c.center c.radius f w := by
  unfold MeromorphicProjector.project
  have he : (fun z => MeromorphicProjector.differentialKernel w z * (a * f z)) =
      fun z => a * (MeromorphicProjector.differentialKernel w z * f z) := by
    funext z
    ring
  rw [he, circleIntegral.integral_const_mul]
  simp only [div_eq_mul_inv]
  ring
theorem paired_const_marks (Q : ℂ → ℂ) (w : ℂ) :
    paired Q w + I * paired (fun z => I * Q z) w = 2 * sharp Q w := by
  simp only [paired, sharp, map_mul, Complex.conj_I]
  linear_combination (Q w - conj (Q (reflect w))) * Complex.I_sq
theorem contourVelocity_eq_project (P : PairedPath ι Unit) {t : ℝ} (ht : t ∈ P.T)
    {w : ℂ} (haway : w ∉ sphere (P.C ()).center (P.C ()).radius) :
    contourVelocity P.C P.G P.n (P.α t) w =
      MeromorphicProjector.project (P.C ()).center (P.C ()).radius
        (fun u => P.mark () u / phaseDeriv P.n (P.α t) u) w := by
  rw [contourVelocity_eq_integral_of_away P.G (P.safe t ht)
    (fun j z he => by cases j; exact haway (he ▸ z.property))]
  simp only [Fintype.sum_unique]
  unfold MeromorphicProjector.project
  rw [div_eq_inv_mul]
  congr 1
  apply circleIntegral.integral_congr (P.pos ()).le
  intro u hu
  change ContourAtomMotion.kernel w u * extend (P.C ()) (P.G ()) u / phaseDeriv P.n (P.α t) u =
    MeromorphicProjector.differentialKernel w u * (P.mark () u / phaseDeriv P.n (P.α t) u)
  rw [extend_apply _ _ hu, ← P.trace () ⟨u, hu⟩]
  simp only [ContourAtomMotion.kernel, MeromorphicProjector.differentialKernel,
    div_eq_mul_inv, one_mul, mul_assoc]
theorem marked_quotient_const_mul (a : ℂ) (f : ℂ → ℂ) :
    (fun z => a / f z) = fun z => a * (1 / f z) := by
  funext z
  simp [div_eq_mul_inv]
theorem paired_velocities_cancel_off_rims
    (P₁ Pᵢ : PairedPath ι Unit) {t₁ tᵢ : ℝ} (ht₁ : t₁ ∈ P₁.T) (htᵢ : tᵢ ∈ Pᵢ.T)
    (hC : Pᵢ.C () = P₁.C ()) (hN : Pᵢ.n = P₁.n) (hp : Pᵢ.α tᵢ = P₁.α t₁)
    (hm₁ : P₁.mark () = fun _ => 1) (hmᵢ : Pᵢ.mark () = fun _ => I)
    {w : ℂ} (haway : w ∉ sphere (P₁.C ()).center (P₁.C ()).radius)
    (href : reflect w ∉ sphere (P₁.C ()).center (P₁.C ()).radius) :
    let c := P₁.C ()
    let d := phaseDeriv P₁.n (P₁.α t₁)
    pairedVelocity P₁.C P₁.G P₁.n (P₁.α t₁) w +
        I * pairedVelocity Pᵢ.C Pᵢ.G Pᵢ.n (Pᵢ.α tᵢ) w =
      2 * sharp (MeromorphicProjector.project c.center c.radius (fun u => 1 / d u)) w := by
  let c := P₁.C ()
  let d := phaseDeriv P₁.n (P₁.α t₁)
  let Q := MeromorphicProjector.project c.center c.radius (fun u => 1 / d u)
  have h₁ {z : ℂ} (hz : z ∉ sphere c.center c.radius) :
      contourVelocity P₁.C P₁.G P₁.n (P₁.α t₁) z = Q z := by
    rw [contourVelocity_eq_project P₁ ht₁ hz, hm₁]
  have hᵢ {z : ℂ} (hz : z ∉ sphere c.center c.radius) :
      contourVelocity Pᵢ.C Pᵢ.G Pᵢ.n (Pᵢ.α tᵢ) z = I * Q z := by
    have hzi : z ∉ sphere (Pᵢ.C ()).center (Pᵢ.C ()).radius := by rwa [hC]
    rw [contourVelocity_eq_project Pᵢ htᵢ hzi, hmᵢ, hC, hN, hp,
      marked_quotient_const_mul, project_const_mul]
  change paired (contourVelocity P₁.C P₁.G P₁.n (P₁.α t₁)) w +
     I * paired (contourVelocity Pᵢ.C Pᵢ.G Pᵢ.n (Pᵢ.α tᵢ)) w = 2 * sharp Q w
  simpa only [paired, h₁ haway, h₁ href, hᵢ haway, hᵢ href] using paired_const_marks Q w
theorem jointProject_unit (C : Unit → Contour) (F : Unit → ℂ → ℂ) (d J : ℂ → ℂ)
    (hJ : sharp J = J) :
    jointProject C F d J =
      paired (MeromorphicProjector.project (C ()).center (C ()).radius
        (fun u => F () u / d u * J u)) := by
  funext z
  simp only [jointProject, Fintype.sum_unique, hJ, paired]
theorem joint_projects_cancel
    (P₁ Pᵢ : PairedPath ι Unit) (t₁ tᵢ : ℝ)
    (hC : Pᵢ.C () = P₁.C ()) (hN : Pᵢ.n = P₁.n) (hp : Pᵢ.α tᵢ = P₁.α t₁)
    (hm₁ : P₁.mark () = fun _ => 1) (hmᵢ : Pᵢ.mark () = fun _ => I) (w : ℂ) :
    let c := P₁.C ()
    let d := phaseDeriv P₁.n (P₁.α t₁)
    let J := lowerSpatial P₁.n (P₁.α t₁)
    jointProject P₁.C P₁.mark d J w +
        I * jointProject Pᵢ.C Pᵢ.mark (phaseDeriv Pᵢ.n (Pᵢ.α tᵢ))
          (lowerSpatial Pᵢ.n (Pᵢ.α tᵢ)) w =
      2 * sharp (MeromorphicProjector.project c.center c.radius (fun u => J u / d u)) w := by
  let c := P₁.C ()
  let d := phaseDeriv P₁.n (P₁.α t₁)
  let J := lowerSpatial P₁.n (P₁.α t₁)
  let Q := MeromorphicProjector.project c.center c.radius (fun u => J u / d u)
  have hQ₁ : (fun u => (fun _ : ℂ => (1 : ℂ)) u / d u * J u) =
      (fun u => J u / d u) := by
    funext u
    simp only [div_eq_mul_inv, one_mul, mul_comm]
  have hQᵢ : (fun u => (fun _ : ℂ => I) u / d u * J u) =
      (fun u => I * (J u / d u)) := by
    funext u
    simp only [div_eq_mul_inv]
    ring
  change jointProject P₁.C P₁.mark d J w +
      I * jointProject Pᵢ.C Pᵢ.mark (phaseDeriv Pᵢ.n (Pᵢ.α tᵢ))
        (lowerSpatial Pᵢ.n (Pᵢ.α tᵢ)) w = 2 * sharp Q w
  rw [hN, hp, jointProject_unit _ _ _ _ (sharp_lowerSpatial _ _),
    jointProject_unit _ _ _ _ (sharp_lowerSpatial _ _), hC, hm₁, hmᵢ, hQ₁, hQᵢ]
  have hproject :
      MeromorphicProjector.project c.center c.radius (fun u => I * (J u / d u)) =
        (fun z => I * Q z) := by
    funext z
    exact project_const_mul c I (fun u => J u / d u) z
  rw [hproject]
  exact paired_const_marks Q w
theorem physicalMark_eq_phase_mul_velocity_exterior (P : PairedPath ι Unit) {t : ℝ}
    (ht : t ∈ P.T) {w : ℂ} (hw : w ≠ 0) (ha : ∀ i, site ((P.α t).1 i) ≠ w)
    (haway : w ∉ closedBall (P.C ()).center (P.C ()).radius)
    (href : reflect w ∉ closedBall (P.C ()).center (P.C ()).radius) :
    physicalMark P.C P.G P.n (P.α t) w =
      phaseDeriv P.n (P.α t) w * pairedVelocity P.C P.G P.n (P.α t) w := by
  unfold physicalMark
  rw [AtomicReflectedEvolution.paired_exponentVelocity_eq P.G (P.safe t ht) hw ha
    P.mark P.trace P.hol P.pos P.omitZero (fun i => by cases i; exact haway)
    (fun i => by cases i; exact href)]
  linear_combination -(phaseDeriv P.n (P.α t) w *
    pairedVelocity P.C P.G P.n (P.α t) w) * Complex.I_sq
end Krzyz.MixedContourCancellation
end Replay_MixedContourCancellation
noncomputable section Replay_MixedOperatorQuotient
namespace Krzyz.MixedOperatorQuotient
open Complex Filter Metric Set
open AtomMotion ContourAtomMotion ContourReflection FourierDefectMotion
open MovingQuotientJets PhysicalCubic PhysicalCubicTransport PhysicalFourierMixed
open PhysicalInteriorPhase PhysicalStationaryY PhysicalYForcing PhysicalYFourier
open SpatialCoefficientSplit
open scoped ContDiff Topology
variable {ι σ : Type*} [Fintype ι] [Fintype σ]
theorem hasDerivAt_quotient_off_rims (P : PairedPath ι σ) {t : ℝ} (ht : t ∈ P.T)
    {w : ℂ} (hw : w ≠ 0) (ha : ∀ i, site ((P.α t).1 i) ≠ w)
    (haway : ∀ i, w ∉ sphere (P.C i).center (P.C i).radius)
    (href : ∀ i, reflect w ∉ sphere (P.C i).center (P.C i).radius)
    (hd : phaseDeriv P.n (P.α t) w ≠ 0) :
    let a := I * w / (P.n : ℂ)
    let d := phaseDeriv P.n (P.α t)
    let J := lowerSpatial P.n (P.α t)
    let B := physicalMark P.C P.G P.n (P.α t)
    let v := pairedVelocity P.C P.G P.n (P.α t)
    let F := jointProject P.C P.mark d J
    HasDerivAt (fun s => quotient P s w)
      (a * (deriv (fun z => -v z * J z + F z) w + quotient P t w * deriv B w) / d w) t := by
  let a := I * w / (P.n : ℂ)
  let d := phaseDeriv P.n (P.α t)
  let J := lowerSpatial P.n (P.α t)
  let B := physicalMark P.C P.G P.n (P.α t)
  let v := pairedVelocity P.C P.G P.n (P.α t)
  let F := jointProject P.C P.mark d J
  let YF := Y (fun s => lowerPart P.n (diskFunction (P.α s)))
  let flux : ℂ → ℂ := fun z => -v z * J z + F z
  have hα := P.smooth.contDiffAt (P.timeOpen.mem_nhds ht)
  have hReflect : ContinuousAt reflect w := by
    unfold reflect
    exact continuous_star.continuousAt.inv₀ (by simpa using hw)
  have hAwayNear : ∀ᶠ z in 𝓝 w, ∀ i, z ∉ sphere (P.C i).center (P.C i).radius :=
    eventually_all.mpr fun i => isClosed_sphere.isOpen_compl.mem_nhds (haway i)
  have hReflectNear : ∀ᶠ z in 𝓝 w, ∀ i, reflect z ∉ sphere (P.C i).center (P.C i).radius :=
    eventually_all.mpr fun i => hReflect (isClosed_sphere.isOpen_compl.mem_nhds (href i))
  have hY : timeDeriv YF t 1 =ᶠ[𝓝 w] fun z => flux z + scalarCorrection P t := by
    filter_upwards [eventually_ne_nhds hw, hAwayNear, hReflectNear] with z hz haway' href'
    have h := hasDerivAt_Y_paired_motion P.G P.hn P.timeOpen ht
      (contDiffOn_infty.mp P.smooth 1) P.ode (P.safe t ht) P.rpos P.rlt
      P.mark P.trace P.hol P.pos P.omitZero P.exterior P.reflectedExterior P.insideSources
      hz (fun i u he => haway' i (he ▸ u.property)) (fun i u he => href' i (he ▸ u.property))
    change HasDerivAt (fun s => YF s z) (flux z + scalarCorrection P t) t at h
    simpa only [timeDeriv, iteratedDeriv_one] using h.deriv
  have hN := angular_timeDeriv_Y P.n hα 1 hw
  have ha' : 2 * (I / (2 * (P.n : ℂ))) * w = a := by
    dsimp only [a]
    have hn : (P.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hn
    field_simp
  change (2 * (I / (2 * (P.n : ℂ))) * w) * deriv (timeDeriv YF t 1) w =
    timeDeriv (fun s => lowerSpatial P.n (P.α s)) t 1 w at hN
  rw [ha', hY.deriv_eq, deriv_add_const] at hN
  simp only [timeDeriv, iteratedDeriv_one] at hN
  have hJ : HasDerivAt (fun s => lowerSpatial P.n (P.α s) w) (a * deriv flux w) t := by
    rw [hN]
    have hO : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne_fun continuous_id continuous_const
    have hj := Yspatial_jets P.n hα hO (fun _ hz => hz)
    exact ((hj.smooth w hw).differentiableAt (by simp)).hasDerivAt
  have hSlope := slope_time_derivative P.C P.G P.n (P.ode t ht) ha
  change HasDerivAt (fun s => phaseDeriv P.n (P.α s) w) (-a * deriv B w) t at hSlope
  change HasDerivAt (fun s => quotient P s w)
    (a * (deriv flux w + quotient P t w * deriv B w) / d w) t
  have hAlg :
      a * (deriv flux w + quotient P t w * deriv B w) / d w =
        ((a * deriv flux w) * d w - J w * (-a * deriv B w)) / d w ^ 2 := by
    change a * (deriv flux w + (J w / d w) * deriv B w) / d w = _
    have hd' : d w ≠ 0 := hd
    field_simp [hd']
    ring
  rw [hAlg]
  exact hJ.fun_div hSlope hd
end Krzyz.MixedOperatorQuotient
end Replay_MixedOperatorQuotient
noncomputable section Replay_MixedContourTransport
namespace Krzyz.MixedContourTransport
open Complex Filter Metric Set
open AtomMotion ContourAtomMotion ContourReflection FourierDefectMotion
open MixedContourCancellation MixedOperatorQuotient MovingQuotientJets
open PhysicalCubic PhysicalCubicTransport PhysicalInteriorPhase PhysicalStationaryY
open PhysicalYForcing PhysicalYFourier SpatialCoefficientSplit
open scoped ComplexConjugate ContDiff Topology
variable {ι : Type*} [Fintype ι]
def flux (P : PairedPath ι Unit) (t : ℝ) (z : ℂ) : ℂ :=
  -pairedVelocity P.C P.G P.n (P.α t) z * lowerSpatial P.n (P.α t) z +
    jointProject P.C P.mark (phaseDeriv P.n (P.α t)) (lowerSpatial P.n (P.α t)) z
theorem analyticAt_timeDeriv_Y (P : PairedPath ι Unit) {t : ℝ} (ht : t ∈ P.T)
    {w : ℂ} (hw : w ≠ 0) :
    AnalyticAt ℂ (timeDeriv (Y (fun s => lowerPart P.n (diskFunction (P.α s)))) t 1) w := by
  let a (j : ℕ) (s : ℝ) := coeff j (diskFunction (P.α s))
  let L (z : ℂ) := ∑ j ∈ Finset.range P.n, deriv (a j) t * z⁻¹ ^ (P.n - j)
  let R (z : ℂ) := ∑ j ∈ Finset.range P.n, conj (deriv (a j) t) * z ^ (P.n - j)
  have hα := P.smooth.contDiffAt (P.timeOpen.mem_nhds ht)
  have ha (j : ℕ) : DifferentiableAt ℝ (a j) t :=
    ((AtomicCoefficientSmooth.contDiff_coeff_diskFunction j).contDiffAt.comp t hα).differentiableAt (by simp)
  have hjet : timeDeriv (Y (fun s => lowerPart P.n (diskFunction (P.α s)))) t 1 =
      fun z => (R z - L z) / I := by
    funext z
    have hL : HasDerivAt (fun s => ∑ j ∈ Finset.range P.n, a j s * z⁻¹ ^ (P.n - j))
        (L z) t := by
      exact HasDerivAt.fun_sum fun j _ => (ha j).hasDerivAt.mul_const _
    have hR : HasDerivAt (fun s => ∑ j ∈ Finset.range P.n, conj (a j s) * z ^ (P.n - j))
        (R z) t := by
      apply HasDerivAt.fun_sum
      intro j _
      have hc : HasDerivAt (fun s => conj (a j s)) (conj (deriv (a j) t)) t :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t (ha j).hasDerivAt
      exact hc.mul_const _
    have he :
        (fun s => Y (fun x => lowerPart P.n (diskFunction (P.α x))) s z) =
        fun s => ((∑ j ∈ Finset.range P.n, conj (a j s) * z ^ (P.n - j)) -
          (∑ j ∈ Finset.range P.n, a j s * z⁻¹ ^ (P.n - j))) / I := by
      funext s
      simp [Y, sharp, lowerPart, reflect, a]
    rw [timeDeriv, iteratedDeriv_one, he]
    exact ((hR.fun_sub hL).div_const I).deriv
  have hL : AnalyticAt ℂ L w := by
    apply Finset.analyticAt_fun_sum
    intro j _
    exact analyticAt_const.mul ((analyticAt_id.inv hw).pow _)
  have hR : AnalyticAt ℂ R w := by
    apply Finset.analyticAt_fun_sum
    intro j _
    exact analyticAt_const.mul (analyticAt_id.pow _)
  rw [hjet]
  exact (hR.sub hL).div_const
theorem differentiableAt_flux (P : PairedPath ι Unit) {t : ℝ} (ht : t ∈ P.T)
    {w : ℂ} (hw : w ≠ 0)
    (haway : w ∉ sphere (P.C ()).center (P.C ()).radius)
    (href : reflect w ∉ sphere (P.C ()).center (P.C ()).radius) :
    DifferentiableAt ℂ (flux P t) w := by
  have hReflect : ContinuousAt reflect w := by
    unfold reflect
    exact continuous_star.continuousAt.inv₀ (by simpa using hw)
  have he : (fun z => flux P t z + scalarCorrection P t) =ᶠ[𝓝 w]
      timeDeriv (Y (fun s => lowerPart P.n (diskFunction (P.α s)))) t 1 := by
    filter_upwards [eventually_ne_nhds hw, isClosed_sphere.isOpen_compl.mem_nhds haway,
      hReflect (isClosed_sphere.isOpen_compl.mem_nhds href)] with z hz hzA hzR
    have h := hasDerivAt_Y_paired_motion P.G P.hn P.timeOpen ht
      (contDiffOn_infty.mp P.smooth 1) P.ode (P.safe t ht) P.rpos P.rlt
      P.mark P.trace P.hol P.pos P.omitZero P.exterior P.reflectedExterior P.insideSources
      hz (fun i u e => by cases i; exact hzA (e ▸ u.property))
      (fun i u e => by cases i; exact hzR (e ▸ u.property))
    change HasDerivAt (fun s => Y (fun x => lowerPart P.n (diskFunction (P.α x))) s z)
      (flux P t z + scalarCorrection P t) t at h
    simpa only [timeDeriv, iteratedDeriv_one] using h.deriv.symm
  exact (differentiableAt_add_const_iff (scalarCorrection P t)).mp
    ((analyticAt_timeDeriv_Y P ht hw).differentiableAt.congr_of_eventuallyEq he)
set_option maxHeartbeats 1000000 in
theorem combined_quotient_derivative_eq_opposite
    (P₁ Pᵢ : PairedPath ι Unit) {t₁ tᵢ : ℝ} (ht₁ : t₁ ∈ P₁.T) (htᵢ : tᵢ ∈ Pᵢ.T)
    (hC : Pᵢ.C () = P₁.C ()) (hN : Pᵢ.n = P₁.n) (hp : Pᵢ.α tᵢ = P₁.α t₁)
    (hm₁ : P₁.mark () = fun _ => 1) (hmᵢ : Pᵢ.mark () = fun _ => I)
    {w : ℂ} (hw : w ≠ 0) (ha : ∀ j, site ((P₁.α t₁).1 j) ≠ w)
    (haway : w ∉ closedBall (P₁.C ()).center (P₁.C ()).radius)
    (href : reflect w ∉ closedBall (P₁.C ()).center (P₁.C ()).radius)
    (hd : phaseDeriv P₁.n (P₁.α t₁) w ≠ 0) :
    let c := P₁.C ()
    let d := phaseDeriv P₁.n (P₁.α t₁)
    let W := quotient P₁ t₁
    let v := sharp (MeromorphicProjector.project c.center c.radius (fun u => 1 / d u))
    let F := sharp (MeromorphicProjector.project c.center c.radius W)
    timeDeriv (quotient P₁) t₁ 1 w + I * timeDeriv (quotient Pᵢ) tᵢ 1 w =
      2 * (I * w / (P₁.n : ℂ)) * (-v w * deriv W w + deriv F w / d w) := by
  let c := P₁.C ()
  let d := phaseDeriv P₁.n (P₁.α t₁)
  let J := lowerSpatial P₁.n (P₁.α t₁)
  let W := quotient P₁ t₁
  let v := sharp (MeromorphicProjector.project c.center c.radius (fun u => 1 / d u))
  let F := sharp (MeromorphicProjector.project c.center c.radius W)
  let B₁ := physicalMark P₁.C P₁.G P₁.n (P₁.α t₁)
  let Bᵢ := physicalMark Pᵢ.C Pᵢ.G Pᵢ.n (Pᵢ.α tᵢ)
  let B : ℂ → ℂ := fun z => B₁ z + I * Bᵢ z
  let Φ : ℂ → ℂ := fun z => flux P₁ t₁ z + I * flux Pᵢ tᵢ z
  have hdC : ContinuousAt d w := by
    unfold d phaseDeriv
    apply AnalyticAt.continuousAt (𝕜 := ℂ)
    apply analyticAt_const.add
    refine (analyticAt_id.div_const).mul ?_
    apply Finset.analyticAt_fun_sum
    intro j _
    exact analyticAt_const.div ((analyticAt_const.sub analyticAt_id).pow 2)
      (pow_ne_zero _ (sub_ne_zero.mpr (ha j)))
  have hwC : ContinuousAt reflect w := by
    unfold reflect
    exact continuous_star.continuousAt.inv₀ (by simpa using hw)
  have hne : ∀ᶠ z in 𝓝 w, ∀ j, site ((P₁.α t₁).1 j) ≠ z :=
    eventually_all.mpr fun j => (eventually_ne_nhds (ha j).symm).mono fun _ h => h.symm
  have hbext :
      B =ᶠ[𝓝 w] (fun z => 2 * d z * v z) := by
    filter_upwards [eventually_ne_nhds hw, hne, isClosed_closedBall.isOpen_compl.mem_nhds haway,
      hwC (isClosed_closedBall.isOpen_compl.mem_nhds href)] with z hz hzA hzC hzR
    have hBi := physicalMark_eq_phase_mul_velocity_exterior Pᵢ htᵢ hz
      (by rwa [hp]) (by rwa [hC]) (by rwa [hC])
    have hB₁ := physicalMark_eq_phase_mul_velocity_exterior P₁ ht₁ hz hzA hzC hzR
    have hv := paired_velocities_cancel_off_rims P₁ Pᵢ ht₁ htᵢ hC hN hp hm₁ hmᵢ
      (fun h => hzC (sphere_subset_closedBall h)) (fun h => hzR (sphere_subset_closedBall h))
    change B₁ z + I * Bᵢ z = 2 * d z * v z
    rw [show B₁ z = _ from hB₁, show Bᵢ z = _ from hBi, hN, hp]
    change d z * _ + I * (d z * _) = _
    rw [show d z * _ + I * (d z * _) =
        d z * (pairedVelocity P₁.C P₁.G P₁.n (P₁.α t₁) z +
          I * pairedVelocity Pᵢ.C Pᵢ.G P₁.n (P₁.α t₁) z) by ring]
    rw [show pairedVelocity P₁.C P₁.G P₁.n (P₁.α t₁) z +
        I * pairedVelocity Pᵢ.C Pᵢ.G P₁.n (P₁.α t₁) z = 2 * v z by
          simpa only [hN, hp] using hv]
    ring
  have hfext : Φ =ᶠ[𝓝 w] (fun z => -(B z * W z) + 2 * F z) := by
    filter_upwards [eventually_ne_nhds hw, hdC.eventually_ne hd, hne,
      isClosed_closedBall.isOpen_compl.mem_nhds haway,
      hwC (isClosed_closedBall.isOpen_compl.mem_nhds href)] with z hz hdz hzA hzC hzR
    have hBi := physicalMark_eq_phase_mul_velocity_exterior Pᵢ htᵢ hz
      (by rwa [hp]) (by rwa [hC]) (by rwa [hC])
    have hB₁ := physicalMark_eq_phase_mul_velocity_exterior P₁ ht₁ hz hzA hzC hzR
    have hP := joint_projects_cancel P₁ Pᵢ t₁ tᵢ hC hN hp hm₁ hmᵢ z
    have hJ : d z * W z = J z := by
      change d z * (J z / d z) = J z
      field_simp [hdz]
    change flux P₁ t₁ z + I * flux Pᵢ tᵢ z = -((B₁ z + I * Bᵢ z) * W z) + 2 * F z
    rw [show B₁ z = _ from hB₁, show Bᵢ z = _ from hBi]
    unfold flux
    rw [hN, hp]
    change -_ * J z + _ + I * (-_ * J z + _) = -((d z * _ + I * (d z * _)) * W z) + _
    rw [← hJ]
    have hP' :
        jointProject P₁.C P₁.mark d J z + I * jointProject Pᵢ.C Pᵢ.mark d J z = 2 * F z := by
      rw [hN, hp] at hP
      exact hP
    linear_combination hP'
  have haᵢ : ∀ j, site ((Pᵢ.α tᵢ).1 j) ≠ w := by rwa [hp]
  have hbr₁ : w ∉ sphere c.center c.radius := fun h => haway (sphere_subset_closedBall h)
  have hrr₁ : reflect w ∉ sphere c.center c.radius := fun h => href (sphere_subset_closedBall h)
  have hbrᵢ : w ∉ sphere (Pᵢ.C ()).center (Pᵢ.C ()).radius := by rwa [hC]
  have hrrᵢ : reflect w ∉ sphere (Pᵢ.C ()).center (Pᵢ.C ()).radius := by rwa [hC]
  have hB₁ : DifferentiableAt ℂ B₁ w :=
    (MixedAtomicPhase.analytic_mark_fixed P₁.C P₁.G P₁.n (P₁.α t₁) ha).differentiableAt
  have hBᵢ : DifferentiableAt ℂ Bᵢ w :=
    (MixedAtomicPhase.analytic_mark_fixed Pᵢ.C Pᵢ.G Pᵢ.n (Pᵢ.α tᵢ) haᵢ).differentiableAt
  have hΦ₁ := differentiableAt_flux P₁ ht₁ hw hbr₁ hrr₁
  have hΦᵢ := differentiableAt_flux Pᵢ htᵢ hw hbrᵢ hrrᵢ
  have hB : DifferentiableAt ℂ B w := hB₁.add (differentiableAt_const I |>.mul hBᵢ)
  have hΦ : DifferentiableAt ℂ Φ w := hΦ₁.add (differentiableAt_const I |>.mul hΦᵢ)
  have hW : DifferentiableAt ℂ W w := by
    have h0 : timeDeriv (quotient P₁) t₁ 0 = W := timeDeriv_zero _ _
    rw [← h0]
    exact ((spatial_jet_domains P₁ ht₁ hw ha hd).1 0).differentiableAt
  have hF : DifferentiableAt ℂ F w := by
    refine ((hΦ.add (hB.mul hW)).div_const 2).congr_of_eventuallyEq ?_
    filter_upwards [hfext] with z hz
    change F z = (Φ z + B z * W z) / 2
    rw [hz]
    ring
  have hDΦ : deriv (flux P₁ t₁) w + I * deriv (flux Pᵢ tᵢ) w =
      -(deriv B w * W w + B w * deriv W w) + 2 * deriv F w := by
    calc
      _ = deriv Φ w := by
        unfold Φ
        exact (hΦ₁.hasDerivAt.fun_add (hΦᵢ.hasDerivAt.const_mul I)).deriv.symm
      _ = deriv (fun z => -(B z * W z) + 2 * F z) w := hfext.deriv_eq
      _ = _ := by
        exact (((hB.hasDerivAt.fun_mul hW.hasDerivAt).fun_neg).fun_add
          (hF.hasDerivAt.const_mul 2)).deriv
  have hDB : deriv B w = deriv B₁ w + I * deriv Bᵢ w := by
    unfold B
    exact (hB₁.hasDerivAt.fun_add (hBᵢ.hasDerivAt.const_mul I)).deriv
  have hQ := hasDerivAt_quotient_off_rims P₁ ht₁ hw ha
    (fun i => by cases i; exact hbr₁) (fun i => by cases i; exact hrr₁) hd
  have hQᵢ := hasDerivAt_quotient_off_rims Pᵢ htᵢ hw haᵢ
    (fun i => by cases i; exact hbrᵢ) (fun i => by cases i; exact hrrᵢ) (by rwa [hN, hp])
  have hWᵢ : quotient Pᵢ tᵢ = W := by
    funext z
    simp only [W, quotient, hN, hp]
  have hq₁ : timeDeriv (quotient P₁) t₁ 1 w = (I * w / (P₁.n : ℂ)) *
      (deriv (flux P₁ t₁) w + W w * deriv B₁ w) / d w := by
    rw [timeDeriv, iteratedDeriv_one]
    exact hQ.deriv
  have hqᵢ : timeDeriv (quotient Pᵢ) tᵢ 1 w = (I * w / (Pᵢ.n : ℂ)) *
      (deriv (flux Pᵢ tᵢ) w + quotient Pᵢ tᵢ w * deriv Bᵢ w) /
      phaseDeriv Pᵢ.n (Pᵢ.α tᵢ) w := by
    rw [timeDeriv, iteratedDeriv_one]
    exact hQᵢ.deriv
  change _ = 2 * (I * w / (P₁.n : ℂ)) * (-v w * deriv W w + deriv F w / d w)
  rw [hq₁, hqᵢ, hWᵢ, hN, hp]
  calc
    _ = (I * w / (P₁.n : ℂ)) * ((deriv (flux P₁ t₁) w + I * deriv (flux Pᵢ tᵢ) w) +
        W w * (deriv B₁ w + I * deriv Bᵢ w)) / d w := by ring
    _ = _ := by
      rw [hDΦ, ← hDB, hbext.eq_of_nhds]
      have hd' : d w ≠ 0 := hd
      field_simp [hd']
      ring
end Krzyz.MixedContourTransport
end Replay_MixedContourTransport
noncomputable section Replay_MixedContourDifferentiation
namespace Krzyz.MixedContourDifferentiation
open Complex Filter Metric Set
open ContourAtomMotion MixedContourCross
open scoped Topology
def constantTrace (c : Contour) : ℂ →L[ℂ] OnContour c :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const _
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl } 1
    (fun z => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg z)).2 fun _ => le_rfl)
def coordinateTrace (c : Contour) : OnContour c :=
  ⟨Subtype.val, continuous_subtype_val⟩
def denominator (c : Contour) (w : ℂ) : OnContour c :=
  constantTrace c w - coordinateTrace c
theorem kernelMap_hasDerivAt (c : Contour) {w : ℂ}
    (haway : ∀ z : sphere c.center c.radius, w ≠ (z : ℂ)) :
    HasDerivAt (kernelMap c) (kernelDerivativeMap c w) w := by
  have hunit : IsUnit (denominator c w) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun z => sub_ne_zero.mpr (haway z)
  obtain ⟨u, hu⟩ := hunit
  have hden : HasDerivAt (denominator c) (constantTrace c 1) w :=
    ((constantTrace c).hasDerivAt (x := w)).sub_const _
  have hInv := hasFDerivAt_ringInverse (𝕜 := ℂ) u
  rw [hu] at hInv
  have hh := (hInv.comp_hasDerivAt w hden).add_const
    (Ring.inverse (constantTrace c 2 * coordinateTrace c))
  have hval :
      (-ContinuousLinearMap.mulLeftRight ℂ (OnContour c) (↑u⁻¹) (↑u⁻¹)) (constantTrace c 1) =
        kernelDerivativeMap c w := by
    change _ = -(Ring.inverse (denominator c w)) ^ 2
    rw [← hu, Ring.inverse_unit]
    ext z
    change -((↑u⁻¹ : OnContour c) z * 1 * (↑u⁻¹ : OnContour c) z) =
      -(((↑u⁻¹ : OnContour c) z) ^ 2)
    ring
  rw [hval] at hh
  exact hh
theorem inverse_apply (c : Contour) (F : OnContour c) (hF : IsUnit F)
    (z : sphere c.center c.radius) : Ring.inverse F z = (F z)⁻¹ := by
  obtain ⟨u, rfl⟩ := hF
  rw [Ring.inverse_unit]
  have hm := congrArg (fun h : OnContour c => h z) u.inv_mul
  have h := (eq_div_iff ((ContinuousMap.isUnit_iff_forall_ne_zero _).mp u.isUnit z)).2 hm
  exact h.trans (one_div _)
theorem eval_kernelMap (c : Contour) (h0 : (0 : ℂ) ∉ sphere c.center c.radius)
    {w : ℂ} (haway : ∀ z : sphere c.center c.radius, w ≠ (z : ℂ))
    (u : sphere c.center c.radius) :
    kernelMap c w u = MeromorphicProjector.differentialKernel w u := by
  have hW : IsUnit (denominator c w) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun z => sub_ne_zero.mpr (haway z)
  have hZ : IsUnit (constantTrace c 2 * coordinateTrace c) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun z => by
      change 2 * (z : ℂ) ≠ 0
      exact mul_ne_zero (by norm_num) (fun h => h0 (h ▸ z.property))
  change (Ring.inverse (denominator c w) + Ring.inverse (constantTrace c 2 * coordinateTrace c)) u = _
  simp only [ContinuousMap.add_apply, inverse_apply c _ hW, inverse_apply c _ hZ]
  rfl
def integrateComplex (c : Contour) : OnContour c →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := integrate c
      map_add' := (integrate c).map_add
      map_smul' := fun a F => by
        change integrate c (a • F) = a • integrate c F
        simp only [integrate_eq_circleIntegral]
        rw [← circleIntegral.integral_smul]
        apply circleIntegral.integral_congr c.nonneg
        intro z hz
        simp only [extend_apply _ _ hz, ContinuousMap.smul_apply] }
    ‖integrate c‖ (integrate c).le_opNorm
theorem hasDerivAt_project (c : Contour) (Q : ℂ → ℂ)
    (hQ : ContinuousOn Q (sphere c.center c.radius))
    (h0 : (0 : ℂ) ∉ sphere c.center c.radius) {w : ℂ}
    (hw : w ∉ sphere c.center c.radius) :
    HasDerivAt (MeromorphicProjector.project c.center c.radius Q)
      (normalizedIntegral c (fun z => kernelDerivative w z * Q z)) w := by
  let F : OnContour c := ⟨fun z => Q z, continuousOn_iff_continuous_restrict.mp hQ⟩
  let T : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹
  have haway : ∀ z : sphere c.center c.radius, w ≠ (z : ℂ) :=
    fun z h => hw (h ▸ z.property)
  have hd : HasDerivAt (fun z => T * integrateComplex c (kernelMap c z * F))
      (T * integrateComplex c (kernelDerivativeMap c w * F)) w :=
    (((integrateComplex c).hasFDerivAt.comp_hasDerivAt w
      ((kernelMap_hasDerivAt c haway).mul_const F)).const_mul T)
  have he : MeromorphicProjector.project c.center c.radius Q =ᶠ[𝓝 w]
      (fun z => T * integrateComplex c (kernelMap c z * F)) := by
    filter_upwards [isClosed_sphere.isOpen_compl.mem_nhds hw] with z hz
    change (∮ u in C(c.center, c.radius), MeromorphicProjector.differentialKernel z u * Q u) /
        (2 * (Real.pi : ℂ) * I) = T * integrate c (kernelMap c z * F)
    rw [div_eq_inv_mul, integrate_eq_circleIntegral]
    apply congrArg (fun x => T * x)
    apply circleIntegral.integral_congr c.nonneg
    intro u hu
    change MeromorphicProjector.differentialKernel z u * Q u = extend c (kernelMap c z * F) u
    have hAway : ∀ p : sphere c.center c.radius, z ≠ (p : ℂ) := by
      intro p he
      exact hz (he.symm ▸ p.property)
    rw [extend_apply _ _ hu, ContinuousMap.mul_apply, eval_kernelMap c h0 hAway]
    rfl
  have hv : T * integrateComplex c (kernelDerivativeMap c w * F) =
      normalizedIntegral c (fun z => kernelDerivative w z * Q z) := by
    change T * integrate c (kernelDerivativeMap c w * F) =
      T * (∮ z in C(c.center, c.radius), kernelDerivative w z * Q z)
    rw [integrate_eq_circleIntegral]
    apply congrArg (fun x => T * x)
    apply circleIntegral.integral_congr c.nonneg
    intro z hz
    rw [extend_apply _ _ hz, ContinuousMap.mul_apply, kernelDerivativeMap_apply c haway]
    rfl
  rw [← hv]
  exact hd.congr_of_eventuallyEq he
theorem analyticAt_project (c : Contour) (Q : ℂ → ℂ)
    (hQ : ContinuousOn Q (sphere c.center c.radius))
    (h0 : (0 : ℂ) ∉ sphere c.center c.radius) {w : ℂ}
    (hw : w ∉ sphere c.center c.radius) :
    AnalyticAt ℂ (MeromorphicProjector.project c.center c.radius Q) w := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [isClosed_sphere.isOpen_compl.mem_nhds hw] with z hz
  exact (hasDerivAt_project c Q hQ h0 hz).differentiableAt
theorem angular_deriv_project (c : Contour) (n : ℕ) (Q : ℂ → ℂ)
    (hQ : ContinuousOn Q (sphere c.center c.radius))
    (h0 : (0 : ℂ) ∉ sphere c.center c.radius) {w : ℂ}
    (hw : w ∉ sphere c.center c.radius) :
    (I * w / (n : ℂ)) * deriv (MeromorphicProjector.project c.center c.radius Q) w =
      angularProject c n Q w := by
  rw [(hasDerivAt_project c Q hQ h0 hw).deriv]
  rfl
theorem analyticAt_angularProject (c : Contour) (n : ℕ) (Q : ℂ → ℂ)
    (hQ : ContinuousOn Q (sphere c.center c.radius))
    (h0 : (0 : ℂ) ∉ sphere c.center c.radius) {w : ℂ}
    (hw : w ∉ sphere c.center c.radius) :
    AnalyticAt ℂ (angularProject c n Q) w := by
  have he : angularProject c n Q =ᶠ[𝓝 w]
      fun z => (I * z / (n : ℂ)) * deriv (MeromorphicProjector.project c.center c.radius Q) z := by
    filter_upwards [isClosed_sphere.isOpen_compl.mem_nhds hw] with z hz
    exact (angular_deriv_project c n Q hQ h0 hz).symm
  exact (((analyticAt_const (v := I) |>.mul analyticAt_id).div_const (c := (n : ℂ))).mul
    (analyticAt_project c Q hQ h0 hw).deriv).congr he.symm
end Krzyz.MixedContourDifferentiation
end Replay_MixedContourDifferentiation
noncomputable section Replay_MixedContourDrift
namespace Krzyz.MixedContourDrift
open Complex Metric Set
open ContourAtomMotion MixedContourCross MixedContourDifferentiation
theorem normalized_transport_eq_drift_sum (c₁ c₂ : Contour) {n : ℕ} (hn : n ≠ 0)
    {d W : ℂ → ℂ}
    (hd₁ : ContinuousOn d (sphere c₁.center c₁.radius))
    (hd₂ : ContinuousOn d (sphere c₂.center c₂.radius))
    (hW₁ : ∀ z ∈ sphere c₁.center c₁.radius, AnalyticAt ℂ W z)
    (hW₂ : ContinuousOn W (sphere c₂.center c₂.radius))
    (hd₁0 : ∀ z ∈ sphere c₁.center c₁.radius, d z ≠ 0)
    (hd₂0 : ∀ z ∈ sphere c₂.center c₂.radius, d z ≠ 0)
    (h10 : (0 : ℂ) ∉ sphere c₁.center c₁.radius)
    (h20 : (0 : ℂ) ∉ sphere c₂.center c₂.radius)
    (hsep : ∀ z ∈ sphere c₁.center c₁.radius, ∀ u ∈ sphere c₂.center c₂.radius, z ≠ u) :
    let v := MeromorphicProjector.project c₂.center c₂.radius (fun u => (d u)⁻¹)
    let F := MeromorphicProjector.project c₂.center c₂.radius W
    normalizedIntegral c₁
        (fun z => (2 * (I * z / (n : ℂ)) * (-v z * deriv W z + deriv F z / d z)) / z) =
      2 * (normalizedIntegral c₁
          (fun z => angularProject c₂ n (fun u => (d u)⁻¹) z * W z / z) +
        normalizedIntegral c₂
          (fun u => angularProject c₁ n (fun z => (d z)⁻¹) u * W u / u)) := by
  let v := MeromorphicProjector.project c₂.center c₂.radius (fun u => (d u)⁻¹)
  let F := MeromorphicProjector.project c₂.center c₂.radius W
  let a : ℂ := I / (n : ℂ)
  let A (z : ℂ) := -(a * (v z * deriv W z))
  let P (z : ℂ) := angularProject c₂ n W z / (z * d z)
  have h1ne (z : ℂ) (hz : z ∈ sphere c₁.center c₁.radius) : z ≠ 0 :=
    fun h => h10 (h ▸ hz)
  have h2ne (z : ℂ) (hz : z ∈ sphere c₂.center c₂.radius) : z ≠ 0 :=
    fun h => h20 (h ▸ hz)
  have haway (z : ℂ) (hz : z ∈ sphere c₁.center c₁.radius) : z ∉ sphere c₂.center c₂.radius :=
    fun hz' => hsep z hz z hz' rfl
  have hfa (z : ℂ) (hz : z ∈ sphere c₁.center c₁.radius) : AnalyticAt ℂ F z :=
    analyticAt_project c₂ W hW₂ h20 (haway z hz)
  have hva (z : ℂ) (hz : z ∈ sphere c₁.center c₁.radius) : AnalyticAt ℂ v z :=
    analyticAt_project c₂ (fun u => (d u)⁻¹) (hd₂.inv₀ hd₂0) h20 (haway z hz)
  have hAd : ContinuousOn A (sphere c₁.center c₁.radius) := fun z hz =>
    (analyticAt_const.mul ((hva z hz).mul (hW₁ z hz).deriv)).neg.continuousAt.continuousWithinAt
  have hPfield (z : ℂ) (hz : z ∈ sphere c₁.center c₁.radius) :
      P z = a * deriv F z / d z := by
    change angularProject c₂ n W z / (z * d z) = _
    rw [← angular_deriv_project c₂ n W hW₂ h20 (haway z hz)]
    dsimp only [a, F]
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp [h1ne z hz, hd₁0 z hz, hn']
  have hC : ContinuousOn P (sphere c₁.center c₁.radius) := by
    have hf' : ContinuousOn (deriv F) (sphere c₁.center c₁.radius) :=
      fun z hz => (hfa z hz).deriv.continuousAt.continuousWithinAt
    exact ((continuousOn_const.mul hf').div hd₁ hd₁0).congr hPfield
  have hp (z : ℂ) (hz : z ∈ sphere c₁.center c₁.radius) :
      (2 * (I * z / (n : ℂ)) * (-v z * deriv W z + deriv F z / d z)) / z =
        2 * (A z + P z) := by
    rw [hPfield z hz]
    dsimp only [a, A]
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp [h1ne z hz, hd₁0 z hz, hn']
  have hsum :
      (∮ z in C(c₁.center, c₁.radius), A z + P z) =
        (∮ z in C(c₁.center, c₁.radius), A z) + ∮ z in C(c₁.center, c₁.radius), P z :=
    circleIntegral.integral_add (hAd.circleIntegrable c₁.nonneg) (hC.circleIntegrable c₁.nonneg)
  have hadv :
      (∮ z in C(c₁.center, c₁.radius), A z) =
        (∮ z in C(c₁.center, c₁.radius), angularProject c₂ n (fun u => (d u)⁻¹) z * W z / z) := calc
    _ = (-a) * (∮ z in C(c₁.center, c₁.radius), v z * deriv W z) := by
      rw [← circleIntegral.integral_const_mul]
      apply circleIntegral.integral_congr c₁.nonneg
      intro z _
      unfold A
      ring
    _ = a * (∮ z in C(c₁.center, c₁.radius), deriv v z * W z) := by
      rw [circleIntegral_mul_deriv_eq_neg_deriv_mul c₁ hva hW₁]
      ring
    _ = _ := by
      rw [← circleIntegral.integral_const_mul]
      apply circleIntegral.integral_congr c₁.nonneg
      intro z hz
      change a * (deriv v z * W z) = angularProject c₂ n (fun u => (d u)⁻¹) z * W z / z
      rw [← angular_deriv_project c₂ n (fun u => (d u)⁻¹) (hd₂.inv₀ hd₂0) h20 (haway z hz)]
      dsimp only [a, v]
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp [h1ne z hz, hn']
  have hfub := normalized_cross_eq_drift c₁ c₂ hn hd₁ hW₂ hd₁0 h1ne h2ne hsep
  change normalizedIntegral c₁ _ = _
  unfold normalizedIntegral at hfub ⊢
  rw [circleIntegral.integral_congr c₁.nonneg hp, circleIntegral.integral_const_mul, hsum, hadv]
  rw [← hfub]
  ring
end Krzyz.MixedContourDrift
end Replay_MixedContourDrift
noncomputable section Replay_MixedContourAnnuli
namespace Krzyz.MixedContourAnnuli
open Complex Metric Set
open ContourAtomMotion MixedContourCross
theorem normalizedIntegral_congr (c : Contour) {F G : ℂ → ℂ}
    (h : EqOn F G (sphere c.center c.radius)) :
    normalizedIntegral c F = normalizedIntegral c G := by
  unfold normalizedIntegral
  exact congrArg (_ * ·) (circleIntegral.integral_congr c.nonneg h)
theorem normalizedIntegral_eq_of_annulus (c₁ c₂ : Contour) (hcenters : c₂.center = c₁.center)
    (hr : 0 < c₁.radius) (hle : c₁.radius ≤ c₂.radius) {F : ℂ → ℂ}
    (hF : ∀ z ∈ closedBall c₁.center c₂.radius \ ball c₁.center c₁.radius,
      DifferentiableAt ℂ F z) :
    normalizedIntegral c₂ F = normalizedIntegral c₁ F := by
  unfold normalizedIntegral
  rw [hcenters]
  congr 1
  have hc : ContinuousOn F (closedBall c₁.center c₂.radius \ ball c₁.center c₁.radius) :=
    fun z hz => (hF z hz).continuousAt.continuousWithinAt
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hr hle Set.countable_empty hc
  intro z hz
  exact hF z ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩
theorem angularProject_eq_of_annulus (c₁ c₂ : Contour) (hcenters : c₂.center = c₁.center)
    (hr : 0 < c₁.radius) (hle : c₁.radius ≤ c₂.radius) (n : ℕ) {F : ℂ → ℂ}
    (hF : ∀ z ∈ closedBall c₁.center c₂.radius \ ball c₁.center c₁.radius,
      DifferentiableAt ℂ F z)
    {w : ℂ} (hw : w ∉ closedBall c₁.center c₂.radius) :
    angularProject c₂ n F w = angularProject c₁ n F w := by
  unfold angularProject
  congr 1
  apply normalizedIntegral_eq_of_annulus c₁ c₂ hcenters hr hle
  intro z hz
  have hne : w - z ≠ 0 := sub_ne_zero.mpr (fun h => hw (h.symm ▸ hz.1))
  have hk : DifferentiableAt ℂ (fun u => kernelDerivative w u) z := by
    unfold kernelDerivative
    exact (((differentiableAt_const w |>.sub differentiableAt_id).inv hne).pow 2).neg
  exact hk.mul (hF z hz)
end Krzyz.MixedContourAnnuli
end Replay_MixedContourAnnuli
noncomputable section Replay_MixedContourOperator
namespace Krzyz.MixedContourOperator
open Complex Filter Metric Set
open AtomMotion ContourAtomMotion ContourReflection MovingQuotientJets PhysicalCubic PhysicalCubicTransport
open AtomicReflectedEvolution FourierDefectMotion PhysicalYForcing PhysicalObjectiveJets
open MixedContourCross MixedContourAnnuli MixedContourDifferentiation
open MixedContourDrift MixedContourReflection MixedContourTransport
open scoped ComplexConjugate Topology
variable {ι : Type*} [Fintype ι]
def frozenOppositeMark (P : PairedPath ι Unit) (t : ℝ) : ℂ → ℂ :=
  fun z => (I * z / (P.n : ℂ)) * deriv
    (sharp (MeromorphicProjector.project (P.C ()).center (P.C ()).radius
      (fun u => 1 / phaseDeriv P.n (P.α t) u))) z
def Geometry (P : PairedPath ι Unit) (t : ℝ)
    (hc : (P.C ()).radius < ‖(P.C ()).center‖) (R : ℝ) : Prop :=
      let c := P.C ()
      let cOpp := reflectedContour c hc
      let d := phaseDeriv P.n (P.α t)
      let W := quotient P t
      let F := fun u => (d u)⁻¹
      let vOpp := MeromorphicProjector.project cOpp.center cOpp.radius F
      let QOpp := MeromorphicProjector.project cOpp.center cOpp.radius W
      let D := closedBall c.center R \ ball c.center c.radius
      (∀ z ∈ D, AnalyticAt ℂ W z ∧ DifferentiableAt ℂ d z) ∧
      (∀ z ∈ D, z ∉ sphere cOpp.center cOpp.radius) ∧
      (∀ u ∈ sphere cOpp.center cOpp.radius, u ∉ closedBall c.center R) ∧
      ContinuousOn d (sphere cOpp.center cOpp.radius) ∧
      ContinuousOn W (sphere cOpp.center cOpp.radius) ∧
      (∀ u ∈ sphere cOpp.center cOpp.radius, d u ≠ 0) ∧
      (∀ z ∈ sphere c.center R,
        vOpp z = sharp (MeromorphicProjector.project c.center c.radius F) z ∧
        deriv QOpp z = deriv (sharp (MeromorphicProjector.project c.center c.radius W)) z) ∧
      EqOn (angularProject cOpp P.n F) (frozenOppositeMark P t)
        (sphere c.center c.radius) ∧
      AnalyticOnNhd ℂ (frozenOppositeMark P t) (closedBall c.center c.radius) ∧
      normalizedIntegral cOpp (fun u => angularProject c P.n F u * W u / u) =
        -conj (normalizedIntegral c (fun z => frozenOppositeMark P t z * W z / z))
set_option maxHeartbeats 1000000 in
theorem geometry_of_separated (P : PairedPath ι Unit) {t : ℝ} (ht : t ∈ P.T)
    (hc : (P.C ()).radius < ‖(P.C ()).center‖) {R : ℝ}
    (hle : (P.C ()).radius ≤ R)
    (hann : MixedContourResponse.annulusRegular P t () R)
    (hsep : Disjoint (closedBall (P.C ()).center R)
      (closedBall (reflectedContour (P.C ()) hc).center (reflectedContour (P.C ()) hc).radius))
    (S : Finset ℂ) (m : ℂ → ℕ)
    (hS : ∀ z ∈ S, z ∈ ball (P.C ()).center (P.C ()).radius)
    (hd : AnalyticOnNhd ℂ (phaseDeriv P.n (P.α t))
      (closedBall (P.C ()).center (P.C ()).radius))
    (hm : ∀ z ∈ S, analyticOrderAt (phaseDeriv P.n (P.α t)) z = m z)
    (hmpos : ∀ z ∈ S, 0 < m z)
    (hds : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius, z ∉ S →
      phaseDeriv P.n (P.α t) z ≠ 0) :
    Geometry P t hc R := by
  let c := P.C ()
  let cOpp := reflectedContour c hc
  let d := phaseDeriv P.n (P.α t)
  let J := lowerSpatial P.n (P.α t)
  let W := quotient P t
  let F : ℂ → ℂ := fun z => (d z)⁻¹
  let v := MeromorphicProjector.project c.center c.radius F
  let vOpp := MeromorphicProjector.project cOpp.center cOpp.radius F
  let Q := MeromorphicProjector.project c.center c.radius W
  let QOpp := MeromorphicProjector.project cOpp.center cOpp.radius W
  let L := frozenOppositeMark P t
  let K := angularProject c P.n F
  have hF : (fun u => 1 / d u) = F := funext fun u => one_div (d u)
  have hLDefinition : L = fun z => (I * z / (P.n : ℂ)) * deriv (sharp v) z :=
    congrArg (fun H : ℂ → ℂ => fun z => (I * z / (P.n : ℂ)) *
      deriv (sharp (MeromorphicProjector.project c.center c.radius H)) z) hF
  have hc0 : (0 : ℂ) ∉ sphere c.center c.radius :=
    fun hz => P.omitZero () (sphere_subset_closedBall hz)
  have hcOpp0 : (0 : ℂ) ∉ sphere cOpp.center cOpp.radius :=
    fun hz => reflectedContour_omit_zero c hc (sphere_subset_closedBall hz)
  have hsmall (z : ℂ) (hz : z ∈ closedBall c.center c.radius) : z ∈ closedBall c.center R :=
    closedBall_subset_closedBall hle hz
  have hopen (z : ℂ) (hz : z ∈ closedBall c.center R) :
      z ∉ closedBall cOpp.center cOpp.radius :=
    fun hu => Set.disjoint_left.mp hsep hz hu
  have hAnn (z : ℂ) (hz : z ∈ sphere c.center c.radius) :
      z ∈ closedBall c.center R \ ball c.center c.radius :=
    ⟨hsmall z (sphere_subset_closedBall hz), fun hb =>
      (ne_of_lt (mem_ball.mp hb)) (mem_sphere.mp hz)⟩
  have hDa {z : ℂ} (ha : ∀ i, site ((P.α t).1 i) ≠ z) : AnalyticAt ℂ d z := by
    unfold d phaseDeriv
    apply analyticAt_const.add
    refine (analyticAt_id.div_const (c := (P.n : ℂ))).mul ?_
    apply Finset.analyticAt_fun_sum
    intro i _
    exact analyticAt_const.div ((analyticAt_const.sub analyticAt_id).pow 2)
      (pow_ne_zero _ (sub_ne_zero.mpr (ha i)))
  have hJ : AnalyticOnNhd ℂ J (closedBall c.center c.radius) := by
    intro z hz
    have hz0 : z ≠ 0 := fun e => P.omitZero () (e ▸ hz)
    have hEq : J = fun u => ((∑ l ∈ Finset.range P.n,
        conj (mode P.n (P.α t) l) * u ^ (P.n - l)) -
        (∑ l ∈ Finset.range P.n, mode P.n (P.α t) l * u⁻¹ ^ (P.n - l))) / I := by
      funext u
      change (conj (lowerMultiplier P.n (P.α t) (reflect u)) -
        lowerMultiplier P.n (P.α t) u) / I = _
      rw [reflected_eq_sum, lower_eq_sum]
    rw [hEq]
    apply AnalyticAt.div_const
    apply AnalyticAt.sub
    · apply Finset.analyticAt_fun_sum
      intro l _
      exact analyticAt_const.mul (analyticAt_id.pow _)
    · apply Finset.analyticAt_fun_sum
      intro l _
      exact analyticAt_const.mul ((analyticAt_id.inv hz0).pow _)
  have hWa {z : ℂ} (h0 : z ≠ 0) (ha : ∀ i, site ((P.α t).1 i) ≠ z)
      (hn : d z ≠ 0) : AnalyticAt ℂ W z := by
    have he : timeDeriv (quotient P) t 0 = W := timeDeriv_zero _ _
    rw [← he]
    exact (spatial_jet_domains P ht h0 ha hn).1 0
  have hdc : ContinuousOn d (sphere c.center c.radius) :=
    fun z hz => (hd z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  have hdn (z : ℂ) (hz : z ∈ sphere c.center c.radius) : d z ≠ 0 :=
    (hann z (hAnn z hz)).2.2
  have hback (u : ℂ) (hu : u ∈ sphere cOpp.center cOpp.radius) :
      reflect u ∈ sphere c.center c.radius := by
    have hu0 : u ≠ 0 := fun e => hcOpp0 (e ▸ hu)
    have hle' := (ReflectedProjector.reflect_mem_closedBall_iff c.nonneg hc hu0).mpr
      (sphere_subset_closedBall hu)
    apply mem_sphere.mpr (le_antisymm (mem_closedBall.mp hle') ?_)
    by_contra! hlt'
    have hlt'' := (ReflectedProjector.reflect_mem_ball_iff c.nonneg hc hu0).mp
      (mem_ball.mpr hlt')
    exact (ne_of_lt (mem_ball.mp hlt'')) (mem_sphere.mp hu)
  have hatom (u : ℂ) (hu : u ∈ sphere cOpp.center cOpp.radius) :
      ∀ i, site ((P.α t).1 i) ≠ u := by
    intro i he
    exact (hann (reflect u) (hAnn (reflect u) (hback u hu))).2.1 i
      (by simpa only [reflect_site] using congrArg reflect he)
  have hdsharp (u : ℂ) (hu : u ∈ sphere cOpp.center cOpp.radius) : sharp d u = d u := by
    have hu0 : u ≠ 0 := fun e => hcOpp0 (e ▸ hu)
    exact (congrArg conj (phaseDeriv_reflect P.n (P.α t) hu0 (hatom u hu))).trans
      (Complex.conj_conj _)
  have hdnOpp (u : ℂ) (hu : u ∈ sphere cOpp.center cOpp.radius) : d u ≠ 0 := by
    rw [← hdsharp u hu]
    simp only [sharp, map_ne_zero]
    exact hdn _ (hback u hu)
  have hWsharp : EqOn (sharp W) W (sphere cOpp.center cOpp.radius) := by
    intro u hu
    change sharp (fun z => J z / d z) u = J u / d u
    have h := congrFun (sharp_lowerSpatial P.n (P.α t)) u
    change sharp J u = J u at h
    simp only [sharp, map_div₀]
    change sharp J u / sharp d u = J u / d u
    rw [h, hdsharp u hu]
  have hFsharp : EqOn (sharp F) F (sphere cOpp.center cOpp.radius) := by
    intro u hu
    change conj ((d (reflect u))⁻¹) = (d u)⁻¹
    rw [map_inv₀, ← show sharp d u = conj (d (reflect u)) from rfl, hdsharp u hu]
  have hdcOpp : ContinuousOn d (sphere cOpp.center cOpp.radius) :=
    fun u hu => (hDa (hatom u hu)).continuousAt.continuousWithinAt
  have hWcOpp : ContinuousOn W (sphere cOpp.center cOpp.radius) := fun u hu =>
    (hWa (fun e => hcOpp0 (e ▸ hu)) (hatom u hu) (hdnOpp u hu)).continuousAt.continuousWithinAt
  have hvref {z : ℂ} (hz : z ∉ closedBall cOpp.center cOpp.radius) (hz0 : z ≠ 0) :
      vOpp z = sharp v z := by
    unfold vOpp
    rw [← project_eq_of_eqOn cOpp z hFsharp]
    have hRef := ReflectedProjector.project_sharp_quotient_reflectedBall (G := fun _ => 1)
      (d := d) (P.pos ()) hc S m hS (fun _ _ => analyticAt_const) hd hm hmpos hds hz hz0
    change MeromorphicProjector.project cOpp.center cOpp.radius (sharp (fun u => 1 / d u)) z =
      sharp (MeromorphicProjector.project c.center c.radius (fun u => 1 / d u)) z at hRef
    rw [hF] at hRef
    exact hRef
  have hQref {z : ℂ} (hz : z ∉ closedBall cOpp.center cOpp.radius) (hz0 : z ≠ 0) :
      QOpp z = sharp Q z := by
    unfold QOpp
    rw [← project_eq_of_eqOn cOpp z hWsharp]
    exact ReflectedProjector.project_sharp_quotient_reflectedBall (G := J) (d := d)
      (P.pos ()) hc S m hS hJ hd hm hmpos hds hz hz0
  have hEv {z : ℂ} {A B : ℂ → ℂ}
      (h : ∀ u ∉ closedBall cOpp.center cOpp.radius, u ≠ 0 → A u = B u)
      (hz : z ∉ closedBall cOpp.center cOpp.radius) (hz0 : z ≠ 0) :
      deriv A z = deriv B z := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz, eventually_ne_nhds hz0]
      with u hu hu0
    exact h u hu hu0
  have hL (z : ℂ) (hz : z ∈ closedBall c.center c.radius) :
      angularProject cOpp P.n F z = L z := by
    have he := hopen z (hsmall z hz)
    rw [← angular_deriv_project cOpp P.n F (hdcOpp.inv₀ hdnOpp) hcOpp0
      (fun hu => he (sphere_subset_closedBall hu))]
    have hzr : z ≠ 0 := fun e => P.omitZero () (e ▸ hz)
    have hvd := hEv (fun u hu hu0 => hvref hu hu0) he hzr
    change (I * z / (P.n : ℂ)) * deriv vOpp z = _
    rw [hvd, hLDefinition]
  have hLanalytic : AnalyticOnNhd ℂ L (closedBall c.center c.radius) := by
    intro z hz
    have he := hopen z (hsmall z hz)
    have hzr : z ≠ 0 := fun e => P.omitZero () (e ▸ hz)
    have hv : vOpp =ᶠ[𝓝 z] sharp v := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds he, eventually_ne_nhds hzr]
        with u hu hu0
      exact hvref hu hu0
    have hA := (analyticAt_project cOpp F (hdcOpp.inv₀ hdnOpp) hcOpp0
      (fun h => he (sphere_subset_closedBall h))).congr hv
    rw [hLDefinition]
    exact ((analyticAt_const (v := I) |>.mul analyticAt_id).div_const (c := (P.n : ℂ))).mul hA.deriv
  have hResponse := normalized_response_sharp_of_quotient c (P.pos ()) hc
    (G := fun z => L z * J z) (d := d) S m hS
    (fun z hz => (hLanalytic z hz).mul (hJ z hz)) hd hm hmpos hds
  have hleft : EqOn (fun u => sharp (fun z => L z * J z / d z) u / u)
      (fun u => K u * W u / u) (sphere cOpp.center cOpp.radius) := by
    intro u hu
    have hu0 : u ≠ 0 := fun e => hcOpp0 (e ▸ hu)
    have huout : u ∉ sphere c.center c.radius := fun h =>
      hopen u (hsmall u (sphere_subset_closedBall h)) (sphere_subset_closedBall hu)
    have hK : (I * u / (P.n : ℂ)) * deriv v u = K u :=
      angular_deriv_project c P.n F (hdc.inv₀ hdn) hc0 huout
    have hvd := (hasDerivAt_project c F (hdc.inv₀ hdn) hc0 huout).differentiableAt
    have hur0 : reflect u ≠ 0 := by simp [reflect, hu0]
    have hKsharp := angular_deriv_sharp (Q := v) P.hn hur0
      (by simpa only [reflect_reflect] using hvd)
    change (I * reflect u / (P.n : ℂ)) * deriv (sharp v) (reflect u) =
      sharp (fun z => (I * z / (P.n : ℂ)) * deriv v z) (reflect u) at hKsharp
    have hLrev : sharp L u = K u := by
      change conj (L (reflect u)) = K u
      rw [hLDefinition, ← hK]
      simpa only [sharp, reflect_reflect, Complex.conj_conj]
        using congrArg conj hKsharp
    have hJrev := congrFun (sharp_lowerSpatial P.n (P.α t)) u
    change sharp J u = J u at hJrev
    simp only [sharp, map_div₀, map_mul]
    change (sharp L u * sharp J u / sharp d u) / u = _
    rw [hLrev, hJrev, hdsharp u hu]
    change (K u * J u / d u) / u = (K u * (J u / d u)) / u
    ring
  change normalizedIntegral cOpp (fun u => sharp (fun z => L z * J z / d z) u / u) =
    -conj (normalizedIntegral c (fun z => (L z * J z / d z) / z)) at hResponse
  rw [normalizedIntegral_congr cOpp hleft] at hResponse
  unfold Geometry
  refine ⟨?_, ?_, ?_, hdcOpp, hWcOpp, hdnOpp, ?_, ?_, hLanalytic, ?_⟩
  · intro z hz
    obtain ⟨hz0, hza, hzd⟩ := hann z hz
    exact ⟨hWa hz0 hza hzd, (hDa hza).differentiableAt⟩
  · exact fun z hz hu => hopen z hz.1 (sphere_subset_closedBall hu)
  · exact fun u hu hz => hopen u hz (sphere_subset_closedBall hu)
  · intro z hz
    have hzout := hopen z (sphere_subset_closedBall hz)
    have hzA : z ∈ closedBall c.center R \ ball c.center c.radius :=
      ⟨sphere_subset_closedBall hz, fun h => (not_lt_of_ge hle) ((mem_sphere.mp hz) ▸ (mem_ball.mp h))⟩
    have hz0 := (hann z hzA).1
    exact ⟨hvref hzout hz0, hEv (fun u hu hu0 => hQref hu hu0) hzout hz0⟩
  · exact fun z hz => hL z (sphere_subset_closedBall hz)
  · have hRight : (fun z => L z * W z / z) = fun z => (L z * J z / d z) / z := by
      funext z
      change (L z * (J z / d z)) / z = (L z * J z / d z) / z
      ring
    change normalizedIntegral cOpp (fun u => K u * W u / u) =
      -conj (normalizedIntegral c (fun z => L z * W z / z))
    rw [hRight]
    exact hResponse
set_option maxHeartbeats 1000000 in
theorem second_pair_eq_four_first
    (P₁ Pᵢ P₀ : PairedPath ι Unit) {t₁ tᵢ t₀ : ℝ}
    (ht₁ : t₁ ∈ P₁.T) (htᵢ : tᵢ ∈ Pᵢ.T) (ht₀ : t₀ ∈ P₀.T)
    (hC : Pᵢ.C () = P₁.C ()) (hN : Pᵢ.n = P₁.n) (hp : Pᵢ.α tᵢ = P₁.α t₁)
    (hC₀ : P₀.C () = P₁.C ()) (hN₀ : P₀.n = P₁.n) (hp₀ : P₀.α t₀ = P₁.α t₁)
    (hm₁ : P₁.mark () = fun _ => 1) (hmᵢ : Pᵢ.mark () = fun _ => I)
    (hm₀ : P₀.mark () = frozenOppositeMark P₁ t₁)
    (hc : (P₁.C ()).radius < ‖(P₁.C ()).center‖) {R : ℝ}
    (hlt : (P₁.C ()).radius < R)
    (hann₁ : MixedContourResponse.annulusRegular P₁ t₁ () R)
    (hannᵢ : MixedContourResponse.annulusRegular Pᵢ tᵢ () R)
    (href : ∀ z ∈ sphere (P₁.C ()).center R,
      reflect z ∉ closedBall (P₁.C ()).center (P₁.C ()).radius)
    (hgeom : Geometry P₁ t₁ hc R) :
    iteratedDeriv 2 P₁.objective t₁ + iteratedDeriv 2 Pᵢ.objective tᵢ =
      4 * deriv P₀.objective t₀ := by
  let c := P₁.C ()
  let cOpp := reflectedContour c hc
  let c₁ : Contour := ⟨c.center, R, c.nonneg.trans hlt.le⟩
  let d := phaseDeriv P₁.n (P₁.α t₁)
  let W := quotient P₁ t₁
  let F : ℂ → ℂ := fun u => (d u)⁻¹
  let L : ℂ → ℂ := frozenOppositeMark P₁ t₁
  let vOpp := MeromorphicProjector.project cOpp.center cOpp.radius F
  let QOpp := MeromorphicProjector.project cOpp.center cOpp.radius W
  let U : ℂ → ℂ := fun z => 2 * (I * z / (P₁.n : ℂ)) * (-vOpp z * deriv W z + deriv QOpp z / d z)
  unfold Geometry at hgeom
  obtain ⟨hreg, hsepAnn, hsepClosed, hdOpp, hWOpp, hdnOpp, hProj, hmark, _, hReflection⟩ := hgeom
  have hAnn (a : Contour) (hcenter : a.center = c.center) (hlo : c.radius ≤ a.radius)
      (hhi : a.radius ≤ R) {z : ℂ} (hz : z ∈ sphere a.center a.radius) :
      z ∈ closedBall c.center R \ ball c.center c.radius := by
    rw [mem_sphere, hcenter] at hz
    change dist z c.center ≤ R ∧ ¬dist z c.center < c.radius
    rw [hz]
    exact ⟨hhi, not_lt_of_ge hlo⟩
  have hAnn₁ {z : ℂ} (hz : z ∈ sphere c₁.center c₁.radius) :
      z ∈ closedBall c.center R \ ball c.center c.radius :=
    hAnn c₁ rfl hlt.le le_rfl hz
  have h₁n : ∀ z ∈ sphere c₁.center c₁.radius, d z ≠ 0 :=
    fun z hz => (hann₁ z (hAnn₁ hz)).2.2
  have h₁0 : (0 : ℂ) ∉ sphere c₁.center c₁.radius :=
    fun hz => (hann₁ 0 (hAnn₁ hz)).1 rfl
  have hOpp0 : (0 : ℂ) ∉ sphere cOpp.center cOpp.radius :=
    fun hz => reflectedContour_omit_zero c hc (sphere_subset_closedBall hz)
  have hsep : ∀ z ∈ sphere c₁.center c₁.radius, ∀ u ∈ sphere cOpp.center cOpp.radius, z ≠ u :=
    fun z hz u hu e => hsepClosed u hu (e ▸ sphere_subset_closedBall hz)
  have hpair := MixedContourResponse.second_objectives_real_pair_eq_evaluation_circle
    P₁ Pᵢ ht₁ htᵢ hC hm₁ hmᵢ hlt.le hann₁ hannᵢ
  have hpoint :
      EqOn (fun z => 1 * (timeDeriv (quotient P₁) t₁ 1 z +
        I * timeDeriv (quotient Pᵢ) tᵢ 1 z) / z)
        (fun z => U z / z) (sphere c₁.center c₁.radius) := by
    intro z hz
    obtain ⟨hz0, hza, hzd⟩ := hann₁ z (hAnn₁ hz)
    have hex : z ∉ closedBall c.center c.radius := by
      have he : dist z c.center = R := mem_sphere.mp hz
      rw [mem_closedBall, he]
      exact not_le.mpr hlt
    have h := combined_quotient_derivative_eq_opposite P₁ Pᵢ ht₁ htᵢ hC hN hp hm₁ hmᵢ
      hz0 hza hex (href z hz) hzd
    obtain ⟨hv, hq⟩ := hProj z hz
    change 1 * _ / z = U z / z
    rw [one_mul, h]
    simp only [one_div]
    rw [← hv, ← hq]
  have hfirst := MixedContourResponse.first_objective_eq_source_circle P₀ ht₀
  simp only [Fintype.sum_unique, hC₀, hm₀] at hfirst
  have hQ : quotient P₀ t₀ = W := by
    funext z
    change lowerSpatial P₀.n (P₀.α t₀) z / phaseDeriv P₀.n (P₀.α t₀) z =
      lowerSpatial P₁.n (P₁.α t₁) z / phaseDeriv P₁.n (P₁.α t₁) z
    rw [hN₀, hp₀]
  rw [hQ] at hfirst
  change deriv P₀.objective t₀ =
    (normalizedIntegral c (fun z => L z * W z / z)).im at hfirst
  rw [hpair, hfirst]
  change (normalizedIntegral c₁ _).im = _
  rw [normalizedIntegral_congr c₁ hpoint]
  have hswap := normalized_transport_eq_drift_sum c₁ cOpp P₁.hn
    (fun z hz => (hreg z (hAnn₁ hz)).2.continuousAt.continuousWithinAt) hdOpp
    (fun z hz => (hreg z (hAnn₁ hz)).1) hWOpp h₁n hdnOpp h₁0 hOpp0 hsep
  change normalizedIntegral c₁ (fun z => U z / z) = _ at hswap
  rw [hswap]
  have hF (z : ℂ) (hz : z ∈ closedBall c.center R \ ball c.center c.radius) :
      DifferentiableAt ℂ F z :=
    (hreg z hz).2.inv (hann₁ z hz).2.2
  have hδ (z : ℂ) (hz : z ∈ closedBall c.center R \ ball c.center c.radius) :
      DifferentiableAt ℂ (fun z => angularProject cOpp P₁.n F z * W z / z) z := by
    have hδa := analyticAt_angularProject cOpp P₁.n F (hdOpp.inv₀ hdnOpp) hOpp0 (hsepAnn z hz)
    exact (hδa.differentiableAt.mul (hreg z hz).1.differentiableAt).div
      differentiableAt_id (hann₁ z hz).1
  have hmarkDensity :
      EqOn (fun z => angularProject cOpp P₁.n F z * W z / z)
        (fun z => L z * W z / z) (sphere c.center c.radius) := by
    intro z hz
    change angularProject cOpp P₁.n F z * W z / z = _
    rw [hmark hz]
  rw [normalizedIntegral_eq_of_annulus c c₁ rfl (P₁.pos ()) hlt.le hδ,
    normalizedIntegral_congr c hmarkDensity]
  have hdeform :
      EqOn (fun u => angularProject c₁ P₁.n F u * W u / u)
        (fun u => angularProject c P₁.n F u * W u / u) (sphere cOpp.center cOpp.radius) := by
    intro u hu
    change angularProject c₁ P₁.n F u * W u / u = _
    rw [angularProject_eq_of_annulus c c₁ rfl (P₁.pos ()) hlt.le P₁.n hF (hsepClosed u hu)]
  rw [normalizedIntegral_congr cOpp hdeform, hReflection]
  rw [mul_im, add_im, neg_im, conj_im]
  change 2 * (_ + - - _) + 0 * _ = _
  ring
theorem objective_iteratedDeriv_eq_along (P : PairedPath ι Unit) {t : ℝ}
    (ht : t ∈ P.T) (j : ℕ) :
    iteratedDeriv j P.objective t =
      AtomicLieJets.along P.velocity (fun p => (coeff P.n (diskFunction p)).re) j (P.α t) :=
  AtomicLieJets.iteratedDeriv_eq_along (isOpen_safe P.C P.n)
    (AtomicLieJets.smooth_paired P.C P.G P.n)
    (AtomicCoefficientSmooth.contDiff_objective P.n).contDiffOn P.timeOpen
    (fun _ h => P.safe _ h) P.ode j t ht
theorem along_pair_eq_four_first
    (P₁ Pᵢ P₀ : PairedPath ι Unit) {t₁ tᵢ t₀ : ℝ}
    (ht₁ : t₁ ∈ P₁.T) (htᵢ : tᵢ ∈ Pᵢ.T) (ht₀ : t₀ ∈ P₀.T)
    (hC : Pᵢ.C () = P₁.C ()) (hN : Pᵢ.n = P₁.n) (hp : Pᵢ.α tᵢ = P₁.α t₁)
    (hC₀ : P₀.C () = P₁.C ()) (hN₀ : P₀.n = P₁.n) (hp₀ : P₀.α t₀ = P₁.α t₁)
    (hm₁ : P₁.mark () = fun _ => 1) (hmᵢ : Pᵢ.mark () = fun _ => I)
    (hm₀ : P₀.mark () = frozenOppositeMark P₁ t₁)
    (hc : (P₁.C ()).radius < ‖(P₁.C ()).center‖) {R : ℝ}
    (hlt : (P₁.C ()).radius < R)
    (hann₁ : MixedContourResponse.annulusRegular P₁ t₁ () R)
    (hannᵢ : MixedContourResponse.annulusRegular Pᵢ tᵢ () R)
    (href : ∀ z ∈ sphere (P₁.C ()).center R,
      reflect z ∉ closedBall (P₁.C ()).center (P₁.C ()).radius)
    (hgeom : Geometry P₁ t₁ hc R) :
    let A := fun p => (coeff P₁.n (diskFunction p)).re
    let p := P₁.α t₁
    AtomicLieJets.along P₁.velocity A 2 p + AtomicLieJets.along Pᵢ.velocity A 2 p =
      4 * AtomicLieJets.along P₀.velocity A 1 p := by
  have h := second_pair_eq_four_first P₁ Pᵢ P₀ ht₁ htᵢ ht₀ hC hN hp hC₀ hN₀ hp₀
    hm₁ hmᵢ hm₀ hc hlt hann₁ hannᵢ href hgeom
  rw [← iteratedDeriv_one, objective_iteratedDeriv_eq_along P₁ ht₁,
    objective_iteratedDeriv_eq_along Pᵢ htᵢ, objective_iteratedDeriv_eq_along P₀ ht₀,
    hN, hN₀, hp, hp₀] at h
  exact h
end Krzyz.MixedContourOperator
end Replay_MixedContourOperator
noncomputable section Replay_MixedContourDriftSmooth
namespace Krzyz.MixedContourDriftSmooth
open Complex Filter Metric Set
open AtomMotion ContourAtomMotion ContourReflection
open MixedContourCross MixedContourDifferentiation MixedContourReflection
open scoped ComplexConjugate ContDiff
abbrev Rim (c : Contour) := sphere c.center c.radius
def reflectedKernel (c : Contour) (n : ℕ) (hz : ∀ z : Rim c, (z : ℂ) ≠ 0)
    (hsep : ∀ z u : Rim c, reflect (z : ℂ) ≠ (u : ℂ)) : C(Rim c × Rim c, ℂ) :=
  ⟨fun q => (I * reflect (q.1 : ℂ) / (n : ℂ)) * (2 * (Real.pi : ℂ) * I)⁻¹ *
      kernelDerivative (reflect (q.1 : ℂ)) (q.2 : ℂ), by
    have href : Continuous (fun z : Rim c => reflect (z : ℂ)) := by
      unfold reflect
      exact (continuous_star.comp continuous_subtype_val).inv₀ (fun z => (map_ne_zero (starRingEnd ℂ)).mpr (hz z))
    have huv : Continuous (fun q : Rim c × Rim c => reflect (q.1 : ℂ) - (q.2 : ℂ)) :=
      (href.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)
    have hi := huv.inv₀ (fun q => sub_ne_zero.mpr (hsep q.1 q.2))
    unfold kernelDerivative
    exact ((((continuous_const.mul (href.comp continuous_fst)).div_const _).mul
      continuous_const).mul ((hi.pow 2).neg))⟩
def traceFromKernel (c : Contour) (K : C(Rim c × Rim c, ℂ))
    (F : OnContour c) : OnContour c :=
  ⟨fun z => conj (integrate c (K.curry z * F)),
    continuous_star.comp ((integrate c).continuous.comp
      (K.curry.continuous.mul continuous_const))⟩
def reflectedTraceCLM (c : Contour) (K : C(Rim c × Rim c, ℂ)) :
    OnContour c →L[ℝ] OnContour c :=
  LinearMap.mkContinuous
    { toFun := traceFromKernel c K
      map_add' := by
        intro F G
        ext z
        change conj (integrate c (K.curry z * (F + G))) =
          conj (integrate c (K.curry z * F)) + conj (integrate c (K.curry z * G))
        rw [mul_add, map_add, map_add]
      map_smul' := by
        intro a F
        ext z
        change conj (integrate c (K.curry z * (a • F))) =
          a • conj (integrate c (K.curry z * F))
        rw [mul_smul_comm, map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
        rfl }
    (‖integrate c‖ * ‖K.curry‖) (fun F => by
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro z
      change ‖conj (integrate c (K.curry z * F))‖ ≤ (‖integrate c‖ * ‖K.curry‖) * ‖F‖
      rw [norm_conj, mul_assoc]
      calc
        _ ≤ ‖integrate c‖ * ‖K.curry z * F‖ := (integrate c).le_opNorm _
        _ ≤ ‖integrate c‖ * (‖K.curry z‖ * ‖F‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (K.curry.norm_coe_le_norm z) (norm_nonneg _)) (norm_nonneg _))
variable {ι : Type*} [Fintype ι]
def frozenTrace (c : Contour) (n : ℕ) (hz : ∀ z : Rim c, (z : ℂ) ≠ 0)
    (hsep : ∀ z u : Rim c, reflect (z : ℂ) ≠ (u : ℂ)) (p : Shape ι) : OnContour c :=
  reflectedTraceCLM c (reflectedKernel c n hz hsep) (Ring.inverse (phaseMap c n p))
theorem contDiffOn_frozenTrace (c : Contour) (n : ℕ) (hz : ∀ z : Rim c, (z : ℂ) ≠ 0)
    (hsep : ∀ z u : Rim c, reflect (z : ℂ) ≠ (u : ℂ)) :
    ContDiffOn ℝ ∞ (frozenTrace c n hz hsep : Shape ι → OnContour c)
      {p | Safe (fun _ : Unit => c) n p} := by
  intro p hp
  obtain ⟨e, he⟩ := phaseMap_isUnit_of_safe hp ()
  have hi := contDiffAt_ringInverse (𝕜 := ℝ) (n := ∞) e
  rw [he] at hi
  exact (((reflectedTraceCLM c (reflectedKernel c n hz hsep)).contDiff.contDiffAt.comp p
    (hi.comp p (phaseMap_smooth_of_safe hp ()))).contDiffWithinAt)
theorem frozenTrace_apply (c : Contour) {n : ℕ} (hn : n ≠ 0)
    (hz : ∀ z : Rim c, (z : ℂ) ≠ 0)
    (hsep : ∀ z u : Rim c, reflect (z : ℂ) ≠ (u : ℂ)) {p : Shape ι}
    (hp : Safe (fun _ : Unit => c) n p) (z : Rim c) :
    frozenTrace c n hz hsep p z =
      (I * (z : ℂ) / (n : ℂ)) * deriv
        (ReflectedProjector.sharp (MeromorphicProjector.project c.center c.radius
          (fun u => 1 / phaseDeriv n p u))) z := by
  let d := phaseDeriv n p
  let F := fun u => (d u)⁻¹
  let Q := MeromorphicProjector.project c.center c.radius F
  have hF : (fun u => 1 / d u) = F := funext fun u => one_div (d u)
  have haway : reflect (z : ℂ) ∉ sphere c.center c.radius := fun he => hsep z ⟨_, he⟩ rfl
  have h0 : (0 : ℂ) ∉ sphere c.center c.radius := fun he => hz ⟨0, he⟩ rfl
  have hd : ContinuousOn d (sphere c.center c.radius) := by
    intro u hu
    have h := MixedContourPhaseZeros.analyticAt_phaseDeriv_off_atoms n p (hp () ⟨u, hu⟩).2.1
    exact h.continuousAt.continuousWithinAt
  have hFc : ContinuousOn F (sphere c.center c.radius) :=
    hd.inv₀ (fun u hu => (hp () ⟨u, hu⟩).2.2)
  have hQ := (hasDerivAt_project c F hFc h0 haway).differentiableAt
  change conj (integrate c ((reflectedKernel c n hz hsep).curry z *
      Ring.inverse (phaseMap c n p))) =
    (I * (z : ℂ) / (n : ℂ)) * deriv
      (ReflectedProjector.sharp (MeromorphicProjector.project c.center c.radius (fun u => 1 / d u))) z
  rw [hF, angular_deriv_sharp (Q := Q) hn (hz z) hQ]
  change conj (integrate c ((reflectedKernel c n hz hsep).curry z *
      Ring.inverse (phaseMap c n p))) =
    conj ((I * reflect (z : ℂ) / (n : ℂ)) * deriv Q (reflect (z : ℂ)))
  rw [angular_deriv_project c n F hFc h0 haway]
  apply congrArg conj
  unfold angularProject normalizedIntegral
  rw [integrate_eq_circleIntegral, ← circleIntegral.integral_const_mul, ← circleIntegral.integral_const_mul]
  apply circleIntegral.integral_congr c.nonneg
  intro u hu
  rw [extend_apply _ _ hu, ContinuousMap.mul_apply, phaseMap_inverse_apply_of_safe hp ()]
  change (_ * kernelDerivative (reflect (z : ℂ)) u) * F u = _
  ring
def constantTrace (c : Contour) : ℂ →L[ℝ] OnContour c :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const _
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl } 1
    (fun z => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg z)).2 fun _ => le_rfl)
theorem smooth_site_coordinate (i : ι) :
    ContDiff ℝ ∞ (fun q : Shape ι => site (q.1 i)) := by
  change ContDiff ℝ ∞ (fun q : Shape ι => exp (Complex.ofRealCLM (q.1 i) * I))
  fun_prop
theorem smooth_atom_kernels (c : Contour) {n : ℕ} {p : Shape ι}
    (hp : Safe (fun _ : Unit => c) n p) (i : ι) :
    ContDiffAt ℝ ∞ (fun q : Shape ι => kernelMap c (site (q.1 i))) p ∧
    ContDiffAt ℝ ∞ (fun q : Shape ι => kernelDerivativeMap c (site (q.1 i))) p := by
  let coord : OnContour c := ⟨Subtype.val, continuous_subtype_val⟩
  let δ (q : Shape ι) := constantTrace c (site (q.1 i)) - coord
  have hsite : ContDiffAt ℝ ∞ (fun q : Shape ι => site (q.1 i)) p :=
    (smooth_site_coordinate i).contDiffAt
  have hδ : ContDiffAt ℝ ∞ δ p :=
    ((constantTrace c).contDiff.contDiffAt.comp p hsite).sub contDiffAt_const
  have hu : IsUnit (δ p) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun z => sub_ne_zero.mpr ((hp () z).2.1 i)
  obtain ⟨e, he⟩ := hu
  have hi := contDiffAt_ringInverse (𝕜 := ℝ) (n := ∞) e
  rw [he] at hi
  have hInv := hi.comp p hδ
  constructor
  · unfold kernelMap
    exact hInv.add contDiffAt_const
  · unfold kernelDerivativeMap
    exact (hInv.pow 2).neg
theorem contDiffOn_pairedAtomVelocity_varying (c : Contour) (n : ℕ) (G : Shape ι → OnContour c)
    (hG : ContDiffOn ℝ ∞ G {p | Safe (fun _ : Unit => c) n p}) :
    ContDiffOn ℝ ∞ (fun p => pairedAtomVelocity (fun _ : Unit => c) (fun _ => G p) n p)
      {p | Safe (fun _ : Unit => c) n p} := by
  let C : Unit → Contour := fun _ => c
  let U := {p : Shape ι | Safe C n p}
  have hOpen : IsOpen U := isOpen_safe C n
  have hSmoothContour (p : Shape ι) (hp : p ∈ U) (i : ι) :
      ContDiffAt ℝ ∞ (fun q : Shape ι => contourVelocity C (fun _ => G q) n q (site (q.1 i))) p := by
    obtain ⟨e, he⟩ := phaseMap_isUnit_of_safe hp ()
    have hi := contDiffAt_ringInverse (𝕜 := ℝ) (n := ∞) e
    rw [he] at hi
    have hInv := hi.comp p (phaseMap_smooth_of_safe hp ())
    have hGAt := hG.contDiffAt (hOpen.mem_nhds hp)
    have hk := (smooth_atom_kernels c hp i).1
    unfold contourVelocity
    simp only [Fintype.sum_unique]
    exact contDiffAt_const.mul ((integrate c).contDiff.contDiffAt.comp p ((hk.mul hGAt).mul hInv))
  have hSmoothSpatial (p : Shape ι) (hp : p ∈ U) (i : ι) :
      ContDiffAt ℝ ∞ (fun q : Shape ι => spatialVelocity C (fun _ => G q) n q (site (q.1 i))) p := by
    obtain ⟨e, he⟩ := phaseMap_isUnit_of_safe hp ()
    have hi := contDiffAt_ringInverse (𝕜 := ℝ) (n := ∞) e
    rw [he] at hi
    have hInv := hi.comp p (phaseMap_smooth_of_safe hp ())
    have hGAt := hG.contDiffAt (hOpen.mem_nhds hp)
    have hk := (smooth_atom_kernels c hp i).2
    have hAngular : ContDiffAt ℝ ∞ (fun q : Shape ι => I * site (q.1 i) / (n : ℂ)) p :=
      (contDiffAt_const.mul (smooth_site_coordinate i).contDiffAt).div_const _
    unfold spatialVelocity
    simp only [Fintype.sum_unique]
    exact hAngular.mul (contDiffAt_const.mul
      ((integrate c).contDiff.contDiffAt.comp p ((hk.mul hGAt).mul hInv)))
  have hAtom :
      ContDiffOn ℝ ∞ (fun p => atomVelocity C (fun _ => G p) n p) U := by
    unfold atomVelocity velocity
    apply ContDiffOn.prodMk
    · apply contDiffOn_pi.mpr
      intro i p hp
      have h := (Complex.reCLM.contDiff.contDiffAt.comp p (hSmoothContour p hp i)).div_const (n : ℝ)
      exact h.contDiffWithinAt
    · apply contDiffOn_pi.mpr
      intro i p hp
      have hm : ContDiffAt ℝ ∞ (fun q : Shape ι => q.2 i) p := by fun_prop
      have h := hm.mul (Complex.reCLM.contDiff.contDiffAt.comp p (hSmoothSpatial p hp i))
      exact h.contDiffWithinAt
  exact ((contDiffOn_const (c := (2 : ℝ))).smul hAtom).congr
    (fun p _ => pairedAtomVelocity_eq C (fun _ => G p) n p)
theorem contDiffOn_frozenDrift (c : Contour) (n : ℕ) (hz : ∀ z : Rim c, (z : ℂ) ≠ 0)
    (hsep : ∀ z u : Rim c, reflect (z : ℂ) ≠ (u : ℂ)) :
    ContDiffOn ℝ ∞
      (fun p : Shape ι => pairedAtomVelocity (fun _ : Unit => c)
        (fun _ => frozenTrace c n hz hsep p) n p)
      {p | Safe (fun _ : Unit => c) n p} :=
  contDiffOn_pairedAtomVelocity_varying c n _ (contDiffOn_frozenTrace c n hz hsep)
end Krzyz.MixedContourDriftSmooth
end Replay_MixedContourDriftSmooth
noncomputable section Replay_MixedContourOpenOperator
namespace Krzyz.MixedContourOpenOperator
open Complex Metric Set
open AtomMotion ContourAtomMotion ContourReflection PhysicalCubic AtomicLieJets
open MixedContourChart MixedContourPaths MixedContourPhaseZeros
open MixedContourOperator MixedContourResponse MixedContourDriftSmooth
variable {ι : Type*} [Fintype ι]
def diffusionField (c : Contour) (n : ℕ) (a : ℂ) : Shape ι → Shape ι :=
  pairedAtomVelocity (fun _ : Unit => c) (fun _ => ContinuousMap.const _ a) n
def driftField (c : Contour) (n : ℕ)
    (hz : ∀ z : sphere c.center c.radius, (z : ℂ) ≠ 0)
    (hSep : ∀ z u : sphere c.center c.radius, reflect (z : ℂ) ≠ (u : ℂ)) :
    Shape ι → Shape ι :=
  fun p => pairedAtomVelocity (fun _ : Unit => c)
    (fun _ => frozenTrace c n hz hSep p) n p
theorem regular_annulus_at_path
    (P : PairedPath ι Unit) {c : Contour} {n : ℕ} {p : Shape ι}
    (hC : P.C () = c) (hN : P.n = n) (hp : P.α 0 = p) {R : ℝ}
    (hRadial : ∀ z ∈ closedBall c.center R, z ≠ 0 ∧ reflect z ∉ closedBall c.center R)
    (hAnn : ∀ z ∈ closedBall c.center R \ ball c.center c.radius,
      (∀ i, site (p.1 i) ≠ z) ∧ phaseDeriv n p z ≠ 0) :
    annulusRegular P 0 () R := by
  intro z hz
  have hz' : z ∈ closedBall c.center R \ ball c.center c.radius := by simpa only [hC] using hz
  refine ⟨(hRadial z hz'.1).1, ?_, ?_⟩
  · simpa only [hp] using (hAnn z hz').1
  · simpa only [hN, hp] using (hAnn z hz').2
theorem path_geometry
    (P : PairedPath ι Unit) (ht : 0 ∈ P.T) {c : Contour} {p : Shape ι}
    (hC : P.C () = c) (hp : P.α 0 = p)
    (hc : (P.C ()).radius < ‖(P.C ()).center‖) {R : ℝ}
    (hlt : (P.C ()).radius < R) (hAnn : annulusRegular P 0 () R)
    (hRadial : ∀ z ∈ closedBall (P.C ()).center R,
      z ≠ 0 ∧ reflect z ∉ closedBall (P.C ()).center R)
    (hAtom : ∀ z ∈ closedBall c.center c.radius, ∀ i, site (p.1 i) ≠ z) :
    Geometry P 0 hc R := by
  have hatom : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      ∀ i, site ((P.α 0).1 i) ≠ z := by rwa [hC, hp]
  have hRim (z : ℂ) (hz : z ∈ sphere (P.C ()).center (P.C ()).radius) :
      phaseDeriv P.n (P.α 0) z ≠ 0 := (P.safe 0 ht () ⟨z, hz⟩).2.2
  obtain ⟨hd, S, m, hS, hm, hmpos, hds⟩ :=
    exists_phase_zero_data P.n (P.α 0) (P.C ()) hatom hRim
  exact geometry_of_separated P ht hc hlt.le hAnn
    (disjoint_reflected_source (P.C ()) hc hlt.le hRadial) S m hS hd hm hmpos hds
theorem frozen_mark_analytic
    (P : PairedPath ι Unit) {c : Contour} (hC : P.C () = c)
    {hc : (P.C ()).radius < ‖(P.C ()).center‖} {R : ℝ}
    (hGeom : Geometry P 0 hc R) :
    AnalyticOnNhd ℂ (frozenOppositeMark P 0) (closedBall c.center c.radius) := by
  unfold Geometry at hGeom
  obtain ⟨_, _, _, _, _, _, _, _, hLA, _⟩ := hGeom
  simpa only [hC] using hLA
theorem frozen_mark_trace
    (P : PairedPath ι Unit) {c : Contour} {n : ℕ} {p : Shape ι}
    (hC : P.C () = c) (hN : P.n = n) (hp : P.α 0 = p) (hn : n ≠ 0)
    (hz : ∀ z : sphere c.center c.radius, (z : ℂ) ≠ 0)
    (hSep : ∀ z u : sphere c.center c.radius, reflect (z : ℂ) ≠ (u : ℂ))
    (hs : Safe (fun _ : Unit => c) n p) (z : sphere c.center c.radius) :
    frozenOppositeMark P 0 z = frozenTrace c n hz hSep p z := by
  unfold frozenOppositeMark
  rw [hC, hN, hp]
  exact (frozenTrace_apply c hn hz hSep hs z).symm
theorem along_one_frozen_eq
    {f : Shape ι → ℝ} {p : Shape ι} {V W : Shape ι → Shape ι} (h : V p = W p) :
    along V f 1 p = along W f 1 p := by
  change fderiv ℝ f p (V p) = fderiv ℝ f p (W p)
  rw [h]
theorem transport_path_lie
    (P₁ Pᵢ P₀ : PairedPath ι Unit)
    {p : Shape ι} {n : ℕ} {X Y D : Shape ι → Shape ι}
    (hN : P₁.n = n) (hp : P₁.α 0 = p)
    (h₁ : P₁.velocity = X) (hᵢ : Pᵢ.velocity = Y) (h₀ : P₀.velocity p = D p)
    (hLie :
      let A := fun (q : Shape ι) => (coeff P₁.n (diskFunction q)).re
      let q := P₁.α 0
      along P₁.velocity A 2 q + along Pᵢ.velocity A 2 q = 4 * along P₀.velocity A 1 q) :
    let A := fun (q : Shape ι) => (coeff n (diskFunction q)).re
    along X A 2 p + along Y A 2 p = 4 * along D A 1 p := by
  change
    along P₁.velocity (fun q => (coeff P₁.n (diskFunction q)).re) 2 (P₁.α 0) +
      along Pᵢ.velocity (fun q => (coeff P₁.n (diskFunction q)).re) 2 (P₁.α 0) =
      4 * along P₀.velocity (fun q => (coeff P₁.n (diskFunction q)).re) 1 (P₁.α 0) at hLie
  rw [hN, hp, h₁, hᵢ, along_one_frozen_eq h₀] at hLie
  exact hLie
theorem mixed_lie_eq_at_regular [Nonempty ι]
    (c : Contour) (hpos : 0 < c.radius) (hc : c.radius < ‖c.center‖)
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι) (hs : Safe (fun _ : Unit => c) n p)
    (hmass : ∀ i, 0 < p.2 i) (hsite : Function.Injective fun i => site (p.1 i))
    (hz : ∀ z : sphere c.center c.radius, (z : ℂ) ≠ 0)
    (hSep : ∀ z u : sphere c.center c.radius, reflect (z : ℂ) ≠ (u : ℂ))
    {R : ℝ} (hlt : c.radius < R)
    (hRadial : ∀ z ∈ closedBall c.center R, z ≠ 0 ∧ reflect z ∉ closedBall c.center R)
    (hAtom : ∀ z ∈ closedBall c.center c.radius, ∀ i, site (p.1 i) ≠ z)
    (hAnn : ∀ z ∈ closedBall c.center R \ ball c.center c.radius,
      (∀ i, site (p.1 i) ≠ z) ∧ phaseDeriv n p z ≠ 0) :
    let A := fun (q : Shape ι) => (coeff n (diskFunction q)).re
    along (diffusionField c n 1) A 2 p + along (diffusionField c n I) A 2 p =
      4 * along (driftField c n hz hSep) A 1 p := by
  obtain ⟨P₁, hN₁, hC₁, hm₁, hp₁, ht₁, hv₁⟩ :=
    exists_path_for_trace c hpos hc n hn p hs hmass hsite
      (fun _ => 1) (fun _ _ => analyticAt_const) (ContinuousMap.const _ 1) (fun _ => rfl)
  obtain ⟨Pᵢ, hNᵢ, hCᵢ, hmᵢ, hpᵢ, htᵢ, hvᵢ⟩ :=
    exists_path_for_trace c hpos hc n hn p hs hmass hsite
      (fun _ => I) (fun _ _ => analyticAt_const) (ContinuousMap.const _ I) (fun _ => rfl)
  have hc₁ : (P₁.C ()).radius < ‖(P₁.C ()).center‖ := by rwa [hC₁]
  have hlt₁ : (P₁.C ()).radius < R := by rwa [hC₁]
  have hRadial₁ : ∀ z ∈ closedBall (P₁.C ()).center R,
      z ≠ 0 ∧ reflect z ∉ closedBall (P₁.C ()).center R := by rwa [hC₁]
  have hAnn₁ : annulusRegular P₁ 0 () R :=
    regular_annulus_at_path P₁ hC₁ hN₁ hp₁ hRadial hAnn
  have hAnnᵢ : annulusRegular Pᵢ 0 () R :=
    regular_annulus_at_path Pᵢ hCᵢ hNᵢ hpᵢ hRadial hAnn
  have hGeom : Geometry P₁ 0 hc₁ R :=
    path_geometry P₁ ht₁ hC₁ hp₁ hc₁ hlt₁ hAnn₁ hRadial₁ hAtom
  let G₀ : OnContour c := frozenTrace c n hz hSep p
  obtain ⟨P₀, hN₀, hC₀, hm₀, hp₀, ht₀, hv₀⟩ :=
    exists_path_for_trace c hpos hc n hn p hs hmass hsite
      (frozenOppositeMark P₁ 0) (frozen_mark_analytic P₁ hC₁ hGeom)
      G₀ (frozen_mark_trace P₁ hC₁ hN₁ hp₁ hn hz hSep hs)
  have href (z : ℂ) (hu : z ∈ sphere (P₁.C ()).center R) :
      reflect z ∉ closedBall (P₁.C ()).center (P₁.C ()).radius :=
    fun h => (hRadial₁ z (sphere_subset_closedBall hu)).2 (closedBall_subset_closedBall hlt₁.le h)
  have h₁ : P₁.velocity = diffusionField c n 1 := hv₁
  have hᵢ : Pᵢ.velocity = diffusionField c n I := hvᵢ
  have h₀ : P₀.velocity p = driftField c n hz hSep p := congrFun hv₀ p
  have hLie := along_pair_eq_four_first P₁ Pᵢ P₀ ht₁ htᵢ ht₀
    (hCᵢ.trans hC₁.symm) (hNᵢ.trans hN₁.symm) (hpᵢ.trans hp₁.symm)
    (hC₀.trans hC₁.symm) (hN₀.trans hN₁.symm) (hp₀.trans hp₁.symm) hm₁ hmᵢ hm₀
    hc₁ hlt₁ hAnn₁ hAnnᵢ href hGeom
  exact transport_path_lie P₁ Pᵢ P₀ hN₁ hp₁ h₁ hᵢ h₀ hLie
end Krzyz.MixedContourOpenOperator
end Replay_MixedContourOpenOperator
noncomputable section Replay_MixedContourMaximum
namespace Krzyz.MixedContourMaximum
open Complex Filter Metric Set
open AtomMotion ContourAtomMotion ContourReflection
open PhysicalCubic MixedContourChart MixedContourPaths MixedContourOpenOperator
open MixedContourDriftSmooth AtomicEuclideanChart
open scoped ContDiff Topology
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι] in
theorem eventually_positive_distinct (p : Shape ι) (hMass : ∀ i, 0 < p.2 i)
    (hSite : Function.Injective fun i => site (p.1 i)) :
    ∀ᶠ q in 𝓝 p, (∀ i, 0 < q.2 i) ∧ Function.Injective (fun i => site (q.1 i)) := by
  have hpos : ∀ᶠ q in 𝓝 p, ∀ i, 0 < q.2 i := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun q : Shape ι => q.2 i) := by fun_prop
    exact hc.continuousAt (isOpen_Ioi.mem_nhds (hMass i))
  have hcont (i : ι) : Continuous (fun q : Shape ι => site (q.1 i)) := by
    unfold site
    fun_prop
  have hsep : ∀ᶠ q in 𝓝 p, ∀ i j, i ≠ j → site (q.1 i) ≠ site (q.1 j) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h => (h he).elim
    · have hn : site (p.1 i) - site (p.1 j) ≠ 0 :=
        sub_ne_zero.mpr fun h => he (hSite h)
      exact (((hcont i).sub (hcont j)).continuousAt.eventually_ne hn).mono
        fun _ hh _ => sub_ne_zero.mp hh
  filter_upwards [hpos, hsep] with q hq hd
  refine ⟨hq, ?_⟩
  intro i j he
  by_contra hn
  exact hd i j hn he
omit [Nonempty ι] in
theorem propagate_mixed
    (p : Shape ι) {U : Set (Shape ι)} (hU : IsOpen U) (hp : p ∈ U)
    (A : Shape ι → ℝ) (X Y D : Shape ι → Shape ι)
    (hA : ContDiff ℝ 2 A)
    (hX : ∀ q ∈ U, ContDiffAt ℝ 1 X q)
    (hY : ∀ q ∈ U, ContDiffAt ℝ 1 Y q)
    (hD : ∀ q ∈ U, ContDiffAt ℝ 1 D q)
    (hmax : ∀ q ∈ U, A q ≤ A p)
    (hEq : ∀ q ∈ U, AtomicLieJets.along X A 2 q + AtomicLieJets.along Y A 2 q =
      4 * AtomicLieJets.along D A 1 q)
    {α : ℝ → Shape ι} (hα : α 0 = p) {ε : ℝ} (hε : 0 < ε)
    (hODE : ∀ t ∈ Ioo (-ε) ε, HasDerivAt α (X (α t)) t) :
    ∃ δ > (0 : ℝ), ∀ t ∈ Icc 0 δ, A (α t) = A p := by
  let e := coordinates ι
  let Ω := e.symm ⁻¹' U
  let u : EuclideanSpace ℝ (ι ⊕ ι) → ℝ := fun z => A p - A (e.symm z)
  let Xe := pushField e X
  let Ye := pushField e Y
  let Be := fun z => (-4 : ℝ) • pushField e D z
  have hΩ : IsOpen Ω := hU.preimage e.symm.continuous
  have hpΩ : e p ∈ Ω := by
    change e.symm (e p) ∈ U
    rwa [e.symm_apply_apply]
  have hu : ContDiff ℝ 2 u := contDiff_const.sub (hA.comp e.symm.contDiff)
  have hmin (z : EuclideanSpace ℝ (ι ⊕ ι)) (hz : z ∈ Ω) : 0 ≤ u z :=
    sub_nonneg.mpr (hmax _ hz)
  have hLu (z : EuclideanSpace ℝ (ι ⊕ ι)) (hz : z ∈ Ω) :
      BonyBarrier.sumSquares Xe Ye Be u z ≤ 0 := by
    let q := e.symm z
    have hq : q ∈ U := hz
    have hEq' : BonyBarrier.sumSquares Xe Ye Be u (e q) = 0 :=
      defect_equation_pushField e (A p) (hA.contDiffAt (x := q))
        ((hX q hq).differentiableAt (by simp)) ((hY q hq).differentiableAt (by simp)) (hEq q hq)
    have heq : e q = z := e.apply_symm_apply z
    rw [heq] at hEq'
    exact hEq'.le
  have hXe (z : EuclideanSpace ℝ (ι ⊕ ι)) (hz : z ∈ Ω) : ContDiffAt ℝ 1 Xe z := by
    have he := contDiffAt_pushField e (hX (e.symm z) hz)
    simpa only [e.apply_symm_apply] using he
  have hYe (z : EuclideanSpace ℝ (ι ⊕ ι)) (hz : z ∈ Ω) : ContDiffAt ℝ 1 Ye z := by
    have he := contDiffAt_pushField e (hY (e.symm z) hz)
    simpa only [e.apply_symm_apply] using he
  have hBe (z : EuclideanSpace ℝ (ι ⊕ ι)) (hz : z ∈ Ω) : ContinuousAt Be z := by
    have he := (contDiffAt_pushField e (hD (e.symm z) hz)).continuousAt
    rw [e.apply_symm_apply] at he
    have hconstant : ContinuousAt (fun _ : EuclideanSpace ℝ (ι ⊕ ι) => (-4 : ℝ)) z := continuousAt_const
    exact hconstant.smul he
  have hzero : u (e p) = 0 := by
    change A p - A (e.symm (e p)) = 0
    rw [e.symm_apply_apply, sub_self]
  obtain ⟨δ, hδ, hConst⟩ := BonyLocalize.exists_interval_zero hΩ hpΩ hzero hu.continuous hmin hLu
    (fun _ _ => hu.contDiffAt) hXe hYe hBe (congrArg e hα) hε
    (fun t ht => hasDerivAt_pushField e (hODE t ht))
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hv := hConst t ht
  change A p - A (e.symm (e (α t))) = 0 at hv
  rw [e.symm_apply_apply] at hv
  exact (sub_eq_zero.mp hv).symm
theorem exists_maximum_path_from_off_unit_zero
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    (hMax : ∀ q : Shape ι, (∀ i, 0 < q.2 i) →
      (coeff n (diskFunction q)).re ≤ (coeff n (diskFunction p)).re)
    {w : ℂ} (hZero : phaseDeriv n p w = 0) (hNorm : ‖w‖ ≠ 1) :
    ∃ P : PairedPath ι Unit, P.n = n ∧ P.α 0 = p ∧ (P.C ()).center = w ∧
      P.mark () = (fun _ => 1) ∧
      (∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
        reflect z ∉ closedBall (P.C ()).center (P.C ()).radius) ∧
      ∃ δ > (0 : ℝ), ∀ t ∈ Icc 0 δ,
        t ∈ P.T ∧ (∀ i, 0 < (P.α t).2 i) ∧
          Function.Injective (fun i => site ((P.α t).1 i)) ∧
          (∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
            ∀ i, site ((P.α t).1 i) ≠ z) ∧
          Admissible (diskFunction (P.α t)) ∧ P.objective t = P.objective 0 := by
  obtain ⟨r, R, hr, hlt, hRw, hDisk⟩ := exists_isolating_radii n p hZero hNorm
  let c : Contour := ⟨w, r, hr.le⟩
  let C : Unit → Contour := fun _ => c
  have hc : c.radius < ‖c.center‖ := hlt.trans hRw
  have hRadial (z : ℂ) (hz : z ∈ closedBall c.center R) :
      z ≠ 0 ∧ reflect z ∉ closedBall c.center R :=
    ⟨(hDisk z hz).1, (hDisk z hz).2.2.2⟩
  have hOuter (z : ℂ) (hz : z ∈ sphere c.center c.radius) : z ∈ closedBall c.center R :=
    closedBall_subset_closedBall hlt.le (sphere_subset_closedBall hz)
  have hz0 (z : sphere c.center c.radius) : (z : ℂ) ≠ 0 :=
    (hRadial z (hOuter z z.property)).1
  have hSep (z u : sphere c.center c.radius) : reflect (z : ℂ) ≠ (u : ℂ) := by
    intro he
    exact (hRadial z (hOuter z z.property)).2 (he.symm ▸ hOuter u u.property)
  let Q := {q : Shape ι |
    (∀ z ∈ closedBall c.center c.radius, ∀ i, site (q.1 i) ≠ z) ∧
    (∀ z ∈ closedBall c.center R \ ball c.center c.radius,
      (∀ i, site (q.1 i) ≠ z) ∧ phaseDeriv n q z ≠ 0) ∧
    (∀ i, 0 < q.2 i) ∧ Function.Injective (fun i => site (q.1 i))}
  have hQ : Q ∈ 𝓝 p := by
    have hd := eventually_regular_disks n p hr hlt.le
      (fun z hz => ⟨(hDisk z hz).2.1, (hDisk z hz).2.2.1⟩)
    filter_upwards [hd, eventually_positive_distinct p hMass hSite] with q qd hq
    exact ⟨qd.1, qd.2, hq⟩
  obtain ⟨U, hUQ, hU, hpU⟩ := _root_.mem_nhds_iff.mp hQ
  have hSafe (q : Shape ι) (hq : q ∈ U) : Safe C n q := by
    intro i z
    cases i
    have hzo := hOuter z z.property
    have hAnn : (z : ℂ) ∈ closedBall c.center R \ ball c.center c.radius := by
      refine ⟨hzo, fun hi => ?_⟩
      exact (ne_of_lt (mem_ball.mp hi)) (mem_sphere.mp z.property)
    exact ⟨hz0 z, (hUQ hq).2.1 z hAnn⟩
  let A : Shape ι → ℝ := fun q => (coeff n (diskFunction q)).re
  let X : Shape ι → Shape ι := diffusionField c n 1
  let Y : Shape ι → Shape ι := diffusionField c n I
  let D : Shape ι → Shape ι := driftField c n hz0 hSep
  have hA : ContDiff ℝ 2 A := (AtomicCoefficientSmooth.contDiff_objective n).of_le (by decide)
  have hXs : ContDiffOn ℝ ∞ X {q | Safe C n q} :=
    AtomicLieJets.smooth_paired C (fun _ => ContinuousMap.const _ 1) n
  have hYs : ContDiffOn ℝ ∞ Y {q | Safe C n q} :=
    AtomicLieJets.smooth_paired C (fun _ => ContinuousMap.const _ I) n
  have hDs : ContDiffOn ℝ ∞ D {q | Safe C n q} := contDiffOn_frozenDrift c n hz0 hSep
  have hSafeN (q : Shape ι) (hq : q ∈ U) : {q' | Safe C n q'} ∈ 𝓝 q :=
    (isOpen_safe C n).mem_nhds (hSafe q hq)
  have hEq (q : Shape ι) (hq : q ∈ U) :
      AtomicLieJets.along X A 2 q + AtomicLieJets.along Y A 2 q = 4 * AtomicLieJets.along D A 1 q := by
    obtain ⟨hatom, hann, hmass, hsite⟩ := hUQ hq
    exact mixed_lie_eq_at_regular c hr hc n hn q (hSafe q hq) hmass hsite
      hz0 hSep hlt hRadial hatom hann
  obtain ⟨P, hN, hC, hM, hP, ht, hV⟩ :=
    exists_path_for_trace c hr hc n hn p (hSafe p hpU) hMass hSite
      (fun _ => 1) (fun _ _ => analyticAt_const) (ContinuousMap.const _ 1) (fun _ => rfl)
  have htU : P.α ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    (P.ode 0 ht).continuousAt (by rw [hP]; exact hU.mem_nhds hpU)
  obtain ⟨ε, hε, hTime⟩ := Metric.mem_nhds_iff.mp (inter_mem (P.timeOpen.mem_nhds ht) htU)
  have hIn (t : ℝ) (hi : t ∈ Ioo (-ε) ε) : t ∈ P.T ∧ P.α t ∈ U := by
    apply hTime
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact abs_lt.mpr hi
  have hzeroODE (t : ℝ) (hi : t ∈ Ioo (-ε) ε) :
      HasDerivAt P.α (X (P.α t)) t := by
    have h : HasDerivAt P.α (P.velocity (P.α t)) t := P.ode t (hIn t hi).1
    rw [hV] at h
    exact h
  obtain ⟨δ, hδ, hConst⟩ := propagate_mixed p hU hpU A X Y D hA
    (fun q hq => (hXs.contDiffAt (hSafeN q hq)).of_le (by simp))
    (fun q hq => (hYs.contDiffAt (hSafeN q hq)).of_le (by simp))
    (fun q hq => (hDs.contDiffAt (hSafeN q hq)).of_le (by simp))
    (fun q hq => hMax q (hUQ hq).2.2.1) hEq hP hε hzeroODE
  let d := min δ (ε / 2)
  have hd : 0 < d := lt_min hδ (by linarith)
  have hReflectP : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      reflect z ∉ closedBall (P.C ()).center (P.C ()).radius := by
    rw [hC]
    intro z hz hRef
    have hsub : closedBall c.center c.radius ⊆ closedBall c.center R :=
      closedBall_subset_closedBall hlt.le
    exact (hRadial z (hsub hz)).2 (hsub hRef)
  refine ⟨P, hN, hP, congrArg Contour.center hC, hM, hReflectP, d, hd, ?_⟩
  intro t hi
  have htime : t ∈ P.T ∧ P.α t ∈ U :=
    hIn t ⟨by linarith [hi.1], by linarith [hi.2.trans (min_le_right δ (ε / 2))]⟩
  have hc₀ : A (P.α t) = A p := hConst t ⟨hi.1, hi.2.trans (min_le_left δ (ε / 2))⟩
  obtain ⟨htMass, htSite⟩ := (hUQ htime.2).2.2
  have hAtomsP : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      ∀ i, site ((P.α t).1 i) ≠ z := by
    rw [hC]
    exact (hUQ htime.2).1
  refine ⟨htime.1, htMass, htSite, hAtomsP, admissible_diskFunction htMass, ?_⟩
  unfold PairedPath.objective
  rw [hN, hP]
  exact hc₀
end Krzyz.MixedContourMaximum
end Replay_MixedContourMaximum
noncomputable section Replay_MixedContourMaximizer
namespace Krzyz.MixedContourMaximizer
open Complex Filter Metric Set AtomMotion ContourAtomMotion ContourReflection PhysicalCubic
open scoped Topology
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι] in
theorem diskFunction_normalized_at_zero (p : Shape ι) :
    diskFunction p 0 = (‖diskFunction p 0‖ : ℂ) := by
  have hk (i : ι) : AtomMotion.kernel (p.1 i) 0 = 1 := by
    have hne : site (p.1 i) ≠ 0 := Complex.exp_ne_zero _
    simp only [AtomMotion.kernel, add_zero, sub_zero, div_self hne]
  have hf : diskFunction p 0 = (Real.exp (-∑ i, p.2 i) : ℂ) := by
    rw [Complex.ofReal_exp, diskFunction]
    congr 1
    push_cast
    simp only [exponent, hk, mul_one]
  rw [hf, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
omit [Nonempty ι] in
theorem normalizes_of_real_equal {n : ℕ} {f : ℂ → ℂ}
    (hf : NormalizedGlobalMaximizer n f) {q : Shape ι}
    (hAd : Admissible (diskFunction q)) (hEq : (coeff n (diskFunction q)).re = (coeff n f).re) :
    NormalizedGlobalMaximizer n (diskFunction q) := by
  have hRe : (coeff n (diskFunction q)).re = ‖coeff n f‖ := by
    rw [hEq]
    simpa only [Complex.ofReal_re] using congrArg Complex.re hf.2.2
  have hNorm : ‖coeff n (diskFunction q)‖ = ‖coeff n f‖ := by
    refine le_antisymm (hf.1.2 _ hAd) ?_
    rw [← hRe]
    exact re_le_norm _
  have hIm : (coeff n (diskFunction q)).im = 0 := by
    apply Complex.abs_re_eq_norm.mp
    rw [hRe, hNorm, abs_of_nonneg (norm_nonneg _)]
  refine ⟨⟨hAd, fun g hg => ?_⟩, diskFunction_normalized_at_zero q, ?_⟩
  · rw [hNorm]
    exact hf.1.2 g hg
  · apply Complex.ext
    · rw [Complex.ofReal_re, hNorm]
      exact hRe
    · rw [Complex.ofReal_im]
      exact hIm
theorem exists_normalized_maximum_path_from_off_unit_zero
    {n : ℕ} (hn : n ≠ 0) {f : ℂ → ℂ}
    (hf : NormalizedGlobalMaximizer n f) (p : Shape ι)
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    (hRep : Set.EqOn f (diskFunction p) disk)
    {w : ℂ} (hZero : phaseDeriv n p w = 0) (hNorm : ‖w‖ ≠ 1) :
    ∃ P : PairedPath ι Unit, P.n = n ∧ P.α 0 = p ∧ (P.C ()).center = w ∧
      P.mark () = (fun _ => 1) ∧
      (∀ z ∈ Metric.closedBall (P.C ()).center (P.C ()).radius,
        reflect z ∉ Metric.closedBall (P.C ()).center (P.C ()).radius) ∧
      ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc 0 δ,
        t ∈ P.T ∧ (∀ i, 0 < (P.α t).2 i) ∧
          Function.Injective (fun i => site ((P.α t).1 i)) ∧
          (∀ z ∈ Metric.closedBall (P.C ()).center (P.C ()).radius,
            ∀ i, site ((P.α t).1 i) ≠ z) ∧
          NormalizedGlobalMaximizer n (diskFunction (P.α t)) ∧
          coeff n (diskFunction (P.α t)) = coeff n f := by
  have hBase := coeff_eq_of_eqOn hRep n
  have hMax (q : Shape ι) (hq : ∀ i, 0 < q.2 i) :
      (coeff n (diskFunction q)).re ≤ (coeff n (diskFunction p)).re := by
    rw [← hBase]
    exact hf.realPartMax (admissible_diskFunction hq)
  obtain ⟨P, hN, hP, hC, hM, hRef, δ, hδ, hFlow⟩ :=
    MixedContourMaximum.exists_maximum_path_from_off_unit_zero n hn p hMass hSite hMax hZero hNorm
  refine ⟨P, hN, hP, hC, hM, hRef, δ, hδ, ?_⟩
  intro t ht
  obtain ⟨htP, hm, hs, hAtom, hAd, hEq⟩ := hFlow t ht
  unfold PairedPath.objective at hEq
  rw [hN, hP, ← hBase] at hEq
  have hq := normalizes_of_real_equal hf hAd hEq
  refine ⟨htP, hm, hs, hAtom, hq, ?_⟩
  apply Complex.ext
  · exact hEq
  · have hqI : (coeff n (diskFunction (P.α t))).im = 0 := by
      simpa only [Complex.ofReal_im] using congrArg Complex.im hq.2.2
    have hfI : (coeff n f).im = 0 := by
      simpa only [Complex.ofReal_im] using congrArg Complex.im hf.2.2
    exact hqI.trans hfI.symm
omit [Nonempty ι] in
theorem stationary_at_normalized_shape {n : ℕ} (hn : n ≠ 0) (p : Shape ι)
    (hf : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i)
    {w : ℂ} (hw : w ≠ 0) (hAtom : ∀ i, site (p.1 i) ≠ w) :
    phaseDeriv n p w * StationaryPhasePolynomial.variation n p w =
      PhysicalYForcing.lowerSpatial n p w := by
  have hReal : ((coeff n (diskFunction p)).re : ℂ) = coeff n (diskFunction p) := by
    calc
      _ = (‖coeff n (diskFunction p)‖ : ℂ) := by
        have h := congrArg (fun z : ℂ => (z.re : ℂ)) hf.2.2
        simpa only [Complex.ofReal_re] using h
      _ = _ := hf.2.2.symm
  exact StationaryPhase.phase_mul_variation_eq_lowerSpatial n hn p hf.1.1
    hMass (fun _ hg => hf.realPartMax hg) hReal hw hAtom
omit [Nonempty ι] in
theorem stationary_transport_on_normalized_interval (P : PairedPath ι Unit)
    {δ t t₀ : ℝ} (ht : t ∈ Ioo 0 δ)
    (hRef : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      reflect z ∉ closedBall (P.C ()).center (P.C ()).radius)
    (hFlow : ∀ s ∈ Ioo 0 δ,
      s ∈ P.T ∧ (∀ i, 0 < (P.α s).2 i) ∧
      (∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
        ∀ i, site ((P.α s).1 i) ≠ z) ∧
      NormalizedGlobalMaximizer P.n (diskFunction (P.α s)))
    {w : ℂ} (hw : w ∈ ball (P.C ()).center (P.C ()).radius) :
    phaseDeriv P.n (P.α t) w *
      deriv (fun s => StationaryPhasePolynomial.variation P.n (P.α s) w) t =
      deriv (fun s => PhysicalPhaseComparator.phaseDisplacement P.α t₀ s w) t *
        ((I * w / (P.n : ℂ)) * deriv (StationaryPhasePolynomial.variation P.n (P.α t)) w) := by
  obtain ⟨htP, _, hat, _⟩ := hFlow t ht
  have hSt : ∀ᶠ s in 𝓝 t, ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      phaseDeriv P.n (P.α s) z * StationaryPhasePolynomial.variation P.n (P.α s) z =
      PhysicalYForcing.lowerSpatial P.n (P.α s) z := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    obtain ⟨_, hm, ha, hf⟩ := hFlow s hs
    intro z hz
    exact stationary_at_normalized_shape P.hn (P.α s) hf hm
      (fun he => P.omitZero () (he ▸ hz)) (ha z hz)
  have hPhase := PhysicalPhaseComparator.hasDerivAt_phaseDisplacement (t₀ := t₀)
    P.C P.G P.n (P.ode t htP) (hat w (ball_subset_closedBall hw))
  rw [hPhase.deriv]
  exact StationaryPhaseFlow.stationary_transport_undivided P htP hRef hat hSt hw
end Krzyz.MixedContourMaximizer
end Replay_MixedContourMaximizer
noncomputable section Replay_StationaryAtomicJoint
namespace Krzyz.StationaryAtomicJoint
open Complex AtomMotion ContourAtomMotion FourierDefectMotion SpatialCoefficientSplit
open scoped ComplexConjugate ContDiff
variable {ι : Type*} [Fintype ι]
def phase (n : ℕ) (s : ℂ) (α : ℝ → Shape ι) (q : ℂ × ℝ) : ℂ :=
  -I * ((n : ℂ) * Complex.log (q.1 / s) + exponent (α q.2) q.1)
def variation (n : ℕ) (α : ℝ → Shape ι) (q : ℂ × ℝ) : ℂ :=
  StationaryPhasePolynomial.variation n (α q.2) q.1
theorem exponent_slice_deriv (p : Shape ι) {w : ℂ} (hsite : ∀ i, site (p.1 i) ≠ w) :
    HasDerivAt (exponent p) (∑ i, 2 * (p.2 i : ℂ) * site (p.1 i) / (site (p.1 i) - w) ^ 2) w := by
  unfold exponent
  apply HasDerivAt.fun_sum
  intro i _
  let a := site (p.1 i)
  have hnum := (hasDerivAt_const w a).fun_add (hasDerivAt_id w)
  have hden := (hasDerivAt_const w a).fun_sub (hasDerivAt_id w)
  have h := (hnum.fun_div hden (sub_ne_zero.mpr (hsite i))).const_mul (p.2 i : ℂ)
  apply h.congr_deriv
  simp [div_eq_mul_inv]
  ring
theorem phase_slice_analytic {n : ℕ} {s w : ℂ} {t : ℝ} {α : ℝ → Shape ι}
    (hslit : w / s ∈ slitPlane) (hsite : ∀ i, site ((α t).1 i) ≠ w) :
    AnalyticAt ℂ (fun z => phase n s α (z,t)) w := by
  have hL : AnalyticAt ℂ (fun z => Complex.log (z / s)) w :=
    analyticAt_id.div_const.clog hslit
  have hE : AnalyticAt ℂ (exponent (α t)) w := by
    unfold exponent
    apply Finset.analyticAt_fun_sum
    intro i _
    have hk : AnalyticAt ℂ (AtomMotion.kernel ((α t).1 i)) w :=
      (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id)
        (sub_ne_zero.mpr (hsite i))
    exact analyticAt_const.mul hk
  exact analyticAt_const.mul ((analyticAt_const.mul hL).add hE)
theorem phase_slice_differentiable {n : ℕ} {s w : ℂ} {t : ℝ} {α : ℝ → Shape ι}
    (hslit : w / s ∈ slitPlane) (hsite : ∀ i, site ((α t).1 i) ≠ w) :
    DifferentiableAt ℂ (fun z => phase n s α (z,t)) w :=
  (phase_slice_analytic hslit hsite).differentiableAt
theorem variation_slice_differentiable {n : ℕ} {w : ℂ} {t : ℝ} {α : ℝ → Shape ι} (hw : w ≠ 0) :
    DifferentiableAt ℂ (fun z => variation n α (z, t)) w :=
  (StationaryPhasePolynomial.analyticAt_variation n (α t) hw).differentiableAt
theorem phase_slice_angular_deriv {n : ℕ} (hn : n ≠ 0) {s w : ℂ} {t : ℝ} {α : ℝ → Shape ι}
    (hs : s ≠ 0) (hw : w ≠ 0) (hslit : w / s ∈ slitPlane) (hsite : ∀ i, site ((α t).1 i) ≠ w) :
    (I * w / (n : ℂ)) * deriv (fun z => phase n s α (z, t)) w = phaseDeriv n (α t) w := by
  have hL : HasDerivAt (fun z => Complex.log (z / s)) w⁻¹ w := by
    apply ((Complex.hasDerivAt_log hslit).comp w ((hasDerivAt_id w).div_const s)).congr_deriv
    field_simp [hs, hw]
  have h := (((hL.const_mul (n : ℂ)).fun_add (exponent_slice_deriv (α t) hsite)).const_mul (-I)).deriv
  change deriv (fun z => phase n s α (z, t)) w = _ at h
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hscale : I * w / (n : ℂ) * -I = w / (n : ℂ) := by
    calc
      _ = -(I * I) * (w / (n : ℂ)) := by ring
      _ = _ := by simp
  rw [h, ← mul_assoc, hscale, phaseDeriv, mul_add]
  have hunit : w / (n : ℂ) * ((n : ℂ) * w⁻¹) = 1 := by field_simp [hnC, hw]
  rw [hunit]
theorem phase_joint_smooth {n : ℕ} {s w : ℂ} {t : ℝ} {α : ℝ → Shape ι}
    (hα : ContDiffAt ℝ ∞ α t) (hslit : w / s ∈ slitPlane)
    (hsite : ∀ i, site ((α t).1 i) ≠ w) : ContDiffAt ℝ ∞ (phase n s α) (w, t) := by
  have hprod : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => α q.2) (w, t) := hα.comp (w, t) contDiffAt_snd
  have hL : AnalyticAt ℂ (fun z => Complex.log (z / s)) w := analyticAt_id.div_const.clog hslit
  have hLReal : AnalyticAt ℝ (fun z => Complex.log (z / s)) w := hL.restrictScalars
  have hLj : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => Complex.log (q.1 / s)) (w, t) :=
    hLReal.contDiffAt.comp (w, t) contDiffAt_fst
  have hH : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => exponent (α q.2) q.1) (w, t) := by
    unfold exponent
    apply ContDiffAt.sum
    intro i _
    have hs : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => site ((α q.2).1 i)) (w, t) := by
      change ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => exp (Complex.ofRealCLM ((α q.2).1 i) * I)) (w, t)
      fun_prop
    have hm : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => Complex.ofRealCLM ((α q.2).2 i)) (w, t) := by fun_prop
    have hd : site ((α t).1 i) - w ≠ 0 := sub_ne_zero.mpr (hsite i)
    have hW : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => q.1) (w, t) := contDiffAt_fst
    exact hm.mul ((hs.add hW).mul ((hs.sub hW).fun_inv hd))
  exact contDiffAt_const.mul ((contDiffAt_const.mul hLj).add hH)
theorem variation_joint_smooth {n : ℕ} {w : ℂ} {t : ℝ} {α : ℝ → Shape ι}
    (hα : ContDiffAt ℝ ∞ α t) (hw : w ≠ 0) : ContDiffAt ℝ ∞ (variation n α) (w, t) := by
  let f (q : ℂ × ℝ) := diskFunction (α q.2)
  have ha : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => α q.2) (w, t) := hα.comp (w, t) contDiffAt_snd
  have hc (j : ℕ) : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => coeff j (f q)) (w, t) :=
    (AtomicCoefficientSmooth.contDiff_coeff_diskFunction j).contDiffAt.comp (w, t) ha
  have hA : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => ((coeff n (f q)).re : ℂ)) (w, t) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (w, t)
      (Complex.reCLM.contDiff.contDiffAt.comp (w, t) (hc n))
  have hL : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => lowerPart n (f q) q.1) (w, t) := by
    unfold lowerPart
    apply ContDiffAt.sum
    intro j _
    exact (hc j).mul ((contDiffAt_fst.fun_inv hw).pow (n - j))
  have hR : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => sharp (lowerPart n (f q)) q.1) (w, t) := by
    simp only [StationaryPhasePolynomial.sharp_lowerPart_eq_sum]
    apply ContDiffAt.sum
    intro j _
    exact (((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp (w, t) (hc j))).mul
      (contDiffAt_fst.pow (n - j))
  exact (hA.add hL).add hR
theorem phase_time_deriv_eq_displacement {n : ℕ} {s w : ℂ} {t₀ t : ℝ} {α : ℝ → Shape ι}
    (h : DifferentiableAt ℝ (fun u => exponent (α u) w) t) :
    deriv (fun u => phase n s α (w, u)) t =
      deriv (fun u => PhysicalPhaseComparator.phaseDisplacement α t₀ u w) t := by
  have hL := ((hasDerivAt_const t ((n : ℂ) * Complex.log (w / s))).fun_add h.hasDerivAt).const_mul (-I)
  have hR := (h.hasDerivAt.sub_const (exponent (α t₀) w)).const_mul (-I)
  have hd := hL.deriv
  simp only [zero_add] at hd
  exact hd.trans hR.deriv.symm
end Krzyz.StationaryAtomicJoint
end Replay_StationaryAtomicJoint
noncomputable section Replay_StationaryJointTimeJets
namespace Krzyz.StationaryJointTimeJets
open Filter Set
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def directional (v : E) (f : E → ℂ) (p : E) : ℂ := fderiv ℝ f p v
def normalizedTime (time : E) (φ f : E → ℂ) (p : E) : ℂ :=
  directional time f p / directional time φ p
theorem partial_smooth {v p : E} {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (directional v f) p :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const
theorem partial_congr {U : Set E} (hU : IsOpen U) {v p : E} (hp : p ∈ U)
    {f g : E → ℂ} (h : EqOn f g U) : directional v f p = directional v g p := by
  have he : f =ᶠ[𝓝 p] g := by
    filter_upwards [hU.mem_nhds hp] with x hx using h hx
  exact congrArg (fun A : E →L[ℝ] ℂ => A v) he.fderiv_eq
theorem partial_mul {v p : E} {f g : E → ℂ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    directional v (fun x => f x * g x) p = directional v f p * g p + f p * directional v g p := by
  unfold directional
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring
theorem partial_commute {v w p : E} {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f p) :
    directional v (directional w f) p = directional w (directional v f) p := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have h₂ (a b : E) : directional a (directional b f) p = fderiv ℝ (fderiv ℝ f) p a b := by
    unfold directional
    rw [fderiv_clm_apply hdiff (differentiableAt_const b)]
    simp
  rw [h₂, h₂]
  have horder : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by
    simpa using (show (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) by decide)
  exact (hf.isSymmSndFDerivAt horder).eq _ _
theorem normalizedTime_smooth {time p : E} {φ f : E → ℂ}
    (hφ : ContDiffAt ℝ ∞ φ p) (hf : ContDiffAt ℝ ∞ f p) (ht : directional time φ p ≠ 0) :
    ContDiffAt ℝ ∞ (normalizedTime time φ f) p := by
  unfold normalizedTime
  simp only [div_eq_mul_inv]
  exact (partial_smooth hf).mul ((partial_smooth hφ).fun_inv ht)
theorem iterated_normalizedTime_smooth {time p : E} {φ f : E → ℂ}
    (hφ : ContDiffAt ℝ ∞ φ p) (hf : ContDiffAt ℝ ∞ f p) (ht : directional time φ p ≠ 0)
    (j : ℕ) : ContDiffAt ℝ ∞ ((normalizedTime time φ)^[j] f) p := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact normalizedTime_smooth hφ ih ht
theorem space_eq_phase_mul_normalized {space time p : E} {φ f : E → ℂ}
    (ht : directional time φ p ≠ 0)
    (h : directional space φ p * directional time f p = directional time φ p * directional space f p) :
    directional space f p = directional space φ p * normalizedTime time φ f p := by
  rw [normalizedTime, ← mul_div_assoc]
  exact (eq_div_iff ht).2 (by rw [mul_comm (directional space f p), ← h])
theorem normalizedTime_transport {U : Set E} (hU : IsOpen U)
    (space time : E) {φ f : E → ℂ}
    (hφ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ p) (hf : ∀ p ∈ U, ContDiffAt ℝ ∞ f p)
    (ht : ∀ p ∈ U, directional time φ p ≠ 0)
    (htransport : ∀ p ∈ U, directional space φ p * directional time f p = directional time φ p * directional space f p)
    {p : E} (hp : p ∈ U) :
    directional space φ p * directional time (normalizedTime time φ f) p =
      directional time φ p * directional space (normalizedTime time φ f) p := by
  let g := normalizedTime time φ f
  have hgs : DifferentiableAt ℝ g p := (normalizedTime_smooth (hφ p hp) (hf p hp) (ht p hp)).differentiableAt (by simp)
  have hZ : EqOn (directional space f) (fun x => directional space φ x * g x) U :=
    fun _ hx => space_eq_phase_mul_normalized (ht _ hx) (htransport _ hx)
  have hT : EqOn (directional time f) (fun x => directional time φ x * g x) U := by
    intro x hx
    dsimp [g, normalizedTime]
    rw [mul_comm (directional time φ x), div_mul_cancel₀ _ (ht x hx)]
  have h₁ := partial_congr (v := time) hU hp hZ
  have h₂ := partial_congr (v := space) hU hp hT
  rw [partial_mul ((partial_smooth (v := space) (hφ p hp)).differentiableAt (by simp)) hgs] at h₁
  rw [partial_mul ((partial_smooth (v := time) (hφ p hp)).differentiableAt (by simp)) hgs] at h₂
  have he := h₁.symm.trans ((partial_commute (hf p hp)).trans h₂)
  rw [partial_commute (v := time) (w := space) (hφ p hp)] at he
  exact add_left_cancel he
theorem phase_chain {U : Set E} (hU : IsOpen U) (space time : E) {φ f : E → ℂ}
    (hφ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ p) (hf : ∀ p ∈ U, ContDiffAt ℝ ∞ f p)
    (ht : ∀ p ∈ U, directional time φ p ≠ 0)
    (htransport : ∀ p ∈ U, directional space φ p * directional time f p = directional time φ p * directional space f p)
    (j : ℕ) {p : E} (hp : p ∈ U) :
    directional space ((normalizedTime time φ)^[j] f) p =
      directional space φ p * ((normalizedTime time φ)^[j + 1] f) p := by
  let J := normalizedTime time φ
  have h_iter (k : ℕ) :
      (∀ x ∈ U, ContDiffAt ℝ ∞ (J^[k] f) x) ∧
      (∀ x ∈ U, directional space φ x * directional time (J^[k] f) x =
        directional time φ x * directional space (J^[k] f) x) := by
    induction k with
    | zero => exact ⟨hf, htransport⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨fun x hx => normalizedTime_smooth (hφ x hx) (ih.1 x hx) (ht x hx),
        fun x hx => normalizedTime_transport hU space time hφ ih.1 ht ih.2 hx⟩
  change directional space (J^[j] f) p = directional space φ p * (J^[j + 1] f) p
  rw [Function.iterate_succ_apply']
  exact space_eq_phase_mul_normalized (ht p hp) ((h_iter j).2 p hp)
theorem phase_chain_at_closure {U : Set E} (hU : IsOpen U) (space time : E) {φ f : E → ℂ}
    (hφ : ∀ x ∈ U, ContDiffAt ℝ ∞ φ x) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (ht : ∀ x ∈ U, directional time φ x ≠ 0)
    (htransport : ∀ x ∈ U, directional space φ x * directional time f x =
      directional time φ x * directional space f x)
    (j : ℕ) {p : E} (hp : p ∈ closure U) (hφp : ContDiffAt ℝ ∞ φ p) (hfp : ContDiffAt ℝ ∞ f p)
    (htp : directional time φ p ≠ 0) : directional space ((normalizedTime time φ)^[j] f) p =
      directional space φ p * ((normalizedTime time φ)^[j + 1] f) p := by
  let L := directional space ((normalizedTime time φ)^[j] f)
  let R : E → ℂ := fun x => directional space φ x * ((normalizedTime time φ)^[j + 1] f) x
  have hL : ContinuousAt L p :=
    (partial_smooth (iterated_normalizedTime_smooth hφp hfp htp j)).continuousAt
  have hR : ContinuousAt R p :=
    ((partial_smooth hφp).mul (iterated_normalizedTime_smooth hφp hfp htp (j + 1))).continuousAt
  haveI : NeBot (𝓝[U] p) := mem_closure_iff_nhdsWithin_neBot.mp hp
  have he : L =ᶠ[𝓝[U] p] R := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact phase_chain hU space time hφ hf ht htransport j hx
  exact tendsto_nhds_unique (hL.continuousWithinAt.congr' he) hR.continuousWithinAt
theorem time_preserves_spatial_complex {U : Set E} (hU : IsOpen U)
    (realDir imagDir time : E) {f : E → ℂ} (hf : ∀ p ∈ U, ContDiffAt ℝ ∞ f p)
    (hcomplex : ∀ p ∈ U, directional imagDir f p = Complex.I * directional realDir f p)
    {p : E} (hp : p ∈ U) : directional imagDir (directional time f) p =
      Complex.I * directional realDir (directional time f) p := by
  have he := partial_congr (v := time) hU hp (f := directional imagDir f)
    (g := fun x => Complex.I * directional realDir f x) hcomplex
  rw [partial_mul (differentiableAt_const (Complex.I : ℂ))
    ((partial_smooth (v := realDir) (hf p hp)).differentiableAt (by simp))] at he
  have hconst : directional time (fun _ : E => Complex.I) p = 0 := by simp [directional]
  rw [hconst, zero_mul, zero_add, partial_commute (v := time) (w := imagDir) (hf p hp),
    partial_commute (v := time) (w := realDir) (hf p hp)] at he
  exact he
theorem iterated_spatial_complex {U : Set E} (hU : IsOpen U) (realDir imagDir time : E)
    {φ f : E → ℂ} (hφ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ p) (hf : ∀ p ∈ U, ContDiffAt ℝ ∞ f p)
    (ht : ∀ p ∈ U, directional time φ p ≠ 0)
    (hφc : ∀ p ∈ U, directional imagDir φ p = Complex.I * directional realDir φ p)
    (hfc : ∀ p ∈ U, directional imagDir f p = Complex.I * directional realDir f p)
    (j : ℕ) : ∀ p ∈ U, directional imagDir ((normalizedTime time φ)^[j] f) p =
      Complex.I * directional realDir ((normalizedTime time φ)^[j] f) p := by
  induction j with
  | zero => exact hfc
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    intro p hp
    let g := (normalizedTime time φ)^[j] f
    let q := normalizedTime time φ g
    have hgs (x : E) (hx : x ∈ U) : ContDiffAt ℝ ∞ g x :=
      iterated_normalizedTime_smooth (hφ x hx) (hf x hx) (ht x hx) j
    have hprod : EqOn (directional time g) (fun x => directional time φ x * q x) U := by
      intro x hx
      dsimp [q, normalizedTime]
      rw [mul_comm (directional time φ x), div_mul_cancel₀ _ (ht x hx)]
    have hd := (normalizedTime_smooth (hφ p hp) (hgs p hp) (ht p hp)).differentiableAt (by simp)
    have htφ := (partial_smooth (v := time) (hφ p hp)).differentiableAt (by simp)
    have hR := partial_congr (v := realDir) hU hp hprod
    have hI := partial_congr (v := imagDir) hU hp hprod
    rw [partial_mul htφ hd] at hR hI
    rw [time_preserves_spatial_complex hU realDir imagDir time hgs ih hp,
      time_preserves_spatial_complex hU realDir imagDir time hφ hφc hp] at hI
    change directional imagDir q p = Complex.I * directional realDir q p
    apply mul_left_cancel₀ (ht p hp)
    linear_combination Complex.I * hR - hI
end Krzyz.StationaryJointTimeJets
end Replay_StationaryJointTimeJets
noncomputable section Replay_StationaryJointSpatial
namespace Krzyz.StationaryJointSpatial
open Complex Set Filter StationaryJointTimeJets
open scoped ContDiff Topology
theorem slice_fderiv {F : ℂ × ℝ → ℂ} {w : ℂ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (w, t)) :
    HasFDerivAt (fun z : ℂ => F (z, t))
      ((fderiv ℝ F (w, t)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) w := by
  let E := ContinuousLinearMap.inl ℝ ℂ ℝ
  have he : HasFDerivAt (fun z : ℂ => (z, t)) E w := by
    simpa [E] using E.hasFDerivAt.add_const (0, t)
  exact hF.hasFDerivAt.comp w he
theorem spatial_complex_of_slice_differentiable {F : ℂ × ℝ → ℂ} {w : ℂ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (w, t)) (hs : DifferentiableAt ℂ (fun z => F (z, t)) w) :
    directional (I, 0) F (w, t) = I * directional (1, 0) F (w, t) := by
  have hR := (slice_fderiv hF).fderiv
  have hC := (hs.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  have hEq := hR.symm.trans hC
  have h₁ := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) hEq
  have hI := congrArg (fun L : ℂ →L[ℝ] ℂ => L I) hEq
  change directional (1, 0) F (w, t) = 1 * deriv (fun z => F (z, t)) w at h₁
  change directional (I, 0) F (w, t) = I * deriv (fun z => F (z, t)) w at hI
  rw [hI, h₁, one_mul]
theorem hasDerivAt_slice_of_spatial_complex {F : ℂ × ℝ → ℂ} {w : ℂ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (w, t))
    (hC : directional (I, 0) F (w, t) = I * directional (1, 0) F (w, t)) :
    HasDerivAt (fun z => F (z, t)) (directional (1, 0) F (w, t)) w := by
  let a := directional (1, 0) F (w, t)
  let L := ContinuousLinearMap.toSpanSingleton ℂ a
  have hEq : L.restrictScalars ℝ = (fderiv ℝ F (w, t)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ) := by
    apply ContinuousLinearMap.ext
    intro u
    have hu : ((u, 0) : ℂ × ℝ) = u.re • ((1, 0) : ℂ × ℝ) + u.im • ((I, 0) : ℂ × ℝ) := by
      apply Prod.ext
      · change u = (u.re : ℂ) * 1 + u.im * I
        exact (Complex.re_add_im u).symm.trans (by rw [mul_one])
      · simp
    change u * a = fderiv ℝ F (w, t) (u, 0)
    rw [hu, map_add, map_smul, map_smul]
    change u * a = u.re • a + u.im • directional (I, 0) F (w, t)
    rw [hC, Complex.real_smul, Complex.real_smul]
    calc
      _ = ((u.re : ℂ) + u.im * I) * a := by rw [Complex.re_add_im]
      _ = _ := by ring
  have h := (hasFDerivAt_of_restrictScalars ℝ (slice_fderiv hF) hEq).hasDerivAt
  simpa only [L, ContinuousLinearMap.toSpanSingleton_apply_one] using h
theorem spatial_direction_eq_deriv {F : ℂ × ℝ → ℂ} {w : ℂ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (w, t)) (hs : DifferentiableAt ℂ (fun z => F (z, t)) w) :
    directional (1, 0) F (w, t) = deriv (fun z => F (z, t)) w :=
  (hasDerivAt_slice_of_spatial_complex hF (spatial_complex_of_slice_differentiable hF hs)).deriv.symm
theorem time_direction_eq_deriv {F : ℂ × ℝ → ℂ} {w : ℂ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (w, t)) :
    directional (0, 1) F (w, t) = deriv (fun s => F (w, s)) t := by
  let E := ContinuousLinearMap.inr ℝ ℂ ℝ
  have he : HasFDerivAt (fun s : ℝ => (w, s)) E t := by
    simpa [E] using E.hasFDerivAt.add_const (w, 0)
  have h := (hF.hasFDerivAt.comp t he).hasDerivAt.deriv.symm
  exact h
theorem slice_phase_chain_at_closure {Ω U : Set (ℂ × ℝ)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hsub : U ⊆ Ω) {φ F : ℂ × ℝ → ℂ}
    (hφ : ∀ p ∈ Ω, ContDiffAt ℝ ∞ φ p) (hF : ∀ p ∈ Ω, ContDiffAt ℝ ∞ F p)
    (ht : ∀ p ∈ Ω, directional (0, 1) φ p ≠ 0)
    (hφS : ∀ p ∈ Ω, DifferentiableAt ℂ (fun z => φ (z, p.2)) p.1)
    (hFS : ∀ p ∈ Ω, DifferentiableAt ℂ (fun z => F (z, p.2)) p.1)
    (htransport : ∀ p ∈ U, directional (1, 0) φ p * directional (0, 1) F p =
      directional (0, 1) φ p * directional (1, 0) F p)
    {w : ℂ} {t : ℝ} (hp : (w, t) ∈ Ω) (hcl : (w, t) ∈ closure U) (j : ℕ) :
    deriv (fun z => ((normalizedTime (0, 1) φ)^[j] F) (z, t)) w =
      deriv (fun z => φ (z, t)) w * ((normalizedTime (0, 1) φ)^[j + 1] F) (w, t) := by
  have hφc (p : ℂ × ℝ) (h : p ∈ Ω) : directional (I, 0) φ p = I * directional (1, 0) φ p :=
    spatial_complex_of_slice_differentiable ((hφ p h).differentiableAt (by simp)) (hφS p h)
  have hFc (p : ℂ × ℝ) (h : p ∈ Ω) : directional (I, 0) F p = I * directional (1, 0) F p :=
    spatial_complex_of_slice_differentiable ((hF p h).differentiableAt (by simp)) (hFS p h)
  have hJ := iterated_normalizedTime_smooth (hφ _ hp) (hF _ hp) (ht _ hp) j
  have hjc := iterated_spatial_complex hΩ (1, 0) (I, 0) (0, 1) hφ hF ht hφc hFc j _ hp
  rw [(hasDerivAt_slice_of_spatial_complex (hJ.differentiableAt (by simp)) hjc).deriv,
    (hasDerivAt_slice_of_spatial_complex ((hφ _ hp).differentiableAt (by simp)) (hφc _ hp)).deriv]
  exact phase_chain_at_closure hU (1, 0) (0, 1) (fun x hx => hφ x (hsub hx))
    (fun x hx => hF x (hsub hx)) (fun x hx => ht x (hsub hx)) htransport j hcl
    (hφ _ hp) (hF _ hp) (ht _ hp)
theorem analytic_normalized_slice {Ω : Set (ℂ × ℝ)} (hΩ : IsOpen Ω)
    {φ F : ℂ × ℝ → ℂ}
    (hφ : ∀ p ∈ Ω, ContDiffAt ℝ ∞ φ p) (hF : ∀ p ∈ Ω, ContDiffAt ℝ ∞ F p)
    (ht : ∀ p ∈ Ω, directional (0, 1) φ p ≠ 0)
    (hφS : ∀ p ∈ Ω, DifferentiableAt ℂ (fun z => φ (z, p.2)) p.1)
    (hFS : ∀ p ∈ Ω, DifferentiableAt ℂ (fun z => F (z, p.2)) p.1)
    {w : ℂ} {t : ℝ} (hp : (w,t) ∈ Ω) (j : ℕ) :
    AnalyticAt ℂ (fun z => ((normalizedTime (0,1) φ)^[j] F) (z,t)) w := by
  rw [analyticAt_iff_eventually_differentiableAt]
  have hφc (p : ℂ × ℝ) (h : p ∈ Ω) : directional (I,0) φ p = I * directional (1,0) φ p :=
    spatial_complex_of_slice_differentiable ((hφ p h).differentiableAt (by simp)) (hφS p h)
  have hFc (p : ℂ × ℝ) (h : p ∈ Ω) : directional (I,0) F p = I * directional (1,0) F p :=
    spatial_complex_of_slice_differentiable ((hF p h).differentiableAt (by simp)) (hFS p h)
  have hslice : Tendsto (fun z : ℂ => (z,t)) (𝓝 w) (𝓝 (w,t)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hNear : ∀ᶠ z in 𝓝 w, (z,t) ∈ Ω := hslice (hΩ.mem_nhds hp)
  filter_upwards [hNear] with z hz
  have hJ := iterated_normalizedTime_smooth (hφ _ hz) (hF _ hz) (ht _ hz) j
  have hjc := iterated_spatial_complex hΩ (1,0) (I,0) (0,1) hφ hF ht hφc hFc j _ hz
  exact (hasDerivAt_slice_of_spatial_complex (hJ.differentiableAt (by simp)) hjc).differentiableAt
end Krzyz.StationaryJointSpatial
end Replay_StationaryJointSpatial
noncomputable section Replay_StationaryActualTimeChain
namespace Krzyz.StationaryActualTimeChain
open Complex Filter Metric Set AtomMotion ContourAtomMotion ContourReflection
open PhysicalCubic PhysicalPhaseComparator StationaryJointTimeJets StationaryJointSpatial
open scoped ContDiff Topology
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 500000 in
theorem exists_initial_chain_on_maximum_path
    (P : PairedPath ι Unit) {s : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hs : s = (P.C ()).center) (hm : P.mark () = fun _ => 1)
    (hRef : ∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
      reflect z ∉ closedBall (P.C ()).center (P.C ()).radius)
    (hFlow : ∀ t ∈ Icc 0 δ, t ∈ P.T ∧ (∀ i, 0 < (P.α t).2 i) ∧
      (∀ z ∈ closedBall (P.C ()).center (P.C ()).radius,
        ∀ i, site ((P.α t).1 i) ≠ z) ∧
      NormalizedGlobalMaximizer P.n (diskFunction (P.α t)))
    (hz : phaseDeriv P.n (P.α 0) s = 0) :
    ∃ G : ℕ → ℂ → ℂ,
      G 0 = StationaryPhasePolynomial.variation P.n (P.α 0) ∧
      (∀ j, AnalyticAt ℂ (G j) s) ∧
      ∀ j, deriv (G j) =ᶠ[𝓝 s] fun w =>
        deriv (fun z => StationaryAtomicJoint.phase P.n s P.α (z,0)) w * G (j+1) w := by
  let φ := StationaryAtomicJoint.phase P.n s P.α
  let F := StationaryAtomicJoint.variation P.n P.α
  have hsB : s ∈ ball (P.C ()).center (P.C ()).radius := by
    rw [hs]
    exact mem_ball_self (P.pos ())
  have hsC := ball_subset_closedBall hsB
  have hs0 : s ≠ 0 := fun e => P.omitZero () (e ▸ hsC)
  have ⟨h0, _, ha0, _⟩ := hFlow 0 ⟨le_rfl,hδ.le⟩
  have ha : ∀ i, site ((P.α 0).1 i) ≠ s := ha0 s hsC
  have hα0 := P.smooth.contDiffAt (P.timeOpen.mem_nhds h0)
  have hslit0 : s / s ∈ slitPlane := by rw [div_self hs0]; exact one_mem_slitPlane
  have hφ0 : ContDiffAt ℝ ∞ φ (s,0) :=
    StationaryAtomicJoint.phase_joint_smooth hα0 hslit0 ha
  have hφt0 : directional (0,1) φ (s,0) = -1 := by
    rw [time_direction_eq_deriv (hφ0.differentiableAt (by simp))]
    change deriv (fun t => StationaryAtomicJoint.phase P.n s P.α (s,t)) 0 = _
    rw [StationaryAtomicJoint.phase_time_deriv_eq_displacement (t₀ := 0)
      (hasDerivAt_exponent_off_sites (P.ode 0 h0) ha).differentiableAt]
    exact (StationaryPhaseFlow.phase_displacement_deriv_at_mark_one_zero
      (t₀ := 0) P h0 hm hsB (hRef s hsC) ha hz).deriv
  have hAngularUnit : ∀ᶠ q in 𝓝 (s, (0 : ℝ)), directional (0,1) φ q ≠ 0 := by
    have hC : ContDiffAt ℝ ∞ (directional (0,1) φ) (s,0) :=
      (hφ0.fderiv_right (by simp)).clm_apply contDiffAt_const
    exact hC.continuousAt.eventually_ne (by rw [hφt0]; exact neg_ne_zero.mpr one_ne_zero)
  have hFst : Tendsto (Prod.fst : ℂ × ℝ → ℂ) (𝓝 (s,0)) (𝓝 s) :=
    continuous_fst.continuousAt
  have hSnd : Tendsto (Prod.snd : ℂ × ℝ → ℝ) (𝓝 (s,0)) (𝓝 0) :=
    continuous_snd.continuousAt
  have hSlit : ∀ᶠ q : ℂ × ℝ in 𝓝 (s,0), q.1 / s ∈ slitPlane :=
    hFst (((continuous_id.div_const s).continuousAt : Tendsto (fun z : ℂ => z/s)
      (𝓝 s) (𝓝 (s/s))) (isOpen_slitPlane.mem_nhds hslit0))
  have hPole : ∀ᶠ q : ℂ × ℝ in 𝓝 (s,0), ∀ i, site ((P.α q.2).1 i) ≠ q.1 := by
    apply eventually_all.mpr
    intro i
    have hc : ContinuousAt (fun q : ℂ × ℝ => P.α q.2) (s,0) :=
      hα0.continuousAt.comp (f := Prod.snd) continuous_snd.continuousAt
    have ht : ContinuousAt (fun q : ℂ × ℝ => site ((P.α q.2).1 i)) (s,0) := by
      change ContinuousAt (fun q : ℂ × ℝ => exp (((P.α q.2).1 i : ℂ)*I)) (s,0)
      fun_prop
    exact (ht.sub continuous_fst.continuousAt).eventually_ne (sub_ne_zero.mpr (ha i)) |>.mono
      (fun _ h => sub_ne_zero.mp h)
  have hInterior : ∀ᶠ q : ℂ × ℝ in 𝓝 (s,0), q.1 ∈ ball (P.C ()).center (P.C ()).radius :=
    hFst (isOpen_ball.mem_nhds hsB)
  have hTime : ∀ᶠ q : ℂ × ℝ in 𝓝 (s,0), q.2 ∈ P.T :=
    hSnd (P.timeOpen.mem_nhds h0)
  have hNonzero : ∀ᶠ q : ℂ × ℝ in 𝓝 (s,0), q.1 ≠ 0 :=
    hFst (eventually_ne_nhds hs0)
  have hData := hInterior.and (hTime.and (hSlit.and (hNonzero.and (hPole.and hAngularUnit))))
  obtain ⟨ε,hε,hεData⟩ := Metric.mem_nhds_iff.mp hData
  let r := min ε δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrMin : r ≤ min ε δ := by
    dsimp [r]
    linarith [le_min hε.le hδ.le]
  have hrε : r ≤ ε := hrMin.trans (min_le_left _ _)
  have hrδ : r ≤ δ := hrMin.trans (min_le_right _ _)
  let Ω := ball s r ×ˢ ball (0 : ℝ) r
  let U := ball s r ×ˢ Ioo 0 r
  have hΩ : IsOpen Ω := isOpen_ball.prod isOpen_ball
  have hU : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have hsub : U ⊆ Ω := by
    intro q hq
    refine ⟨hq.1,?_⟩
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hq.2.1]
    exact hq.2.2
  have data (q : ℂ × ℝ) (hq : q ∈ Ω) :
      q.1 ∈ ball (P.C ()).center (P.C ()).radius ∧ q.2 ∈ P.T ∧
      q.1 / s ∈ slitPlane ∧ q.1 ≠ 0 ∧ (∀ i,site ((P.α q.2).1 i) ≠ q.1) ∧
      directional (0,1) φ q ≠ 0 := by
    apply hεData
    exact ball_subset_ball hrε (by rw [← ball_prod_same]; exact hq)
  have hφ (q : ℂ × ℝ) (hq : q ∈ Ω) : ContDiffAt ℝ ∞ φ q :=
    StationaryAtomicJoint.phase_joint_smooth (P.smooth.contDiffAt (P.timeOpen.mem_nhds (data q hq).2.1))
      (data q hq).2.2.1 (data q hq).2.2.2.2.1
  have hF (q : ℂ × ℝ) (hq : q ∈ Ω) : ContDiffAt ℝ ∞ F q :=
    StationaryAtomicJoint.variation_joint_smooth
      (P.smooth.contDiffAt (P.timeOpen.mem_nhds (data q hq).2.1)) (data q hq).2.2.2.1
  have htφ (q : ℂ × ℝ) (hq : q ∈ Ω) : directional (0,1) φ q ≠ 0 :=
    (data q hq).2.2.2.2.2
  have hφS (q : ℂ × ℝ) (hq : q ∈ Ω) : DifferentiableAt ℂ (fun z => φ (z,q.2)) q.1 :=
    StationaryAtomicJoint.phase_slice_differentiable (data q hq).2.2.1 (data q hq).2.2.2.2.1
  have hFS (q : ℂ × ℝ) (hq : q ∈ Ω) : DifferentiableAt ℂ (fun z => F (z,q.2)) q.1 :=
    StationaryAtomicJoint.variation_slice_differentiable (data q hq).2.2.2.1
  have htransport (q : ℂ × ℝ) (hq : q ∈ U) :
      directional (1,0) φ q * directional (0,1) F q =
        directional (0,1) φ q * directional (1,0) F q := by
    obtain ⟨w,t⟩ := q
    have hΩq := hsub hq
    have hd₀ := data (w,t) hΩq
    have ht : t ∈ Ioo 0 δ := ⟨hq.2.1,hq.2.2.trans_le hrδ⟩
    have hPath (u : ℝ) (hu : u ∈ Ioo 0 δ) :
        u ∈ P.T ∧ (∀ i,0 < (P.α u).2 i) ∧
        (∀ z ∈ closedBall (P.C ()).center (P.C ()).radius, ∀ i,site ((P.α u).1 i) ≠ z) ∧
        NormalizedGlobalMaximizer P.n (diskFunction (P.α u)) := hFlow u (Ioo_subset_Icc_self hu)
    have hEq := MixedContourMaximizer.stationary_transport_on_normalized_interval
      (t₀ := 0) P ht hRef hPath hd₀.1
    have hsp : (I*w/(P.n:ℂ)) * deriv (fun z => φ (z,t)) w = phaseDeriv P.n (P.α t) w :=
      StationaryAtomicJoint.phase_slice_angular_deriv P.hn hs0 hd₀.2.2.2.1 hd₀.2.2.1 hd₀.2.2.2.2.1
    have htime : deriv (fun u => φ (w,u)) t =
        deriv (fun u => phaseDisplacement P.α 0 u w) t :=
      StationaryAtomicJoint.phase_time_deriv_eq_displacement
        (hasDerivAt_exponent_off_sites (P.ode t hd₀.2.1) hd₀.2.2.2.2.1).differentiableAt
    have hφDiff : DifferentiableAt ℝ φ (w,t) := (hφ (w,t) hΩq).differentiableAt (by simp)
    have hFDiff : DifferentiableAt ℝ F (w,t) := (hF (w,t) hΩq).differentiableAt (by simp)
    have hφw : directional (1,0) φ (w,t) = deriv (fun z => φ (z,t)) w :=
      spatial_direction_eq_deriv hφDiff (hφS (w,t) hΩq)
    have hFw : directional (1,0) F (w,t) = deriv (fun z => F (z,t)) w :=
      spatial_direction_eq_deriv hFDiff (hFS (w,t) hΩq)
    have hφt : directional (0,1) φ (w,t) = deriv (fun u => φ (w,u)) t :=
      time_direction_eq_deriv hφDiff
    have hFt : directional (0,1) F (w,t) = deriv (fun u => F (w,u)) t :=
      time_direction_eq_deriv hFDiff
    rw [hφw,hFw,hφt,htime,hFt]
    apply mul_left_cancel₀ (div_ne_zero (mul_ne_zero I_ne_zero hd₀.2.2.2.1)
      (Nat.cast_ne_zero.mpr P.hn))
    change phaseDeriv P.n (P.α t) w * deriv (fun u => F (w,u)) t =
      deriv (fun u => phaseDisplacement P.α 0 u w) t *
        ((I*w/(P.n:ℂ)) * deriv (fun z => F (z,t)) w) at hEq
    rw [← hsp] at hEq
    linear_combination hEq
  let G (j : ℕ) (z : ℂ) := ((normalizedTime (0,1) φ)^[j] F) (z,0)
  have hp₀ : (s, (0 : ℝ)) ∈ Ω := ⟨mem_ball_self hr,mem_ball_self hr⟩
  refine ⟨G,rfl,fun j => analytic_normalized_slice hΩ hφ hF htφ hφS hFS hp₀ j,?_⟩
  intro j
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr : s ∈ ball s r)] with z hz
  have hp : (z,(0:ℝ)) ∈ Ω := ⟨hz,mem_ball_self hr⟩
  have hcl : (z,(0:ℝ)) ∈ closure U := by
    rw [show U = ball s r ×ˢ Ioo 0 r from rfl,closure_prod_eq,closure_Ioo hr.ne]
    exact ⟨subset_closure hz,⟨le_rfl,hr.le⟩⟩
  exact slice_phase_chain_at_closure hΩ hU hsub hφ hF htφ hφS hFS htransport hp hcl j
theorem exists_initial_chain_from_off_unit_zero [Nonempty ι]
    {n : ℕ} (hn : n ≠ 0) {f : ℂ → ℂ}
    (hf : NormalizedGlobalMaximizer n f) (p : Shape ι)
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    (hRep : EqOn f (diskFunction p) disk)
    {s : ℂ} (hZero : phaseDeriv n p s = 0) (hNorm : ‖s‖ ≠ 1) :
    ∃ G : ℕ → ℂ → ℂ,
      G 0 = StationaryPhasePolynomial.variation n p ∧
      (∀ j, AnalyticAt ℂ (G j) s) ∧
      ∀ j, deriv (G j) =ᶠ[𝓝 s] fun w =>
        deriv (fun z => StationaryAtomicJoint.phase n s (fun _ => p) (z,0)) w * G (j+1) w := by
  obtain ⟨P,hN,hP,hS,hM,hRef,δ,hδ,hFlow⟩ :=
    MixedContourMaximizer.exists_normalized_maximum_path_from_off_unit_zero
      hn hf p hMass hSite hRep hZero hNorm
  have hFlow' (t : ℝ) (ht : t ∈ Icc 0 δ) : t ∈ P.T ∧ (∀ i,0 < (P.α t).2 i) ∧
      (∀ z ∈ closedBall (P.C ()).center (P.C ()).radius, ∀ i,site ((P.α t).1 i) ≠ z) ∧
      NormalizedGlobalMaximizer P.n (diskFunction (P.α t)) := by
    obtain ⟨htP,hm,_,ha,hMax,_⟩ := hFlow t ht
    exact ⟨htP,hm,ha,by simpa only [hN] using hMax⟩
  obtain ⟨G,hG,hAn,hCh⟩ := exists_initial_chain_on_maximum_path P hδ hS.symm hM hRef hFlow'
    (by simpa only [hN,hP] using hZero)
  have hPh : (fun z => StationaryAtomicJoint.phase P.n s P.α (z,0)) =
      (fun z => StationaryAtomicJoint.phase n s (fun _ => p) (z,0)) := by
    funext z
    simp only [StationaryAtomicJoint.phase,hN,hP]
  exact ⟨G,by simpa only [hN,hP] using hG,hAn,fun j => by simpa only [hPh] using hCh j⟩
end Krzyz.StationaryActualTimeChain
end Replay_StationaryActualTimeChain
noncomputable section Replay_StationaryDeckBounds
namespace Krzyz.StationaryDeckBounds
open Set Polynomial
open scoped Polynomial
theorem eqOn_of_fixed_ratio_relation
    {α : Type*} [TopologicalSpace α] {S : Set α} (hS : IsPreconnected S)
    {u v : α → ℂ} {s : α} (hs : s ∈ S) (hvs : v s = u s)
    (hC : ContinuousOn (fun z => v z / u z) S)
    (h0 : ∀ z ∈ S, u z ≠ 0) {P : ℂ[X]} (hP : P ≠ 0)
    (hroot : ∀ z ∈ S, P.IsRoot (v z / u z)) :
    EqOn v u S := by
  let T : Set ℂ := (fun z => v z / u z) '' S
  have hT : IsPreconnected T := hS.image _ hC
  have hfinite : T.Finite := by
    apply P.roots.toFinset.finite_toSet.subset
    rintro x ⟨z, hz, rfl⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots hP).2 (hroot z hz))
  have hOne : (1 : ℂ) ∈ T := ⟨s, hs, by
    change v s / u s = 1
    rw [hvs, div_self (h0 s hs)]⟩
  intro z hz
  have hzT : v z / u z ∈ T := ⟨z, hz, rfl⟩
  have he : v z / u z = 1 := by
    by_contra hn
    exact (hT.infinite_of_nontrivial ⟨_, hzT, _, hOne, hn⟩) hfinite
  simpa only [one_mul] using (div_eq_iff (h0 z hz)).mp he
end Krzyz.StationaryDeckBounds
end Replay_StationaryDeckBounds
noncomputable section Replay_StationaryDeckResultant
namespace Krzyz.StationaryDeckResultant
open Polynomial Set
open scoped Polynomial
def forwardConstraint (n : ℕ) (P : ℂ[X]) : Polynomial (ℂ[X]) :=
  ∑ j ∈ Finset.range (n + 1), monomial j (C (P.coeff j) * (X ^ j - 1))
def inverseConstraint (n : ℕ) (Q : ℂ[X]) : Polynomial (ℂ[X]) :=
  ∑ j ∈ Finset.range (n + 1), monomial (n - j) (C (Q.coeff j) * (X ^ (n - j) - X ^ n))
theorem forwardDegree (n : ℕ) (P : ℂ[X]) : (forwardConstraint n P).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [forwardConstraint, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j hj
  have h := Finset.mem_range.mp hj
  exact coeff_monomial_of_ne _ (by omega)
theorem inverseDegree (n : ℕ) (Q : ℂ[X]) : (inverseConstraint n Q).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [inverseConstraint, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  exact coeff_monomial_of_ne _ (by omega)
theorem forwardAtZero {n : ℕ} (hn : 0 < n) (P : ℂ[X]) :
    ((forwardConstraint n P).map (evalRingHom 0)).coeff n = -P.coeff n := by
  rw [coeff_map, forwardConstraint, finsetSum_coeff, Finset.sum_eq_single n]
  · simp [hn.ne']
  · intro j _ hj
    exact coeff_monomial_of_ne _ hj.symm
  · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
theorem inverseAtZero {n : ℕ} (hn : 0 < n) (Q : ℂ[X]) :
    (inverseConstraint n Q).map (evalRingHom 0) = C (Q.coeff n) := by
  rw [inverseConstraint, Polynomial.map_sum, Finset.sum_eq_single n]
  · simp [hn.ne']
  · intro j hj hjn
    have h := Finset.mem_range.mp hj
    have hd : n - j ≠ 0 := by omega
    simp [map_monomial, hd, hn.ne']
  · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
theorem evalForward {n : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ n) (t w : ℂ) :
    ((forwardConstraint n P).map (evalRingHom t)).eval w = P.eval (t * w) - P.eval w := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP) (t * w),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP) w, ← Finset.sum_sub_distrib]
  simp only [forwardConstraint, Polynomial.map_sum, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_monomial, eval_monomial, coe_evalRingHom, eval_mul, eval_C, eval_sub, eval_pow, eval_X,
    eval_one, mul_pow]
  ring
theorem pow_mul_invPow {w : ℂ} (hw : w ≠ 0) {n j : ℕ} (h : j ≤ n) :
    w ^ n * (w⁻¹) ^ j = w ^ (n - j) := by
  calc
    _ = (w ^ (n - j) * w ^ j) * (w⁻¹) ^ j := by rw [← pow_add, Nat.sub_add_cancel h]
    _ = _ := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hw, one_pow, mul_one]
theorem evalInverse {n : ℕ} {Q : ℂ[X]} (hQ : Q.natDegree ≤ n) {t w : ℂ}
    (ht : t ≠ 0) (hw : w ≠ 0) :
    ((inverseConstraint n Q).map (evalRingHom t)).eval w =
      (t * w) ^ n * (Q.eval (t * w)⁻¹ - Q.eval w⁻¹) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ) (t * w)⁻¹,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ) w⁻¹,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [inverseConstraint, Polynomial.map_sum, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h₁ := pow_mul_invPow (mul_ne_zero ht hw) hjn
  have h₂ := pow_mul_invPow hw hjn
  simp only [map_monomial, eval_monomial, coe_evalRingHom, eval_mul, eval_C, eval_sub, eval_pow, eval_X]
  calc
    _ = Q.coeff j * ((t * w) ^ (n - j) - t ^ n * w ^ (n - j)) := by rw [mul_pow]; ring
    _ = Q.coeff j * ((t * w) ^ n * ((t * w)⁻¹) ^ j - t ^ n * (w ^ n * (w⁻¹) ^ j)) := by
      rw [h₁, h₂]
    _ = _ := by rw [mul_pow t w n]; ring
theorem exists_ratio_polynomial {n : ℕ} (hn : 0 < n) {P Q : ℂ[X]}
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n) (hpn : P.coeff n ≠ 0) (hqn : Q.coeff n ≠ 0) :
    ∃ R : ℂ[X], R ≠ 0 ∧ ∀ {w v : ℂ}, w ≠ 0 → v ≠ 0 →
      P.eval v = P.eval w → Q.eval v⁻¹ = Q.eval w⁻¹ → R.IsRoot (v / w) := by
  let F := forwardConstraint n P
  let G := inverseConstraint n Q
  let R := Polynomial.resultant F G n n
  have hzero := Polynomial.resultant_map_map F G n n (evalRingHom (0 : ℂ))
  change Polynomial.resultant (F.map (evalRingHom 0)) (G.map (evalRingHom 0)) n n = R.eval 0 at hzero
  rw [show G.map (evalRingHom 0) = C (Q.coeff n) from inverseAtZero hn Q,
    resultant_C_right, show (F.map (evalRingHom 0)).coeff n = -P.coeff n from forwardAtZero hn P] at hzero
  have hR : R ≠ 0 := by
    intro he
    rw [he, eval_zero] at hzero
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hpn)) (pow_ne_zero _ hqn)) hzero
  refine ⟨R, hR, ?_⟩
  intro w v hw hv hfor hinv
  let t := v / w
  have ht : t ≠ 0 := div_ne_zero hv hw
  have htw : t * w = v := div_mul_cancel₀ v hw
  let E : Polynomial (ℂ[X]) →+* ℂ :=
    (evalRingHom w).comp (mapRingHom (evalRingHom t))
  have hF : E F = 0 := by
    change ((forwardConstraint n P).map (evalRingHom t)).eval w = 0
    rw [evalForward hP, htw, hfor, sub_self]
  have hG : E G = 0 := by
    change ((inverseConstraint n Q).map (evalRingHom t)).eval w = 0
    rw [evalInverse hQ ht hw, htw, hinv, sub_self, mul_zero]
  obtain ⟨A, B, _, _, hAB⟩ := exists_mul_add_mul_eq_C_resultant F G
    (forwardDegree n P) (inverseDegree n Q) (Or.inl hn.ne')
  have he := congrArg E hAB
  rw [map_add, map_mul, map_mul, hF, hG, zero_mul, zero_mul, add_zero] at he
  change R.eval t = 0
  have hC : E (C R) = R.eval t := by simp [E]
  exact hC.symm.trans he.symm
theorem eqOn_of_two_polynomial_invariants {n : ℕ} (hn : 0 < n) {P Q : ℂ[X]}
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n) (hpn : P.coeff n ≠ 0) (hqn : Q.coeff n ≠ 0)
    {α : Type*} [TopologicalSpace α] {U : Set α} (hU : IsPreconnected U)
    {u v : α → ℂ} {s : α} (hs : s ∈ U) (hvs : v s = u s)
    (hu : ContinuousOn u U) (hv : ContinuousOn v U)
    (hu0 : ∀ z ∈ U, u z ≠ 0) (hv0 : ∀ z ∈ U, v z ≠ 0)
    (hfor : ∀ z ∈ U, P.eval (v z) = P.eval (u z))
    (hinv : ∀ z ∈ U, Q.eval (v z)⁻¹ = Q.eval (u z)⁻¹) : EqOn v u U := by
  obtain ⟨R, hR, hroots⟩ := exists_ratio_polynomial hn hP hQ hpn hqn
  exact StationaryDeckBounds.eqOn_of_fixed_ratio_relation hU hs hvs
    (hv.div hu hu0) hu0 hR (fun z h => hroots (hu0 z h) (hv0 z h) (hfor z h) (hinv z h))
end Krzyz.StationaryDeckResultant
end Replay_StationaryDeckResultant
noncomputable section Replay_StationaryDeckFourier
namespace Krzyz.StationaryDeckFourier
open Complex Polynomial Set AtomMotion AtomicReflectedEvolution FourierDefectMotion SpatialCoefficientSplit
open scoped Polynomial ComplexConjugate
def modePolynomial (n : ℕ) (a : ℂ) (c : ℕ → ℂ) : ℂ[X] :=
  C a + ∑ j ∈ Finset.range n, monomial (n - j) (2 * c j)
theorem eval_modePolynomial (n : ℕ) (a : ℂ) (c : ℕ → ℂ) (w : ℂ) :
    (modePolynomial n a c).eval w = a + 2 * ∑ j ∈ Finset.range n, c j * w ^ (n - j) := by
  simp only [modePolynomial, eval_add, eval_C, eval_finsetSum, eval_monomial, mul_assoc, Finset.mul_sum]
theorem degree_modePolynomial (n : ℕ) (a : ℂ) (c : ℕ → ℂ) :
    (modePolynomial n a c).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [modePolynomial, coeff_add, coeff_C_of_ne_zero (by omega : k ≠ 0), zero_add, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  exact coeff_monomial_of_ne _ (by omega)
theorem coeff_top_modePolynomial {n : ℕ} (hn : 0 < n) (a : ℂ) (c : ℕ → ℂ) :
    (modePolynomial n a c).coeff n = 2 * c 0 := by
  rw [modePolynomial, coeff_add, coeff_C_of_ne_zero hn.ne', zero_add, finsetSum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro j hj hj₀
    have hjn := Finset.mem_range.mp hj
    exact coeff_monomial_of_ne _ (by omega)
  · exact fun h => (h (Finset.mem_range.mpr hn)).elim
theorem eqOn_of_fourier_invariants {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : 0 < n) (p : Shape ι) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    {α : Type*} [TopologicalSpace α] {U : Set α} (hU : IsPreconnected U) {u v : α → ℂ}
    {s : α} (hs : s ∈ U) (hvs : v s = u s) (hu : ContinuousOn u U) (hv : ContinuousOn v U)
    (hu0 : ∀ z ∈ U, u z ≠ 0) (hv0 : ∀ z ∈ U, v z ≠ 0)
    (hV : ∀ z ∈ U, StationaryPhasePolynomial.variation n p (v z) = StationaryPhasePolynomial.variation n p (u z))
    (hY : ∀ z ∈ U, Yspatial (lowerPart n (diskFunction p)) (v z) = Yspatial (lowerPart n (diskFunction p)) (u z)) :
    EqOn v u U := by
  let f := diskFunction p
  let L := lowerPart n f
  let a : ℂ := ((coeff n f).re : ℂ)
  let P := modePolynomial n a (fun j => conj (coeff j f))
  let Q := modePolynomial n a (coeff · f)
  have hI (w : ℂ) : I * Yspatial L w = sharp L w - L w := by
    rw [Yspatial, mul_comm I, div_mul_cancel₀ _ I_ne_zero]
  have hp (w : ℂ) : P.eval w = StationaryPhasePolynomial.variation n p w + I * Yspatial L w := by
    rw [hI]
    change P.eval w = a + L w + sharp L w + (sharp L w - L w)
    dsimp only [P]
    rw [eval_modePolynomial]
    change _ = a + L w + sharp (lowerPart n f) w + (sharp (lowerPart n f) w - L w)
    rw [StationaryPhasePolynomial.sharp_lowerPart_eq_sum]
    ring
  have hq (w : ℂ) : Q.eval w⁻¹ = StationaryPhasePolynomial.variation n p w - I * Yspatial L w := by
    rw [hI]
    change Q.eval w⁻¹ = a + L w + sharp L w - (sharp L w - L w)
    dsimp only [Q]
    rw [eval_modePolynomial]
    change a + 2 * L w = _
    ring
  have hc : coeff 0 f ≠ 0 := by
    simpa [coeff] using (hMax.1.1.2 0 (by simp [disk])).1
  have hconj : conj (coeff 0 f) ≠ 0 := by
    intro hz
    apply hc
    simpa only [Complex.conj_conj, map_zero] using congrArg conj hz
  have hpn : P.coeff n ≠ 0 := by
    dsimp only [P]
    rw [coeff_top_modePolynomial hn]
    exact mul_ne_zero two_ne_zero hconj
  have hqn : Q.coeff n ≠ 0 := by
    dsimp only [Q]
    rw [coeff_top_modePolynomial hn]
    exact mul_ne_zero two_ne_zero hc
  apply StationaryDeckResultant.eqOn_of_two_polynomial_invariants hn
    (degree_modePolynomial n a _) (degree_modePolynomial n a _) hpn hqn hU hs hvs hu hv hu0 hv0
  · intro z hz
    rw [hp, hp, hV z hz, hY z hz]
  · intro z hz
    rw [hq, hq, hV z hz, hY z hz]
end Krzyz.StationaryDeckFourier
end Replay_StationaryDeckFourier
noncomputable section Replay_StationaryPhaseCoordinate
namespace Krzyz.StationaryPhaseCoordinate
open Complex Filter
open scoped Topology
theorem exists_power_coordinate {φ : ℂ → ℂ} {s : ℂ} (hφ : AnalyticAt ℂ φ s)
    {m : ℕ} (horder : analyticOrderAt (deriv φ) s = (m : ℕ∞)) :
    ∃ ζ : ℂ → ℂ, AnalyticAt ℂ ζ s ∧ ζ s = 0 ∧ deriv ζ s ≠ 0 ∧
      (fun w => φ w - φ s) =ᶠ[𝓝 s] fun w => ζ w ^ (m + 1) := by
  have hA : AnalyticAt ℂ (fun w => φ w - φ s) s := hφ.sub analyticAt_const
  have hnext : analyticOrderAt (fun w => φ w - φ s) s = ((m + 1 : ℕ) : ℕ∞) := by
    rw [← hφ.analyticOrderAt_deriv_add_one, horder, Nat.cast_add, Nat.cast_one]
  obtain ⟨G, hG, hGs, hfactor⟩ := (hA.analyticOrderAt_eq_natCast (n := m + 1)).mp hnext
  let d : ℂ := ((m + 1 : ℕ) : ℂ)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  let u (w : ℂ) := G w / G s
  have hUa : AnalyticAt ℂ u s := hG.div_const
  have hUs : u s = 1 := div_self hGs
  let root (w : ℂ) := Complex.exp ((Complex.log (u w) + Complex.log (G s)) / d)
  have hlog : AnalyticAt ℂ (fun w => Complex.log (u w)) s := by
    have hsPlane : u s ∈ Complex.slitPlane := by rw [hUs]; exact Complex.one_mem_slitPlane
    exact hUa.clog hsPlane
  have hRa : AnalyticAt ℂ root s :=
    analyticAt_cexp.comp ((hlog.add analyticAt_const).div_const)
  have hroot : ∀ᶠ w in 𝓝 s, root w ^ (m + 1) = G w := by
    have hu : ∀ᶠ w in 𝓝 s, u w ≠ 0 := hUa.continuousAt.eventually_ne (by simp [hUs])
    filter_upwards [hu] with w hw
    have he : d * ((Complex.log (u w) + Complex.log (G s)) / d) =
        Complex.log (u w) + Complex.log (G s) := by
      field_simp [hd]
    unfold root
    rw [← Complex.exp_nat_mul]
    change Complex.exp (d * ((Complex.log (u w) + Complex.log (G s)) / d)) = G w
    rw [he, Complex.exp_add, Complex.exp_log hw, Complex.exp_log hGs]
    exact div_mul_cancel₀ (G w) hGs
  let ζ (w : ℂ) := (w - s) * root w
  have hζ : AnalyticAt ℂ ζ s := (analyticAt_id.sub analyticAt_const).mul hRa
  have hζ0 : ζ s = 0 := by simp [ζ]
  have hder : HasDerivAt ζ (root s) s := by
    have hlin : HasDerivAt (fun w : ℂ => w - s) 1 s := (hasDerivAt_id s).sub_const s
    simpa [ζ] using hlin.fun_mul hRa.differentiableAt.hasDerivAt
  have hder_ne : deriv ζ s ≠ 0 := by rw [hder.deriv]; exact Complex.exp_ne_zero _
  refine ⟨ζ, hζ, hζ0, hder_ne, ?_⟩
  filter_upwards [hfactor, hroot] with w hw hR
  simpa only [ζ, mul_pow, smul_eq_mul, hR] using hw
end Krzyz.StationaryPhaseCoordinate
end Replay_StationaryPhaseCoordinate
noncomputable section Replay_StationaryRamificationJets
namespace Krzyz.StationaryRamificationJets
open Filter FixedContour AnalyticLaurent RamifiedJets
open scoped Topology
theorem taylor_monomial (k : ℕ) :
    formalTaylor (fun z : ℂ => z ^ k) 0 = HahnSeries.single (k : ℤ) (1 : ℂ) := by
  ext j
  by_cases hj : 0 ≤ j
  · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    change ((HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun i =>
      iteratedDeriv i (fun z : ℂ => z ^ k) 0 / (i.factorial : ℂ))).coeff (l : ℤ)) = _
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk,
      iteratedDeriv_fun_pow_zero, HahnSeries.coeff_single]
    by_cases h : l = k
    · subst l
      simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    · have hcast : (l : ℤ) ≠ (k : ℤ) := by exact_mod_cast h
      simp [h, hcast]
  · have hneg : j < 0 := lt_of_not_ge hj
    have hneq : j ≠ (k : ℤ) := by omega
    rw [HahnSeries.coeff_single_of_ne hneq]
    exact formalTaylor_regular _ _ _ hneg
theorem phaseDeriv_taylor_eq_next
    (m : ℕ) {F G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0)
    (h : deriv F =ᶠ[𝓝 (0 : ℂ)] fun z => z ^ m * G z) :
    phaseDeriv m (formalTaylor F 0) = formalTaylor G 0 := by
  unfold phaseDeriv
  rw [← formalTaylor_deriv, formalTaylor_congr h,
    formalTaylor_mul (F := fun z => z ^ m) (analyticAt_id.pow m) hG, taylor_monomial,
    ← mul_assoc, HahnSeries.single_mul_single]
  simp
theorem nonmultiple_coeff_zero_of_holomorphic_chain (m : ℕ) (F : ℕ → ℂ → ℂ)
    (hA : ∀ j, AnalyticAt ℂ (F j) 0)
    (hD : ∀ j, deriv (F j) =ᶠ[𝓝 (0 : ℂ)] fun z => z ^ m * F (j + 1) z)
    (k : ℕ) (hk : ¬ (m + 1) ∣ k) :
    (formalTaylor (F 0) 0).coeff (k : ℤ) = 0 := by
  have hi (j : ℕ) : (phaseDeriv m)^[j] (formalTaylor (F 0) 0) = formalTaylor (F j) 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [Function.iterate_succ_apply', ih]
        exact phaseDeriv_taylor_eq_next m (hA (j + 1)) (hD j)
  let q := k / (m + 1)
  let r := k % (m + 1)
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => hk (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hrm : r ≤ m := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m))
  have hb : q * (m + 1) + r = k := by
    simpa only [q, r, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div k (m + 1)
  rw [← hb]
  apply block_coeff_zero _ hr hrm
  intro j hj
  rw [hi]
  simp only [residue, HahnSeries.coeff_single_mul, one_mul]
  exact formalTaylor_regular _ _ _ (by omega)
theorem local_rotation_of_holomorphic_chain (m : ℕ) (F : ℕ → ℂ → ℂ)
    (hA : ∀ j, AnalyticAt ℂ (F j) 0)
    (hD : ∀ j, deriv (F j) =ᶠ[𝓝 (0 : ℂ)] fun z => z ^ m * F (j + 1) z)
    {r : ℝ}
    (hexp : ∀ z : ℂ, ‖z‖ < r →
      HasSum (fun k : ℕ => (formalTaylor (F 0) 0).coeff k * z ^ k) (F 0 z))
    {rotation z : ℂ} (hω : rotation ^ (m + 1) = 1) (hunit : ‖rotation‖ = 1) (hz : ‖z‖ < r) :
    F 0 (rotation * z) = F 0 z :=
  local_rotation hexp (nonmultiple_coeff_zero_of_holomorphic_chain m F hA hD) hω hunit hz
end Krzyz.StationaryRamificationJets
end Replay_StationaryRamificationJets
noncomputable section Replay_StationaryLocalPowerChain
namespace Krzyz.StationaryLocalPowerChain
open Complex Filter Metric
open scoped Topology
theorem taylor_sum_on_ball {F : ℂ → ℂ} {r : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 r)) {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun k : ℕ => (FixedContour.formalTaylor F 0).coeff k * z ^ k) (F z) := by
  have hmem : z ∈ ball (0 : ℂ) r := by simpa [mem_ball, dist_zero_right] using hz
  refine (Complex.hasSum_taylorSeries_on_ball hF hmem).congr_fun ?_
  intro k
  simp only [FixedContour.formalTaylor, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_mk, sub_zero, smul_eq_mul, div_eq_mul_inv]
  ring
theorem exists_rotated_inverse {φ : ℂ → ℂ} {s : ℂ} (hφ : AnalyticAt ℂ φ s)
    {m : ℕ} (hm : 0 < m) (horder : analyticOrderAt (deriv φ) s = (m : ℕ∞))
    (G : ℕ → ℂ → ℂ) (hG : ∀ j, AnalyticAt ℂ (G j) s)
    (hchain : ∀ j, deriv (G j) =ᶠ[𝓝 s] fun w => deriv φ w * G (j + 1) w) :
    ∃ (rotation : ℂ) (W : ℂ → ℂ), rotation ≠ 1 ∧ W 0 = s ∧ AnalyticAt ℂ W 0 ∧ deriv W 0 ≠ 0 ∧
      (fun z => φ (W (rotation * z))) =ᶠ[𝓝 (0 : ℂ)] (fun z => φ (W z)) ∧
      (fun z => G 0 (W (rotation * z))) =ᶠ[𝓝 (0 : ℂ)] (fun z => G 0 (W z)) := by
  obtain ⟨ζ, hζ, hζ0, hζder, hpow⟩ := StationaryPhaseCoordinate.exists_power_coordinate hφ horder
  let W := hζ.hasStrictDerivAt.localInverse ζ _ s hζder
  have hleft : ∀ᶠ w in 𝓝 s, W (ζ w) = w := hζ.hasStrictDerivAt.eventually_left_inverse hζder
  have hW0 : W 0 = s := by simpa only [hζ0] using hleft.self_of_nhds
  have hright : ∀ᶠ z in 𝓝 (0 : ℂ), ζ (W z) = z := by
    simpa only [hζ0] using hζ.hasStrictDerivAt.eventually_right_inverse hζder
  have hW : AnalyticAt ℂ W 0 := by simpa only [hζ0] using hζ.analyticAt_localInverse hζder
  have hWder : HasDerivAt W (deriv ζ s)⁻¹ 0 := by
    simpa only [hζ0] using (hζ.hasStrictDerivAt.to_localInverse hζder).hasDerivAt
  have hWlim : Tendsto W (𝓝 0) (𝓝 s) := by
    simpa only [hW0] using hW.continuousAt.tendsto
  have hphase : (fun z => φ (W z) - φ s) =ᶠ[𝓝 (0 : ℂ)] fun z => z ^ (m + 1) := by
    filter_upwards [hWlim.eventually hpow, hright] with z hz hζz
    change φ (W z) - φ s = ζ (W z) ^ (m + 1) at hz
    rwa [hζz] at hz
  let d : ℂ := ((m + 1 : ℕ) : ℂ)
  let F (j : ℕ) (z : ℂ) : ℂ := d ^ j * G j (W z)
  have hFA (j : ℕ) : AnalyticAt ℂ (F j) 0 := by
    apply analyticAt_const.mul
    exact (hG j).comp_of_eq hW hW0
  have hFD (j : ℕ) : deriv (F j) =ᶠ[𝓝 (0 : ℂ)] fun z => z ^ m * F (j + 1) z := by
    filter_upwards [hW.eventually_analyticAt, hWlim.eventually (hG j).eventually_analyticAt,
      hWlim.eventually hφ.eventually_analyticAt, hWlim.eventually (hchain j), hphase.deriv]
      with z hWz hGz hφz hj hz
    have hprod : deriv φ (W z) * deriv W z = d * z ^ m := by
      have hp : HasDerivAt (fun y => φ (W y) - φ s) (deriv φ (W z) * deriv W z) z :=
        (hφz.differentiableAt.hasDerivAt.comp z hWz.differentiableAt.hasDerivAt).sub_const (φ s)
      rw [hp.deriv, (hasDerivAt_pow (m + 1) z).deriv, Nat.add_sub_cancel] at hz
      exact hz
    have hFz : HasDerivAt (F j) (d ^ j * (deriv (G j) (W z) * deriv W z)) z :=
      (hGz.differentiableAt.hasDerivAt.comp z hWz.differentiableAt.hasDerivAt).const_mul (d ^ j)
    change deriv (F j) z = z ^ m * F (j + 1) z
    rw [hFz.deriv]
    change d ^ j * (deriv (G j) (W z) * deriv W z) = z ^ m * (d ^ (j + 1) * G (j + 1) (W z))
    rw [show deriv (G j) (W z) = deriv φ (W z) * G (j + 1) (W z) from hj, pow_succ]
    calc
      _ = d ^ j * ((deriv φ (W z) * deriv W z) * G (j + 1) (W z)) := by ring
      _ = _ := by rw [hprod]; ring
  let rotation := exp (2 * (Real.pi : ℂ) * I / d)
  have hn : m + 1 ≠ 0 := Nat.succ_ne_zero m
  have hroot : IsPrimitiveRoot rotation (m + 1) := Complex.isPrimitiveRoot_exp _ hn
  have hrot : Tendsto (fun z : ℂ => rotation * z) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun z : ℂ => rotation * z) 0 := continuousAt_const.mul continuousAt_id
    simpa only [mul_zero] using hcont.tendsto
  refine ⟨rotation, W, hroot.ne_one (by omega), hW0, hW, hWder.deriv.trans_ne (inv_ne_zero hζder), ?_, ?_⟩
  · filter_upwards [hrot.eventually hphase, hphase] with z h₁ h₂
    change φ (W (rotation * z)) - φ s = (rotation * z) ^ (m + 1) at h₁
    change φ (W z) - φ s = z ^ (m + 1) at h₂
    rw [mul_pow, hroot.pow_eq_one, one_mul, ← h₂] at h₁
    simpa only [sub_add_cancel] using congrArg (· + φ s) h₁
  · obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hFA 0).eventually_analyticAt
    have hball : DifferentiableOn ℂ (F 0) (ball 0 r) := by
      intro z hz
      exact (hb z hz).differentiableAt.differentiableWithinAt
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    have hnorm : ‖z‖ < r := by simpa only [mem_ball, dist_zero_right] using hz
    have h := StationaryRamificationJets.local_rotation_of_holomorphic_chain m F hFA hFD
      (fun _ hz => taylor_sum_on_ball hball hz) hroot.pow_eq_one (hroot.norm'_eq_one hn) hnorm
    simpa only [F, pow_zero, one_mul] using h
end Krzyz.StationaryLocalPowerChain
end Replay_StationaryLocalPowerChain
noncomputable section Replay_StationaryLocalPowerContradiction
namespace Krzyz.StationaryLocalPowerContradiction
open Filter Metric Set AtomMotion AtomicReflectedEvolution FourierDefectMotion SpatialCoefficientSplit
open scoped Topology
theorem no_critical_chain {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : 0 < n) (p : Shape ι) (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    {φ : ℂ → ℂ} {s : ℂ} (hs : s ≠ 0) (hφ : AnalyticAt ℂ φ s)
    {m : ℕ} (hm : 0 < m) (horder : analyticOrderAt (deriv φ) s = (m : ℕ∞))
    (G : ℕ → ℂ → ℂ) (hG : ∀ j, AnalyticAt ℂ (G j) s)
    (hchain : ∀ j, deriv (G j) =ᶠ[𝓝 s] fun w => deriv φ w * G (j + 1) w)
    (hG0 : G 0 =ᶠ[𝓝 s] StationaryPhasePolynomial.variation n p)
    (hY : AnalyticAt ℂ (Yspatial (lowerPart n (diskFunction p))) s)
    (hstat : deriv (Yspatial (lowerPart n (diskFunction p))) =ᶠ[𝓝 s]
      fun w => deriv φ w * StationaryPhasePolynomial.variation n p w) : False := by
  let V := StationaryPhasePolynomial.variation n p
  let Y := Yspatial (lowerPart n (diskFunction p))
  obtain ⟨rotation, u, hω, hu0, hu, huDer, hφrot, hGrot⟩ :=
    StationaryLocalPowerChain.exists_rotated_inverse hφ hm horder G hG hchain
  let v (z : ℂ) := u (rotation * z)
  have hv0 : v 0 = s := by simpa only [v, mul_zero] using hu0
  have hrot : AnalyticAt ℂ (fun z : ℂ => rotation * z) 0 := analyticAt_const.mul analyticAt_id
  have hv : AnalyticAt ℂ v 0 := hu.comp_of_eq hrot (mul_zero rotation)
  have hUlim : Tendsto u (𝓝 0) (𝓝 s) := by simpa only [hu0] using hu.continuousAt.tendsto
  have hVlim : Tendsto v (𝓝 0) (𝓝 s) := by simpa only [hv0] using hv.continuousAt.tendsto
  have hVrot : (fun z => V (v z)) =ᶠ[𝓝 (0 : ℂ)] fun z => V (u z) := by
    filter_upwards [hGrot, hUlim.eventually hG0, hVlim.eventually hG0] with z h₀ h₁ h₂
    exact h₂.symm.trans (h₀.trans h₁)
  have huY : AnalyticAt ℂ (fun z => Y (u z)) 0 := hY.comp_of_eq hu hu0
  have hvY : AnalyticAt ℂ (fun z => Y (v z)) 0 := hY.comp_of_eq hv hv0
  have pulled_deriv {U : ℂ → ℂ} (hU : AnalyticAt ℂ U 0) (hU0 : U 0 = s) :
      deriv (fun z => Y (U z)) =ᶠ[𝓝 (0 : ℂ)] fun z => deriv (fun x => φ (U x)) z * V (U z) := by
    have hlim : Tendsto U (𝓝 0) (𝓝 s) := by simpa only [hU0] using hU.continuousAt.tendsto
    filter_upwards [hU.eventually_analyticAt, hlim.eventually hY.eventually_analyticAt,
      hlim.eventually hφ.eventually_analyticAt, hlim.eventually hstat] with z hUz hYz hφz hsZ
    have hdu := hUz.differentiableAt.hasDerivAt
    have hdy := hYz.differentiableAt.hasDerivAt.comp z hdu
    have hdf := hφz.differentiableAt.hasDerivAt.comp z hdu
    change deriv (Y ∘ U) z = deriv (φ ∘ U) z * V (U z)
    rw [hdy.deriv, hdf.deriv, show deriv Y (U z) = deriv φ (U z) * V (U z) from hsZ]
    ring
  have hYrotder : deriv (fun z => Y (v z)) =ᶠ[𝓝 (0 : ℂ)] deriv (fun z => Y (u z)) := by
    filter_upwards [pulled_deriv hu hu0, pulled_deriv hv hv0, hφrot.deriv, hVrot]
      with z h₁ h₂ h₃ h₄
    exact h₂.trans ((congrArg₂ (· * ·) h₃ h₄).trans h₁.symm)
  have huNe := hu.continuousAt.eventually_ne (show u 0 ≠ (0 : ℂ) by rwa [hu0])
  have hvNe := hv.continuousAt.eventually_ne (show v 0 ≠ (0 : ℂ) by rwa [hv0])
  have hneighborhood := hu.eventually_analyticAt.and (hv.eventually_analyticAt.and
    (huY.eventually_analyticAt.and (hvY.eventually_analyticAt.and (huNe.and (hvNe.and
    (hVrot.and hYrotder))))))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hneighborhood
  have hzero : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hYu : DifferentiableOn ℂ (fun z => Y (u z)) (ball 0 r) :=
    fun z hz => (hball z hz).2.2.1.differentiableAt.differentiableWithinAt
  have hYv : DifferentiableOn ℂ (fun z => Y (v z)) (ball 0 r) :=
    fun z hz => (hball z hz).2.2.2.1.differentiableAt.differentiableWithinAt
  have hYEq : EqOn (fun z => Y (v z)) (fun z => Y (u z)) (ball 0 r) :=
    isOpen_ball.eqOn_of_deriv_eq isPreconnected_ball hYv hYu
      (fun z hz => (hball z hz).2.2.2.2.2.2.2) hzero (congrArg Y (hv0.trans hu0.symm))
  have hUcont : ContinuousOn u (ball 0 r) :=
    fun z hz => (hball z hz).1.continuousAt.continuousWithinAt
  have hVcont : ContinuousOn v (ball 0 r) :=
    fun z hz => (hball z hz).2.1.continuousAt.continuousWithinAt
  have hEq := StationaryDeckFourier.eqOn_of_fourier_invariants hn p hMax isPreconnected_ball
    hzero (hv0.trans hu0.symm) hUcont hVcont (fun z hz => (hball z hz).2.2.2.2.1)
    (fun z hz => (hball z hz).2.2.2.2.2.1) (fun z hz => (hball z hz).2.2.2.2.2.2.1)
    (fun _ hz => hYEq hz)
  have hevent : v =ᶠ[𝓝 (0 : ℂ)] u := Filter.mem_of_superset (isOpen_ball.mem_nhds hzero)
    (fun _ hz => hEq hz)
  have hrotD : HasDerivAt (fun z : ℂ => rotation * z) rotation 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul rotation
  have huD : HasDerivAt u (deriv u 0) (rotation * (0 : ℂ)) := by
    simpa only [mul_zero] using hu.differentiableAt.hasDerivAt
  have hvD : HasDerivAt v (deriv u 0 * rotation) 0 := huD.comp 0 hrotD
  have hd : deriv u 0 * rotation = deriv u 0 * 1 := calc
    _ = deriv v 0 := hvD.deriv.symm
    _ = deriv u 0 := hevent.deriv_eq
    _ = _ := (mul_one _).symm
  exact hω (mul_left_cancel₀ huDer hd)
end Krzyz.StationaryLocalPowerContradiction
end Replay_StationaryLocalPowerContradiction
noncomputable section Replay_StationaryOffCircle
namespace Krzyz.StationaryOffCircle
open Complex Filter Metric Set AtomMotion ContourAtomMotion FourierDefectMotion SpatialCoefficientSplit
open scoped Topology
theorem norm_eq_one_of_phase_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} (hn : n ≠ 0) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i) (hSite : Function.Injective fun i => site (p.1 i))
    {s : ℂ} (hzero : phaseDeriv n p s = 0) : ‖s‖ = 1 := by
  by_contra hNorm
  obtain ⟨r, R, hr, hlt, _, hDisk⟩ := MixedContourChart.exists_isolating_radii n p hzero hNorm
  let c : Contour := ⟨s, r, hr.le⟩
  have hR : 0 < R := hr.trans hlt
  have hcenter := hDisk s (mem_closedBall_self hR.le)
  have hs0 : s ≠ 0 := hcenter.1
  have hrimsafe (z : ℂ) (hz : z ∈ sphere c.center c.radius) : phaseDeriv n p z ≠ 0 := by
    have hdist : dist z s = r := mem_sphere.mp hz
    have hne : z ≠ s := by
      intro e
      rw [e, dist_self] at hdist
      exact hr.ne' hdist.symm
    have hclosed : z ∈ closedBall s R := closedBall_subset_closedBall hlt.le (sphere_subset_closedBall hz)
    exact (hDisk z hclosed).2.2.1 hne
  obtain ⟨_, S, m, _, hOrd, hPos, hOutside⟩ :=
    MixedContourPhaseZeros.exists_phase_zero_data n p c
      (fun z hz => (hDisk z (closedBall_subset_closedBall hlt.le hz)).2.1) hrimsafe
  have hsS : s ∈ S := by
    by_contra hsNot
    exact hOutside s (mem_closedBall_self hr.le) hsNot hzero
  let φ (z : ℂ) := StationaryAtomicJoint.phase n s (fun _ => p) (z, (0 : ℝ))
  let a (w : ℂ) := I * w / (n : ℂ)
  have hslit : s / s ∈ slitPlane := by rw [div_self hs0]; exact one_mem_slitPlane
  have hφ : AnalyticAt ℂ φ s := StationaryAtomicJoint.phase_slice_analytic hslit hcenter.2.1
  have hChart : ∀ᶠ w in 𝓝 s, w ≠ 0 ∧ w / s ∈ slitPlane ∧ ∀ i, site (p.1 i) ≠ w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self hR),
      (Complex.isOpen_slitPlane.preimage (continuous_id.div_const s)).mem_nhds hslit]
      with w hw hW
    have h := hDisk w (ball_subset_closedBall hw)
    exact ⟨h.1, hW, h.2.1⟩
  have hScaled : (a * deriv φ) =ᶠ[𝓝 s] phaseDeriv n p := by
    filter_upwards [hChart] with w hw
    exact StationaryAtomicJoint.phase_slice_angular_deriv hn hs0 hw.1 hw.2.1 hw.2.2
  have ha : AnalyticAt ℂ a s := (analyticAt_const.mul analyticAt_id).div_const
  have ha_ne {w : ℂ} (hw : w ≠ 0) : a w ≠ 0 :=
    div_ne_zero (mul_ne_zero I_ne_zero hw) (Nat.cast_ne_zero.mpr hn)
  have hx : analyticOrderAt (a * deriv φ) s = (m s : ℕ∞) :=
    (analyticOrderAt_congr hScaled).trans (hOrd s hsS)
  have horder : analyticOrderAt (deriv φ) s = (m s : ℕ∞) := by
    rwa [analyticOrderAt_mul ha hφ.deriv, ha.analyticOrderAt_eq_zero.mpr (ha_ne hs0), zero_add] at hx
  let V := StationaryPhasePolynomial.variation n p
  let Y := Yspatial (lowerPart n (diskFunction p))
  have hstat : deriv Y =ᶠ[𝓝 s] fun w => deriv φ w * V w := by
    filter_upwards [hChart, hScaled] with w hw he
    apply mul_left_cancel₀ (ha_ne hw.1)
    calc
      a w * deriv Y w = PhysicalYForcing.lowerSpatial n p w :=
        StationarySpatialDefect.angular_deriv_Y hn p hw.1
      _ = phaseDeriv n p w * V w :=
        (MixedContourMaximizer.stationary_at_normalized_shape hn p hMax hMass hw.1 hw.2.2).symm
      _ = a w * (deriv φ w * V w) := by
        change a w * deriv φ w = phaseDeriv n p w at he
        rw [← he, mul_assoc]
  obtain ⟨G, hG0, hG, hchain⟩ := StationaryActualTimeChain.exists_initial_chain_from_off_unit_zero
    hn hMax p hMass hSite (fun _ _ => rfl) hzero hNorm
  exact StationaryLocalPowerContradiction.no_critical_chain (Nat.pos_of_ne_zero hn) p hMax
    hs0 hφ (hPos s hsS) horder G hG hchain (Eventually.of_forall (congrFun hG0))
    (StationarySpatialDefect.analyticAt_Y n (diskFunction p) hs0) hstat
end Krzyz.StationaryOffCircle
end Replay_StationaryOffCircle
noncomputable section Replay_ActualPhaseCrossings
namespace Krzyz.Proofs.ActualPhaseCrossings
open Complex AtomMotion ContourAtomMotion RealPhaseCrossings
theorem unit_and_simple_of_actual_phase_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i)
    (hSite : Function.Injective fun i => site (p.1 i))
    {s : ℂ} (hOff : ∀ i, site (p.1 i) ≠ s)
    (hz : phaseDeriv n p s = 0) :
    ‖s‖ = 1 ∧ analyticOrderAt (phaseDeriv n p) s = 1 := by
  have hCircle (z : ℂ) (_ : ∀ i, site (p.1 i) ≠ z) (hzero : phaseDeriv n p z = 0) :
      ‖z‖ = 1 :=
    StationaryOffCircle.norm_eq_one_of_phase_zero hn p hMax hMass hSite hzero
  have hCoeff : 0 < (coeff n (diskFunction p)).re := by
    rw [hMax.2.2, Complex.ofReal_re]
    exact globalMaximizer_coeff_pos (Nat.pos_of_ne_zero hn) hMax.1
  exact ⟨hCircle s hOff hz,
    all_simple_of_off_circle_exclusion n hn p hMax hMass hSite hCoeff hCircle hOff hz⟩
end Krzyz.Proofs.ActualPhaseCrossings
end Replay_ActualPhaseCrossings
noncomputable section Replay_RealPhaseGapSigns
namespace Krzyz.Proofs.RealPhaseGapSigns
open Complex Filter Set AtomMotion ContourAtomMotion
open scoped Topology
theorem hasDerivAt_real_on_circle {F : ℂ → ℂ} {θ : ℝ}
    (hF : AnalyticAt ℂ F (site θ)) :
    HasDerivAt (fun t => (F (site t)).re) ((I * site θ * deriv F (site θ)).re) θ := by
  have hReal : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) θ := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := θ))
  have hSite : HasDerivAt site (site θ * I) θ := by
    simpa only [site, one_mul] using! (hReal.mul_const I).cexp
  have h := hF.differentiableAt.hasDerivAt.scomp θ hSite
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ h).congr_deriv ?_
  change ((site θ * I) * deriv F (site θ)).re = _
  rw [mul_comm (site θ) I]
theorem strictConcaveOn_phase_re {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι) (hm : ∀ i, 0 < p.2 i) {a b : ℝ}
    (ha : ∀ θ ∈ Ioo a b, ∀ i, site (p.1 i) ≠ site θ) :
    StrictConcaveOn ℝ (Ioo a b) (fun θ => (phaseDeriv n p (site θ)).re) := by
  let D := phaseDeriv n p
  let F (θ : ℝ) := (D (site θ)).re
  let Q (w : ℂ) := I * w * deriv D w
  have hD (θ : ℝ) (hθ : θ ∈ Ioo a b) : AnalyticAt ℂ D (site θ) :=
    MixedContourPhaseZeros.analyticAt_phaseDeriv_off_atoms n p (ha θ hθ)
  have hF (θ : ℝ) (hθ : θ ∈ Ioo a b) : HasDerivAt F (Q (site θ)).re θ :=
    hasDerivAt_real_on_circle (hD θ hθ)
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioo a b)
  · intro θ hθ
    exact (hF θ hθ).continuousAt.continuousWithinAt
  · intro θ hθ
    have hEq : deriv F =ᶠ[𝓝 θ] fun t => (Q (site t)).re := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
      exact (hF t ht).deriv
    have hQ : AnalyticAt ℂ Q (site θ) :=
      (analyticAt_const.mul analyticAt_id).mul (hD θ hθ).deriv
    have hSecond := hasDerivAt_real_on_circle hQ
    have hNeg := RealPhaseCurvature.angular_phase_second_neg n hn p hm (norm_site θ) (ha θ hθ)
    change deriv (deriv F) θ < 0
    rw [hEq.deriv_eq, hSecond.deriv]
    exact hNeg
theorem phase_re_signs_between_crossings {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι) (hm : ∀ i, 0 < p.2 i) {a b l r : ℝ}
    (ha : ∀ θ ∈ Ioo a b, ∀ i, site (p.1 i) ≠ site θ)
    (hl : l ∈ Ioo a b) (hr : r ∈ Ioo a b) (hlr : l < r)
    (hL : phaseDeriv n p (site l) = 0) (hR : phaseDeriv n p (site r) = 0)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    (x ∈ Ioo l r → 0 < (phaseDeriv n p (site x)).re) ∧
    (x < l ∨ r < x → (phaseDeriv n p (site x)).re < 0) := by
  let F (θ : ℝ) := (phaseDeriv n p (site θ)).re
  have hC : StrictConcaveOn ℝ (Ioo a b) F := strictConcaveOn_phase_re n hn p hm ha
  have hL0 : F l = 0 := by simp only [F, hL, Complex.zero_re]
  have hR0 : F r = 0 := by simp only [F, hR, Complex.zero_re]
  constructor
  · intro h
    have h := hC.lt_on_openSegment hl hr hlr.ne (by rwa [openSegment_eq_Ioo hlr])
    simpa only [hL0, hR0, min_self, F] using h
  · rintro (hxl | hrx) <;> change F x < 0
    · by_contra! hnonneg
      have h := hC.lt_on_openSegment hx hr (hxl.trans hlr).ne
        (by rw [openSegment_eq_Ioo (hxl.trans hlr)]; exact ⟨hxl, hlr⟩)
      rw [hR0, min_eq_right hnonneg, hL0] at h
      exact (lt_irrefl 0) h
    · by_contra! hnonneg
      have h := hC.lt_on_openSegment hl hx (hlr.trans hrx).ne
        (by rw [openSegment_eq_Ioo (hlr.trans hrx)]; exact ⟨hlr, hrx⟩)
      rw [hL0, min_eq_left hnonneg, hR0] at h
      exact (lt_irrefl 0) h
end Krzyz.Proofs.RealPhaseGapSigns
end Replay_RealPhaseGapSigns
noncomputable section Replay_SourceCrossingTests
namespace Krzyz.SourceCrossingTests
open RamifiedJets
theorem gap_count_two {ι : Type*} [Fintype ι] (multiplicity : ι → ℕ)
    (hbound : ∀ i, multiplicity i ≤ 2)
    (htotal : (∑ i, multiplicity i) = 2 * Fintype.card ι) (i : ι) :
    multiplicity i = 2 := by
  classical
  have hsum : ∑ j, multiplicity j = ∑ _j : ι, (2 : ℕ) := by
    rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, mul_comm _ 2]
    exact htotal
  by_contra hi
  have hlt : multiplicity i < 2 := lt_of_le_of_ne (hbound i) hi
  exact (ne_of_lt (Finset.sum_lt_sum (fun j _ => hbound j) ⟨i, Finset.mem_univ i, hlt⟩)) hsum
end Krzyz.SourceCrossingTests
end Replay_SourceCrossingTests
noncomputable section Replay_RealPhaseGap
namespace Krzyz.Proofs.RealPhaseGap
open Complex Set AtomMotion ContourAtomMotion ContourReflection AtomicReflectedEvolution
open scoped ComplexConjugate
theorem lift_zero_eq_endpoint {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι) (hm : ∀ i, 0 < p.2 i) {a b l r x : ℝ}
    (hGap : ∀ t ∈ Ioo a b, ∀ i, site (p.1 i) ≠ site t)
    (hl : l ∈ Ioo a b) (hr : r ∈ Ioo a b) (hlr : l < r)
    (hL : phaseDeriv n p (site l) = 0) (hR : phaseDeriv n p (site r) = 0)
    (hx : x ∈ Ioo a b) (hz : phaseDeriv n p (site x) = 0) :
    x = l ∨ x = r := by
  obtain ⟨hPos,hNeg⟩ :=
    RealPhaseGapSigns.phase_re_signs_between_crossings n hn p hm hGap hl hr hlr hL hR hx
  have hzre : (phaseDeriv n p (site x)).re = 0 := by simp only [hz,Complex.zero_re]
  rcases lt_trichotomy x l with h | h | h
  · exact (ne_of_lt (hNeg (Or.inl h)) hzre).elim
  · exact Or.inl h
  · rcases lt_trichotomy x r with h' | h' | h'
    · exact (ne_of_gt (hPos ⟨h,h'⟩) hzre).elim
    · exact Or.inr h'
    · exact (ne_of_lt (hNeg (Or.inr h')) hzre).elim
theorem two_crossings_per_allocated_arc {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι) (hm : ∀ i, 0 < p.2 i)
    (Z : Finset ℂ) (hCard : Z.card = 2 * Fintype.card κ)
    (hZero : ∀ z ∈ Z, phaseDeriv n p z = 0)
    (a b : κ → ℝ)
    (hGap : ∀ k t, t ∈ Ioo (a k) (b k) → ∀ i, site (p.1 i) ≠ site t)
    (hCover : ∀ z ∈ Z, ∃ (k : κ) (t : ℝ), site t = z ∧ t ∈ Ioo (a k) (b k)) :
    ∀ k : κ, ∃ l r : ℝ, l ∈ Ioo (a k) (b k) ∧ r ∈ Ioo (a k) (b k) ∧ l < r ∧
      site l ∈ Z ∧ site r ∈ Z ∧
      (∀ t ∈ Ioo (a k) (b k), phaseDeriv n p (site t) = 0 ↔ t = l ∨ t = r) ∧
      (∀ t ∈ Ioo l r, 0 < (phaseDeriv n p (site t)).re) ∧
      ∀ t ∈ Ioo (a k) (b k), t < l ∨ r < t → (phaseDeriv n p (site t)).re < 0 := by
  classical
  let S := ↥Z
  choose arc lift hLift hArc using fun z : S => hCover z z.property
  let B (k : κ) : Finset S := Finset.univ.filter fun z => arc z = k
  have hMem (k : κ) (z : S) (hz : z ∈ B k) : lift z ∈ Ioo (a k) (b k) := by
    have h : arc z = k := (Finset.mem_filter.mp hz).2
    simpa only [h] using hArc z
  have hZ (z : S) : phaseDeriv n p (site (lift z)) = 0 := by
    rw [hLift]
    exact hZero z z.property
  have hi : Function.Injective lift := by
    intro x y he
    apply Subtype.ext
    rw [← hLift x,← hLift y,he]
  have hAtMost (k : κ) : (B k).card ≤ 2 := by
    by_contra! hbig
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp hbig
    rcases lt_or_gt_of_ne (hi.ne hxy) with hlt | hlt
    · rcases lift_zero_eq_endpoint n hn p hm (hGap k)
        (hMem k x hx) (hMem k y hy) hlt (hZ x) (hZ y) (hMem k z hz) (hZ z) with h | h
      · exact hxz (hi h).symm
      · exact hyz (hi h).symm
    · rcases lift_zero_eq_endpoint n hn p hm (hGap k)
        (hMem k y hy) (hMem k x hx) hlt (hZ y) (hZ x) (hMem k z hz) (hZ z) with h | h
      · exact hyz (hi h).symm
      · exact hxz (hi h).symm
  have hTotal : (∑ k, (B k).card) = 2 * Fintype.card κ := by
    have he : (Finset.univ : Finset S).card = ∑ k, (B k).card :=
      Finset.card_eq_sum_card_fiberwise (f := arc) (t := Finset.univ)
        (fun x _ => Finset.mem_univ (arc x))
    rw [← he,Finset.card_univ]
    simpa only [S,Fintype.card_coe] using hCard
  have hTwo := SourceCrossingTests.gap_count_two (fun k => (B k).card) hAtMost hTotal
  intro k
  obtain ⟨x,y,hxy,hB⟩ := Finset.card_eq_two.mp (hTwo k)
  have hx : x ∈ B k := by rw [hB]; exact Finset.mem_insert_self x _
  have hy : y ∈ B k := by rw [hB]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  have hEnd (u v : S) (hu : u ∈ B k) (hv : v ∈ B k) (h : lift u < lift v) :
      ∃ l r : ℝ, l ∈ Ioo (a k) (b k) ∧ r ∈ Ioo (a k) (b k) ∧ l < r ∧
        site l ∈ Z ∧ site r ∈ Z ∧
        (∀ t ∈ Ioo (a k) (b k), phaseDeriv n p (site t) = 0 ↔ t = l ∨ t = r) ∧
        (∀ t ∈ Ioo l r, 0 < (phaseDeriv n p (site t)).re) ∧
        ∀ t ∈ Ioo (a k) (b k), t < l ∨ r < t → (phaseDeriv n p (site t)).re < 0 := by
    have hlu := hMem k u hu
    have hlv := hMem k v hv
    have hSign (t : ℝ) (ht : t ∈ Ioo (a k) (b k)) :=
      RealPhaseGapSigns.phase_re_signs_between_crossings n hn p hm
        (hGap k) hlu hlv h (hZ u) (hZ v) ht
    refine ⟨lift u,lift v,hlu,hlv,h,?_,?_,?_,?_,?_⟩
    · rw [hLift]; exact u.property
    · rw [hLift]; exact v.property
    · intro t ht
      constructor
      · exact lift_zero_eq_endpoint n hn p hm (hGap k) hlu hlv h (hZ u) (hZ v) ht
      · rintro (e | e)
        · exact e.symm ▸ hZ u
        · exact e.symm ▸ hZ v
    · intro t ht
      exact (hSign t ⟨hlu.1.trans ht.1,ht.2.trans hlv.2⟩).1 ht
    · intro t ht
      exact (hSign t ht).2
  rcases lt_or_gt_of_ne (hi.ne hxy) with h | h
  · exact hEnd x y hx hy h
  · exact hEnd y x hy hx h
theorem two_actual_crossings_per_atom_gap_of_cover {ι : Type*}
    [Fintype ι] [Nonempty ι] (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hm : ∀ i, 0 < p.2 i) (hs : Function.Injective fun i => site (p.1 i))
    (hSimple : ∀ z : ℂ, (∀ i, site (p.1 i) ≠ z) → phaseDeriv n p z = 0 →
      analyticOrderAt (phaseDeriv n p) z = 1)
    (a b : ι → ℝ)
    (hGap : ∀ k t, t ∈ Ioo (a k) (b k) → ∀ i, site (p.1 i) ≠ site t)
    (hCover : ∀ z : ℂ, (∀ i, site (p.1 i) ≠ z) → phaseDeriv n p z = 0 →
      ∃ (k : ι) (t : ℝ), site t = z ∧ t ∈ Ioo (a k) (b k)) :
    ∀ k : ι, ∃ l r : ℝ, l ∈ Ioo (a k) (b k) ∧ r ∈ Ioo (a k) (b k) ∧ l < r ∧
      (∀ t ∈ Ioo (a k) (b k), phaseDeriv n p (site t) = 0 ↔ t = l ∨ t = r) ∧
      (∀ t ∈ Ioo l r, 0 < (phaseDeriv n p (site t)).re) ∧
      ∀ t ∈ Ioo (a k) (b k), t < l ∨ r < t → (phaseDeriv n p (site t)).re < 0 := by
  obtain ⟨Z,hCard,hZ⟩ := RealPhaseZeroSet.phase_zero_card_of_simple hn p hm hs hSimple
  have hData := two_crossings_per_allocated_arc n hn p hm Z hCard
    (fun z hz => ((hZ z).mp hz).2) a b hGap
    (fun z hz => hCover z ((hZ z).mp hz).1 ((hZ z).mp hz).2)
  intro k
  obtain ⟨l,r,hl,hr,hlr,_,_,hZero,hPos,hNeg⟩ := hData k
  exact ⟨l,r,hl,hr,hlr,hZero,hPos,hNeg⟩
end Krzyz.Proofs.RealPhaseGap
end Replay_RealPhaseGap
noncomputable section Replay_RealPhaseGapGeometry
namespace Krzyz.Proofs.RealPhaseGapGeometry
open Complex Set AtomMotion
theorem site_arg_eq {z : ℂ} (h : ‖z‖ = 1) : site (arg z) = z := by
  simpa only [site,h,Complex.ofReal_one,one_mul] using norm_mul_exp_arg_mul_I z
theorem site_add_turn (t : ℝ) : site (t+2*Real.pi) = site t := by
  unfold site
  push_cast
  rw [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
theorem site_injOn_turn (t₀ : ℝ) :
    InjOn site (Ico t₀ (t₀+2*Real.pi)) := by
  intro t ht u hu hz
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hz
  have hk' : (t : ℂ)*I = (u : ℂ)*I + (((k : ℝ)*(2*Real.pi) : ℝ) : ℂ)*I := by
    push_cast
    simpa only [mul_assoc] using hk
  have he := congrArg Complex.im hk'
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_im,Complex.I_re,mul_zero,mul_one,add_zero] at he
  have hpi : 0 < 2*Real.pi := by positivity
  have hkl : (-1 : ℝ) < (k : ℝ) := by
    apply (mul_lt_mul_iff_left₀ hpi).mp
    nlinarith [ht.1,ht.2,hu.1,hu.2,he]
  have hkr : (k : ℝ) < 1 := by
    apply (mul_lt_mul_iff_left₀ hpi).mp
    nlinarith [ht.1,ht.2,hu.1,hu.2,he]
  have hkl' : (-1 : ℤ) < k := by exact_mod_cast hkl
  have hkr' : k < (1 : ℤ) := by exact_mod_cast hkr
  have hk0 : k = 0 := by omega
  simpa only [hk0,Int.cast_zero,zero_mul,add_zero] using he
theorem exists_atom_gap_cover_with_predecessor {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : Shape ι) :
    ∃ (m : ℝ) (a b : ι → ℝ),
      (∀ i, site (a i) = site (p.1 i)) ∧ (∀ i, a i < b i) ∧
      (∀ i, ∃ j, site (b i) = site (p.1 j)) ∧
      (∀ j t, t ∈ Ioo (a j) (b j) → ∀ i, site (p.1 i) ≠ site t) ∧
      (∀ i, a i ∈ Ico m (m+2*Real.pi)) ∧ (∀ i, b i ≤ m+2*Real.pi) ∧
      (∀ i, ∃ j, b j = a i ∨ b j = a i+2*Real.pi) ∧
      ∀ z : ℂ, ‖z‖ = 1 → (∀ i, site (p.1 i) ≠ z) →
        ∃ (j : ι) (t : ℝ), site t = z ∧ t ∈ Ioo (a j) (b j) := by
  classical
  let a (i : ι) := arg (site (p.1 i))
  have haSite (i : ι) : site (a i) = site (p.1 i) := site_arg_eq (norm_site _)
  let A := (Finset.univ : Finset ι).image a
  have ha (i : ι) : a i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
  have hA : A.Nonempty := ⟨_,ha (Classical.choice inferInstance)⟩
  let m := A.min' hA
  let u := m + 2*Real.pi
  obtain ⟨i₀,_,hmin⟩ := Finset.mem_image.mp (A.min'_mem hA)
  change a i₀ = m at hmin
  have hmlo : -Real.pi < m := by
    rw [← hmin]
    exact neg_pi_lt_arg (site (p.1 i₀))
  have hmhi : m ≤ Real.pi := by
    rw [← hmin]
    exact arg_le_pi (site (p.1 i₀))
  have hWin (i : ι) : a i ∈ Ico m u := by
    refine ⟨A.min'_le (a i) (ha i),?_⟩
    dsimp [u]
    have hArg := arg_le_pi (site (p.1 i))
    change a i ≤ Real.pi at hArg
    linarith
  let B (i : ι) := insert u (A.filter fun t => a i < t)
  have hB (i : ι) : (B i).Nonempty := ⟨u,Finset.mem_insert_self _ _⟩
  let b (i : ι) := (B i).min' (hB i)
  have hb (i : ι) : b i ∈ B i := (B i).min'_mem (hB i)
  have hLE (i : ι) {t : ℝ} (h : t ∈ B i) : b i ≤ t := (B i).min'_le t h
  have hbU (i : ι) : b i ≤ u := hLE i (Finset.mem_insert_self _ _)
  have hlt (i : ι) : a i < b i := by
    rcases Finset.mem_insert.mp (hb i) with h | h
    · exact h.symm ▸ (hWin i).2
    · exact (Finset.mem_filter.mp h).2
  refine ⟨m,a,b,haSite,hlt,?_,?_,hWin,hbU,?_,?_⟩
  · intro i
    rcases Finset.mem_insert.mp (hb i) with h | h
    · refine ⟨i₀,?_⟩
      rw [h,show u = m+2*Real.pi from rfl,site_add_turn,← hmin,haSite]
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
      exact ⟨j,hj ▸ haSite j⟩
  · intro j t ht i he
    have htW : t ∈ Ico m u := ⟨((hWin j).1.trans ht.1.le),ht.2.trans_le (hbU j)⟩
    have hti : a i = t := site_injOn_turn m (hWin i) htW ((haSite i).trans he)
    have hti' : a j < a i := hti.symm ▸ ht.1
    have hbi := hLE j (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha i,hti'⟩))
    exact (not_lt_of_ge (hti ▸ hbi)) ht.2
  · intro i
    by_cases hi : a i = m
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (A.max'_mem hA)
      change a j = A.max' hA at hj
      refine ⟨j,Or.inr ?_⟩
      rcases Finset.mem_insert.mp (hb j) with h | h
      · exact h.trans (congrArg (fun t : ℝ => t + 2*Real.pi) hi.symm)
      · obtain ⟨hA',hlt'⟩ := Finset.mem_filter.mp h
        exact False.elim ((not_lt_of_ge (hj.symm ▸ A.le_max' _ hA')) hlt')
    · have hm' : m < a i := lt_of_le_of_ne (hWin i).1 (Ne.symm hi)
      let L := A.filter fun t => t < a i
      have hL : L.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨A.min'_mem hA,hm'⟩⟩
      have hTop := Finset.mem_filter.mp (L.max'_mem hL)
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hTop.1
      change a j = L.max' hL at hj
      have hji : a j < a i := hj.symm ▸ hTop.2
      have hle : b j ≤ a i :=
        hLE j (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha i,hji⟩))
      refine ⟨j,Or.inl (le_antisymm hle ?_)⟩
      by_contra! hbi
      rcases Finset.mem_insert.mp (hb j) with h | h
      · exact (not_lt_of_ge (h ▸ hle)) (hWin i).2
      · obtain ⟨hbA,hjb⟩ := Finset.mem_filter.mp h
        have hbL : b j ∈ L := Finset.mem_filter.mpr ⟨hbA,hbi⟩
        exact (not_lt_of_ge (hj.symm ▸ L.le_max' _ hbL)) hjb
  · intro z hz hOff
    let θ := if m ≤ arg z then arg z else arg z+2*Real.pi
    have hθ : site θ = z := by
      dsimp [θ]
      split
      · exact site_arg_eq hz
      · rw [site_add_turn]
        exact site_arg_eq hz
    have hθWin : θ ∈ Ico m u := by
      dsimp [θ,u]
      split_ifs with h
      · exact ⟨h,by linarith [arg_le_pi z]⟩
      · exact ⟨by linarith [neg_pi_lt_arg z],by linarith⟩
    have hθm : m < θ := by
      apply lt_of_le_of_ne hθWin.1
      intro he
      exact hOff i₀ ((haSite i₀).symm.trans
        (by rw [hmin,he,hθ]))
    have hNoA : θ ∉ A := by
      intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact hOff i ((haSite i).symm.trans (by rw [hi,hθ]))
    let L := A.filter fun t => t < θ
    have hL : L.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨A.min'_mem hA,hθm⟩⟩
    have hTop := Finset.mem_filter.mp (L.max'_mem hL)
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hTop.1
    refine ⟨j,θ,hθ,?_,?_⟩
    · exact hj.symm ▸ hTop.2
    · by_contra! he
      rcases Finset.mem_insert.mp (hb j) with h | h
      · exact (not_lt_of_ge (h ▸ he)) hθWin.2
      · obtain ⟨hbA,hjb⟩ := Finset.mem_filter.mp h
        have hne : b j ≠ θ := fun e => hNoA (e ▸ hbA)
        have hbL : b j ∈ L := Finset.mem_filter.mpr ⟨hbA,lt_of_le_of_ne he hne⟩
        have hmax := L.le_max' (b j) hbL
        exact (not_lt_of_ge (hj.symm ▸ hmax)) hjb
end Krzyz.Proofs.RealPhaseGapGeometry
end Replay_RealPhaseGapGeometry
noncomputable section Replay_ActualPhaseGapClassification
namespace Krzyz.Proofs.ActualPhaseGapClassification
open Complex Set AtomMotion ContourAtomMotion
theorem exists_two_crossings_per_atom_gap_with_predecessor {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) (p : Shape ι)
    (hMax : NormalizedGlobalMaximizer n (diskFunction p))
    (hMass : ∀ i, 0 < p.2 i)
    (hSite : Function.Injective fun i => site (p.1 i)) :
    ∃ (m : ℝ) (a b l r : ι → ℝ),
      (∀ i, site (a i) = site (p.1 i)) ∧
      (∀ i, ∃ j, site (b i) = site (p.1 j)) ∧
      (∀ j t, t ∈ Ioo (a j) (b j) → ∀ i, site (p.1 i) ≠ site t) ∧
      (∀ i, a i ∈ Ico m (m+2*Real.pi)) ∧ (∀ i, b i ≤ m+2*Real.pi) ∧
      (∀ i, ∃ j, b j = a i ∨ b j = a i+2*Real.pi) ∧
      (∀ z : ℂ, ‖z‖ = 1 → (∀ i, site (p.1 i) ≠ z) →
        ∃ (j : ι) (t : ℝ), site t = z ∧ t ∈ Ioo (a j) (b j)) ∧
      (∀ i, a i < l i ∧ l i < r i ∧ r i < b i) ∧
      (∀ i t, t ∈ Ioo (a i) (b i) →
        (phaseDeriv n p (site t) = 0 ↔ t = l i ∨ t = r i)) ∧
      (∀ i t, t ∈ Ioo (l i) (r i) → 0 < (phaseDeriv n p (site t)).re) ∧
      ∀ i t, t ∈ Ioo (a i) (b i) → t < l i ∨ r i < t → (phaseDeriv n p (site t)).re < 0 := by
  obtain ⟨m,a,b,hA,_,hB,hGap,hWin,hBound,hPred,hCover⟩ :=
    RealPhaseGapGeometry.exists_atom_gap_cover_with_predecessor p
  have hClass (z : ℂ) (hoff : ∀ i, site (p.1 i) ≠ z) (hz : phaseDeriv n p z = 0) :
      ‖z‖ = 1 ∧ analyticOrderAt (phaseDeriv n p) z = 1 :=
    ActualPhaseCrossings.unit_and_simple_of_actual_phase_zero n hn p hMax hMass hSite hoff hz
  have hEnds := RealPhaseGap.two_actual_crossings_per_atom_gap_of_cover n hn p hMass hSite
    (fun z hoff hzero => (hClass z hoff hzero).2) a b hGap
    (fun z hoff hz => hCover z (hClass z hoff hz).1 hoff)
  choose l r hL hR hLR hZeros hPos hNeg using hEnds
  exact ⟨m,a,b,l,r,hA,hB,hGap,hWin,hBound,hPred,hCover,
    fun i => ⟨(hL i).1,hLR i,(hR i).2⟩,hZeros,hPos,hNeg⟩
end Krzyz.Proofs.ActualPhaseGapClassification
end Replay_ActualPhaseGapClassification
