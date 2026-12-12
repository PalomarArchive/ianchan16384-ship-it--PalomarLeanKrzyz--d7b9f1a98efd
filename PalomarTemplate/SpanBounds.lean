module

public import Krzyz.ContactGeometry

/-! # Outer pairs and large span bounds -/

@[expose] public section

set_option maxHeartbeats 1600000

-- Source file: OuterPairArithmetic.lean
section Source_OuterPairArithmetic

namespace Krzyz.OuterPair
open Lean.Grind
section Polynomial
variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
local instance OuterPairArithmeticIntCast {T : Type _} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast
local instance OuterPairArithmeticNatCast {T : Type _} [Lean.Grind.Semiring T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 101) OuterPairArithmeticOfNat {T : Type _} [Lean.Grind.Field T] (n : Nat) [Nat.AtLeastTwo n] : OfNat T n := Lean.Grind.Semiring.ofNat n
def quartic (u : R) : R :=
  -39481*u^4 + 70614*u^3 - 36385*u^2 + 6624*u - 256
def aCoeff (u : R) : R := 213*u^2 - 191*u + 16
def dCoeff (u : R) : R := 23*u^3 - 42*u^2 + 27*u + 2
theorem monomials {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x^4 ∧ 0 ≤ x^3*y ∧ 0 ≤ x^2*y^2 ∧ 0 ≤ x*y^3 ∧ 0 ≤ y^4 := by
  have hxx : 0 ≤ x^2 := Lean.Grind.OrderedRing.sq_nonneg
  have hyy : 0 ≤ y^2 := Lean.Grind.OrderedRing.sq_nonneg
  have hxxx := Lean.Grind.OrderedRing.mul_nonneg hxx hx
  have hyyy := Lean.Grind.OrderedRing.mul_nonneg hyy hy
  have hm0 := Lean.Grind.OrderedRing.mul_nonneg hxx hxx
  have hm1 := Lean.Grind.OrderedRing.mul_nonneg hxxx hy
  have hm2 := Lean.Grind.OrderedRing.mul_nonneg hxx hyy
  have hm3 := Lean.Grind.OrderedRing.mul_nonneg hx hyyy
  have hm4 := Lean.Grind.OrderedRing.mul_nonneg hyy hyy
  grind
theorem quarticOnInterval (u : R) (hlo : 1 ≤ 12*u) (hhi : u ≤ 1) :
    0 ≤ quartic u := by
  by_cases hsplit : 3*u ≤ 1
  · let x := 4-12*u
    let y := 12*u-1
    have hx : 0 ≤ x := by dsimp [x]; grind
    have hy : 0 ≤ y := by dsimp [y]; grind
    obtain ⟨h0,h1,h2,h3,h4⟩ := monomials hx hy
    have hid : 36^4 * quartic u =
        1706303*x^4 + 16879928*x^3*y + 13993968*x^2*y^2 +
        2788352*x*y^3 + 770048*y^4 := by
      dsimp [x, y, quartic]
      grind
    grind
  · let x := 3-3*u
    let y := 3*u-1
    have hx : 0 ≤ x := by dsimp [x]; grind
    have hy : 0 ≤ y := by dsimp [y]; grind
    obtain ⟨h0,h1,h2,h3,h4⟩ := monomials hx hy
    have hid : 6^4 * quartic u =
        3008*x^4 + 15072*x^3*y + 311868*x^2*y^2 +
        1021896*x*y^3 + 90396*y^4 := by
      dsimp [x, y, quartic]
      grind
    grind
theorem ratioPolynomial (u w : R) (hu : 0 ≤ u) (hu' : u ≤ 1) (hw : 0 ≤ w) :
    22*u*w*(1-u)*(2+u*w-w^2) ≤ (2+u*w)*(u+w)*(2+u*w+w) := by
  let a := aCoeff u
  let d := dCoeff u
  let T := 16*u + a*w + 4*d*w^2
  have hd : 0 < d := by
    have hs : 0 ≤ (23*u-21)^2 := Lean.Grind.OrderedRing.sq_nonneg
    have hp : 0 ≤ (23*u-21)^2+180 := by grind
    have hpos := Lean.Grind.OrderedRing.mul_nonneg hu hp
    have hid : 23*(d-2) = u*((23*u-21)^2+180) := by
      dsimp [d, dCoeff]
      grind
    grind
  have ht : 0 ≤ T := by
    by_cases hsmall : 12*u ≤ 1
    · have hs : 0 ≤ u^2 := Lean.Grind.OrderedRing.sq_nonneg
      have ha : 0 ≤ a := by dsimp [a, aCoeff]; grind
      have haw := Lean.Grind.OrderedRing.mul_nonneg ha hw
      have hd' : 0 ≤ d := by grind
      have hww : 0 ≤ w^2 := Lean.Grind.OrderedRing.sq_nonneg
      have hdw := Lean.Grind.OrderedRing.mul_nonneg hd' hww
      dsimp [T]
      grind
    · have hq := quarticOnInterval u (by grind) hu'
      have hs : 0 ≤ (a + 8*d*w)^2 := Lean.Grind.OrderedRing.sq_nonneg
      have hid : (16*d)*T = (a+8*d*w)^2 + quartic u := by
        dsimp [T, a, d, quartic, aCoeff, dCoeff]
        grind
      apply Classical.byContradiction
      intro hneg
      have hTneg : T < 0 := by grind
      have hd16 : 0 < 16*d := by grind
      have hprod := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hTneg hd16
      grind
  have hfactor : 0 ≤ 23-21*u := by grind
  have h1 := Lean.Grind.OrderedRing.mul_nonneg hu hfactor
  have h2 := Lean.Grind.OrderedRing.mul_nonneg h1 hw
  have hs : 0 ≤ (2*w-1)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have h3 := Lean.Grind.OrderedRing.mul_nonneg h2 hs
  have hid : 4*((2+u*w)*(u+w)*(2+u*w+w)-22*u*w*(1-u)*(2+u*w-w^2)) =
      T + (u*(23-21*u)*w)*(2*w-1)^2 := by
    dsimp [T, a, d, aCoeff, dCoeff]
    grind
  grind
theorem endpointRatioNumerators (r w : R) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    22*r*((1-r)*w-2*r)*(2-(1-r)*w^2) ≤
      (2*r+(1-r)*w^2)*(2+(1-r)*w) := by
  let f := (1-r)*w
  have hf : 0 ≤ f := Lean.Grind.OrderedRing.mul_nonneg (by grind) hw
  have hf1 : f ≤ 1 := by
    have hrw := Lean.Grind.OrderedRing.mul_nonneg hr hw
    dsimp [f]
    grind
  by_cases hsmall : f ≤ 2*r
  · have hfw := Lean.Grind.OrderedRing.mul_nonneg hf hw
    have hfw' := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ 1-f by grind) hw
    have right1 : 0 ≤ 2*r+f*w := by grind
    have right2 : 0 ≤ 2+f := by grind
    have hrhs := Lean.Grind.OrderedRing.mul_nonneg right1 right2
    have hneg := Lean.Grind.OrderedRing.mul_nonneg hr (show 0 ≤ 2*r-f by grind)
    have hleft := Lean.Grind.OrderedRing.mul_nonneg hneg (show 0 ≤ 2-f*w by grind)
    dsimp [f] at *
    grind
  · have hfpos : 0 < f := by grind
    have hfne : f ≠ 0 := by grind
    let u := 2*r/f
    have huEq : u*f = 2*r := by
      dsimp [u]
      grind [Lean.Grind.Field.mul_inv_cancel]
    have hu : 0 ≤ u := by
      apply Classical.byContradiction
      intro h
      have hp := Lean.Grind.OrderedRing.mul_neg_of_neg_of_pos (show u < 0 by grind) hfpos
      grind
    have hu1 : u ≤ 1 := by
      apply Classical.byContradiction
      intro h
      have hp := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right (show 1 < u by grind) hfpos
      grind
    let C := (2*r+(1-r)*w^2)*(2+(1-r)*w)-22*r*((1-r)*w-2*r)*(2-(1-r)*w^2)
    let H := (2+u*w)*(u+w)*(2+u*w+w)-22*u*w*(1-u)*(2+u*w-w^2)
    have hH : 0 ≤ H := by
      have hp := ratioPolynomial u w hu hu1 hw
      dsimp [H]
      grind
    have hid : (2+u*w)*C = (1-r)^2*w*H := by
      have hrel : u*((1-r)*w) = 2*r := huEq
      dsimp [C, H]
      grind
    have hsq : 0 ≤ (1-r)^2 := Lean.Grind.OrderedRing.sq_nonneg
    have hprod := Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg hsq hw) hH
    have huw := Lean.Grind.OrderedRing.mul_nonneg hu hw
    have hC : 0 ≤ C := by
      apply Classical.byContradiction
      intro h
      have hp := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left
        (show C < 0 by grind) (show 0 < 2+u*w by grind)
      grind
    dsimp [C] at hC
    grind
theorem normalizedRootBound (r b S V : R)
    (hr : 0 < r) (hr' : r < 1) (hb : r ≤ b) (hb' : b ≤ 1) (hS : 0 ≤ S)
    (hsq : 2*(1-r)*S^2 = (1+b)*(b-r)) (hV : V*b = S) :
    22*r*(V-1) ≤ 1-S := by
  have hd : 0 < 1+b := by grind
  have hdne : 1+b ≠ 0 := by grind
  let w := 2*S/(1+b)
  have hwEq : w*(1+b) = 2*S := by dsimp [w]; grind [Lean.Grind.Field.mul_inv_cancel]
  have hw : 0 ≤ w := by
    apply Classical.byContradiction
    intro h
    have hp := Lean.Grind.OrderedRing.mul_neg_of_neg_of_pos (show w < 0 by grind) hd
    grind
  have hbr : 0 < (1-r)*(1+b) := Lean.Grind.OrderedRing.mul_pos (by grind) hd
  have hden : (1-r)*(1+b)*w^2 = 2*(b-r) := by
    have hsq' : (1+b)*((1-r)*(1+b)*w^2-2*(b-r)) = 0 := by grind
    grind [Lean.Grind.Field.mul_inv_cancel (a := 1+b) hdne]
  have hprod := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ 1-b by grind)
      (show 0 ≤ 1+r by grind)
  have hw' : w ≤ 1 := by
    apply Classical.byContradiction
    intro h
    have hwpos : 0 < w := by grind
    have hww := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right (show 1 < w by grind) hwpos
    have hlarge := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left (show 1 < w^2 by grind) hbr
    grind
  let A := 2-(1-r)*w^2
  let B := 2*r+(1-r)*w^2
  let C := B*(2+(1-r)*w)-22*r*((1-r)*w-2*r)*A
  have hc : 0 ≤ C := by
    have hc' := endpointRatioNumerators r w (by grind) (by grind) hw hw'
    dsimp [C,A,B]
    grind
  have hA : 0 < A := by
    have hww := Lean.Grind.OrderedRing.mul_nonneg hw (show 0 ≤ 1-w by grind)
    have hrww := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ r by grind)
        (show 0 ≤ w^2 from Lean.Grind.OrderedRing.sq_nonneg)
    dsimp [A]
    grind
  have hB : 0 < B := by
    have hp := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ 1-r by grind)
        (show 0 ≤ w^2 from Lean.Grind.OrderedRing.sq_nonneg)
    dsimp [B]
    grind
  have hSA : S*A = (1+r)*w := by dsimp [A]; grind
  have hVB : V*B = (1+r)*w := by
    have hbne : b ≠ 0 := by grind
    have hid : b*(V*B-(1+r)*w) = 0 := by dsimp [B]; grind
    grind [Lean.Grind.Field.mul_inv_cancel (a := b) hbne]
  have hid : ((1-S)-22*r*(V-1))*(A*B) = (1-w)*C := by
    dsimp [C,A,B] at *
    grind
  have hnonneg := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ 1-w by grind) hc
  apply Classical.byContradiction
  intro h
  have hneg := Lean.Grind.OrderedRing.mul_neg_of_neg_of_pos
      (show (1-S)-22*r*(V-1) < 0 by grind) (Lean.Grind.OrderedRing.mul_pos hA hB)
  grind
theorem singleGapAtHeight (r t b S V : R) (hr : 0 < r) (hr' : r < 1)
    (ht : 0 < t) (ht' : t < 1) (hb : 0 ≤ b) (hS : 0 ≤ S)
    (hbEq : b^2 = 1-(1-r^2)*t) (hSEq : 2*S^2 = 1+b-(1+r)*t)
    (hV : V*b = S) : S < 1 ∧ 22*r*(V-1) ≤ 1-S := by
  have hrpm := Lean.Grind.OrderedRing.mul_pos (show 0 < 1-r by grind) (show 0 < 1+r by grind)
  have hr2 : 0 < 1-r^2 := by grind
  have hbLt : b < 1 := by
    have hp := Lean.Grind.OrderedRing.mul_pos hr2 ht
    apply Classical.byContradiction
    intro h
    have hbig := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ b-1 by grind) (show 0 ≤ b+1 by grind)
    grind
  have hrb : r ≤ b := by
    have hp := Lean.Grind.OrderedRing.mul_pos hr2 (show 0 < 1-t by grind)
    apply Classical.byContradiction
    intro h
    have hsmall := Lean.Grind.OrderedRing.mul_pos (show 0 < r-b by grind) (show 0 < r+b by grind)
    grind
  have hsroot : 2*(1-r)*S^2 = (1+b)*(b-r) := by grind
  have hSLt : S < 1 := by
    have hp := Lean.Grind.OrderedRing.mul_pos (show 0 < 1-b by grind) (show 0 < 2+b-r by grind)
    apply Classical.byContradiction
    intro h
    have hbig := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ S-1 by grind) (show 0 ≤ 1+S by grind)
    have hbad := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ 1-r by grind) (show 0 ≤ S^2-1 by grind)
    grind
  exact ⟨hSLt, normalizedRootBound r b S V hr hr' hrb (by grind) hS hsroot hV⟩
theorem pairedDecrease (b₁ b₂ p₁ p₂ c₁ c₂ d₁ d₂ : R) (hb₂ : 0 ≤ b₂)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hc₂ : 0 ≤ c₂)
    (hp₁ : 22*p₁ ≤ b₁) (hp₂ : 22*p₂ ≤ b₂)
    (hbudget : d₁*b₁+c₂*b₂ < 22*c₁*b₁) :
    0 < c₁*b₁-d₁*p₁+d₂*b₂-c₂*p₂ := by
  have h1 := Lean.Grind.OrderedRing.mul_nonneg hd₁ (show 0 ≤ b₁-22*p₁ by grind)
  have h2 := Lean.Grind.OrderedRing.mul_nonneg hc₂ (show 0 ≤ b₂-22*p₂ by grind)
  have h3 := Lean.Grind.OrderedRing.mul_nonneg hd₂ hb₂
  grind
end Polynomial
noncomputable section Table
def width : Rat := 881/500
def nearMin : Rat := 27/5
def shiftedMin : Rat := 241/50
def tailShift : Rat := 53/25
def cutoffRatio (lo pole : Rat) : Rat :=
  pole*(lo+pole)*((231/269)*lo-2*tailShift)^2 /
    (tailShift*(lo+tailShift)*(lo+2*pole)^2)
def offsetBound (hi pole offset : Rat) : Rat :=
  let a := pole/(hi+pole)*((hi-nearMin)/nearMin)^2
  let b := ((1+pole/nearMin)/(1+pole/(hi-nearMin)))^2
  a*(nearMin/(nearMin+offset))^2 + b*(1+offset/shiftedMin)^3
def RowOK (first last : Nat) (lo hi pole gLower fZeroUpper fEndUpper : Rat) : Prop :=
  lo ≤ 2*(333/106)*(first : Rat)-width ∧
  2*(22/7)*(last : Rat)+width ≤ hi ∧
  lo ≥ 233/10 ∧ pole ≥ 13/4 ∧ (231/269)*lo-2*tailShift > 0 ∧
  1 < gLower ∧ gLower < cutoffRatio lo pole ∧
  offsetBound hi pole 0 < fZeroUpper ∧ fZeroUpper < 22 ∧
  offsetBound hi pole width < fEndUpper ∧ fEndUpper < 22
theorem fiveRows :
    RowOK 4 4 (233/10) 27 21 (1006/1000) (1315/100) (1963/100) ∧
    RowOK 5 10 (296/10) (647/10) (35/4) (1008/1000) (1959/100) (2145/100) ∧
    RowOK 11 23 (673/10) (1464/10) (33/8) (1005/1000) (2163/100) (1811/100) ∧
    RowOK 24 28 149 (1778/10) (27/8) (1012/1000) (2153/100) (1727/100) ∧
    RowOK 29 29 (1804/10) (1841/10) (13/4) (1002/1000) (2148/100) (1711/100) := by
  unfold RowOK
  decide +kernel
theorem spanCover (m : Nat) (hlo : 4 ≤ m) (hhi : m ≤ 29) :
    m = 4 ∨ (5 ≤ m ∧ m ≤ 10) ∨ (11 ≤ m ∧ m ≤ 23) ∨
    (24 ≤ m ∧ m ≤ 28) ∨ m = 29 := by omega
end Table
end Krzyz.OuterPair

end Source_OuterPairArithmetic

-- Source file: KrzyzEndpointWeights.lean
section Source_KrzyzEndpointWeights

namespace Krzyz.HandEstimates
noncomputable def endpointWeight (h k v : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt ((h^2 + v^2)*(k^2 + v^2)) + h*k - v^2) /
    (2*(h^2 + v^2)))
theorem endpointWeight_zero {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    endpointWeight h k 0 = Real.sqrt (k/h) := by
  unfold endpointWeight
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, sub_zero]
  rw [← mul_pow, Real.sqrt_sq (mul_pos hh hk).le]
  congr 1
  field_simp [hh.ne']
  ring
theorem middle_weight_lt {h k v : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hv : 0 < v) (hthree : h ≤ 3*k) : endpointWeight h k v < endpointWeight h k 0 := by
  rw [endpointWeight_zero hh hk]
  unfold endpointWeight
  apply (Real.sqrt_lt_sqrt_iff_of_pos (div_pos hk hh)).2
  apply (div_lt_iff₀ (show 0 < 2*(h^2+v^2) by positivity)).2
  let U := h*k + (1+2*(k/h))*v^2
  have hU : 0 < U := by dsimp [U]; positivity
  have hgap : 0 < (3*k-h)*(h+k)*v^2 + 4*(k/h)*(1+k/h)*v^4 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (sub_nonneg.2 hthree) (add_pos hh hk).le)
      (sq_nonneg v)) (by positivity)
  have hid : U^2-(h^2+v^2)*(k^2+v^2) =
      (3*k-h)*(h+k)*v^2 + 4*(k/h)*(1+k/h)*v^4 := by
    dsimp only [U]
    field_simp [hh.ne']
    ring
  have hroot : Real.sqrt ((h^2+v^2)*(k^2+v^2)) < U :=
    (Real.sqrt_lt' hU).2 (by linarith only [hid, hgap])
  have heq : U = (k/h)*(2*(h^2+v^2)) - h*k + v^2 := by
    dsimp only [U]
    field_simp [hh.ne']
    ring
  linarith only [hroot, heq]
theorem endpointWeight_comparison {h k v : ℝ} (hh : 0 < h) (hhk : h ≤ k) (hv : 0 < v) :
    0 < Real.sqrt (k/h) - endpointWeight h k v ∧
    22*(endpointWeight k h v - Real.sqrt (h/k)) ≤ Real.sqrt (k/h) - endpointWeight h k v := by
  have hk := lt_of_lt_of_le hh hhk
  let a := h^2 + v^2
  let c := k^2 + v^2
  let X := Real.sqrt (a*c)
  let N := X + h*k - v^2
  let d := Real.sqrt (k/h)
  let q := Real.sqrt (N/(2*a))
  let p := Real.sqrt (N/(2*c))
  have ha : 0 < a := add_pos (sq_pos_of_pos hh) (sq_pos_of_pos hv)
  have hc : 0 < c := add_pos (sq_pos_of_pos hk) (sq_pos_of_pos hv)
  have hX : X^2 = a*c := Real.sq_sqrt (mul_pos ha hc).le
  have hXpos : 0 ≤ X := Real.sqrt_nonneg _
  have hd : 0 < d := Real.sqrt_pos.2 (div_pos hk hh)
  have hd2 : d^2 = k/h := Real.sq_sqrt (div_pos hk hh).le
  have hN : 0 ≤ N := by
    have hdiff : (h*k-v^2)^2 < X^2 := by
      rw [hX]
      dsimp [a, c]
      nlinarith only [mul_pos (sq_pos_of_pos (add_pos hh hk)) (sq_pos_of_pos hv)]
    by_contra! hn
    have hn' : X < -(h*k-v^2) := by dsimp [N] at hn; linarith only [hn]
    have hp := mul_self_lt_mul_self hXpos hn'
    nlinarith only [hp, hdiff]
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq2 : q^2 = N/(2*a) := Real.sq_sqrt (div_nonneg hN (by linarith only [ha]))
  have hp2 : p^2 = N/(2*c) := Real.sq_sqrt (div_nonneg hN (by linarith only [hc]))
  have hqp : q*a = p*X := by
    apply (sq_eq_sq₀ (mul_nonneg hq ha.le) (mul_nonneg hp hXpos)).1
    rw [mul_pow, mul_pow, hq2, hp2, hX]
    field_simp [ha.ne', hc.ne']
  let r := h/k
  let t := v^2/a
  let b := r*X/a
  let S := q/d
  let V := p*d
  have hr : 0 < r := div_pos hh hk
  have ht : 0 < t := div_pos (sq_pos_of_pos hv) ha
  have ht' : t < 1 := (div_lt_one ha).2 (by dsimp [a]; linarith only [sq_pos_of_pos hh])
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hr.le hXpos) ha.le
  have hS : 0 ≤ S := div_nonneg hq hd.le
  have hbEq : b^2 = 1-(1-r^2)*t := by
    dsimp only [b, r, t]
    rw [div_pow, mul_pow, hX, div_pow]
    field_simp [ha.ne', hk.ne']
    dsimp [a, c]
    ring
  have hSEq : 2*S^2 = 1+b-(1+r)*t := by
    dsimp only [S, b, r, t]
    rw [div_pow, hq2, hd2]
    field_simp [hh.ne', hk.ne', ha.ne']
    dsimp [N, a]
    ring
  have hrd2 : r*d^2 = 1 := by
    dsimp only [r]
    rw [hd2]
    field_simp [hh.ne', hk.ne']
  have hrd : r*d = 1/d := (eq_div_iff hd.ne').2 (by calc
    r*d*d = r*d^2 := by ring
    _ = 1 := hrd2)
  have hVEq : V*b = S := by
    apply (eq_div_iff hd.ne').2
    calc
      V*b*d = (p*X/a)*(r*d^2) := by dsimp only [V, b]; ring
      _ = q := by rw [hrd2, mul_one]; exact (div_eq_iff ha.ne').2 hqp.symm
  have hNorm : S < 1 ∧ 22*r*(V-1) ≤ 1-S := by
    rcases lt_or_eq_of_le hhk with hlt | heq
    · exact Krzyz.OuterPair.singleGapAtHeight r t b S V hr ((div_lt_one hk).2 hlt)
        ht ht' hb hS hbEq hSEq hVEq
    · have hr1 : r = 1 := (div_eq_one_iff_eq hk.ne').2 heq
      have hb1sq : b^2 = (1:ℝ)^2 := by rw [hr1] at hbEq; simpa using hbEq
      have hb1 := (sq_eq_sq₀ hb zero_le_one).1 hb1sq
      have hVS : V = S := by simpa only [hb1, mul_one] using hVEq
      rw [hr1, hb1] at hSEq
      have hslt : S < 1 := by nlinarith only [hSEq, ht, sq_nonneg (S-1)]
      exact ⟨hslt, by rw [hr1, hVS]; linarith only [hslt]⟩
  have hsmall : q < d := (div_lt_one hd).1 hNorm.1
  have hrec : Real.sqrt (h/k) = 1/d := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg zero_le_one hd.le)).1
    rw [Real.sq_sqrt hr.le, div_pow, hd2, one_pow]
    change h/k = 1/(k/h)
    field_simp [hh.ne', hk.ne']
  have hweak : 22*(p-1/d) ≤ d-q := calc
    22*(p-1/d) = 22*(p*(r*d^2)-r*d) := by rw [hrd2, mul_one, hrd]
    _ = 22*r*(V-1)*d := by dsimp only [V]; ring
    _ ≤ (1-S)*d := mul_le_mul_of_nonneg_right hNorm.2 hd.le
    _ = d-q := by dsimp only [S]; field_simp [hd.ne']
  have hforward : endpointWeight h k v = q := rfl
  have hbackward : endpointWeight k h v = p := by
    change Real.sqrt ((Real.sqrt (c*a) + k*h - v^2)/(2*c)) = p
    rw [mul_comm c a, mul_comm k h]
  rw [hforward, hbackward, hrec]
  exact ⟨sub_pos.2 hsmall, hweak⟩
noncomputable def strongDrop (h k v : ℝ) : ℝ := Real.sqrt (k/h) - endpointWeight h k v
theorem reflected_weights_lt_of_budget {h₁ k₁ h₂ k₂ v C₁ D₁ C₂ D₂ : ℝ}
    (hh₁ : 0 < h₁) (hk₁ : h₁ ≤ k₁) (hh₂ : 0 < h₂) (hk₂ : h₂ ≤ k₂) (hv : 0 < v)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hC₂ : 0 ≤ C₂)
    (hbudget : D₁ * strongDrop h₁ k₁ v + C₂ * strongDrop h₂ k₂ v <
        22*C₁ * strongDrop h₁ k₁ v) :
    C₁*endpointWeight h₁ k₁ v + D₁*endpointWeight k₁ h₁ v +
      (C₂*endpointWeight k₂ h₂ v + D₂*endpointWeight h₂ k₂ v) <
    C₁*endpointWeight h₁ k₁ 0 + D₁*endpointWeight k₁ h₁ 0 +
      (C₂*endpointWeight k₂ h₂ 0 + D₂*endpointWeight h₂ k₂ 0) := by
  have h₁' := endpointWeight_comparison hh₁ hk₁ hv
  have h₂' := endpointWeight_comparison hh₂ hk₂ hv
  have hs := Krzyz.OuterPair.pairedDecrease (strongDrop h₁ k₁ v) (strongDrop h₂ k₂ v)
    (endpointWeight k₁ h₁ v - Real.sqrt (h₁/k₁))
    (endpointWeight k₂ h₂ v - Real.sqrt (h₂/k₂)) C₁ C₂ D₁ D₂ h₂'.1.le
    hD₁ hD₂ hC₂ h₁'.2 h₂'.2 hbudget
  rw [endpointWeight_zero hh₁ (hh₁.trans_le hk₁), endpointWeight_zero (hh₁.trans_le hk₁) hh₁,
    endpointWeight_zero hh₂ (hh₂.trans_le hk₂), endpointWeight_zero (hh₂.trans_le hk₂) hh₂]
  dsimp only [strongDrop] at hs
  linarith only [hs]
end Krzyz.HandEstimates

end Source_KrzyzEndpointWeights

-- Source file: KrzyzCoefficientBounds.lean
section Source_KrzyzCoefficientBounds

namespace Krzyz.HandEstimates
noncomputable def leftCoefficient (L pole l : ℝ) :=
  (L+pole)*l^2 / (L*(l+pole)^2)
noncomputable def rightCoefficient (L pole l : ℝ) :=
  pole*(L-l)^2 / (L*(l+pole)^2)
theorem chord_coefficient_bounds {c x l₁ l₂ L U pole K : ℝ}
    (hc : 0 < c) (hx : 0 ≤ x) (hl₁ : c+x ≤ l₁) (horder : l₁ ≤ l₂)
    (hl₂ : l₂ ≤ L-c) (hU : L ≤ U) (hpole : 0 ≤ pole) (hK : pole ≤ K) :
    rightCoefficient L pole l₁ / leftCoefficient L pole l₁ ≤
        K/(U+K)*((U-c)/c)^2*(c/(c+x))^2 ∧
    leftCoefficient L pole l₂ / leftCoefficient L pole l₁ ≤
        ((1+K/c)/(1+K/(U-c)))^2 := by
  have hcx : 0 < c+x := add_pos_of_pos_of_nonneg hc hx
  have h1 : 0 < l₁ := hcx.trans_le hl₁
  have h2 : 0 < l₂ := h1.trans_le horder
  have hL : 0 < L := by linarith only [hc, h2, hl₂]
  have hUc : 0 < U-c := by linarith only [hl₂, h2, hU]
  have hLc : 0 < L-c := h2.trans_le hl₂
  have hK0 : 0 ≤ K := hpole.trans hK
  have hLl : 0 < L+pole := add_pos_of_pos_of_nonneg hL hpole
  have hLK : 0 < L+K := add_pos_of_pos_of_nonneg hL hK0
  have hUK : 0 < U+K := add_pos_of_pos_of_nonneg (hL.trans_le hU) hK0
  have h1pole : 0 < l₁+pole := add_pos_of_pos_of_nonneg h1 hpole
  have h2pole : 0 < l₂+pole := add_pos_of_pos_of_nonneg h2 hpole
  have h2K : 0 < l₂+K := add_pos_of_pos_of_nonneg h2 hK0
  have hscale : pole/(L+pole) ≤ K/(L+K) := (div_le_div_iff₀ hLl hLK).2
    (by nlinarith only [mul_nonneg hL.le (sub_nonneg.2 hK)])
  have hdist : (L-l₁)/l₁ ≤ (L-c)/(c+x) := div_le_div₀ hLc.le
    (by linarith only [hx, hl₁]) hcx hl₁
  have hlen : (L-c)/(L+K) ≤ (U-c)/(U+K) := (div_le_div_iff₀ hLK hUK).2
    (by nlinarith only [mul_nonneg (sub_nonneg.2 hU) (add_nonneg hc.le hK0)])
  constructor
  · calc
      rightCoefficient L pole l₁ / leftCoefficient L pole l₁ =
          pole/(L+pole)*((L-l₁)/l₁)^2 := by
        unfold rightCoefficient leftCoefficient
        field_simp [hL.ne', hLl.ne', h1pole.ne', h1.ne']
      _ ≤ K/(L+K)*((L-c)/(c+x))^2 := mul_le_mul hscale
        ((sq_le_sq₀ (div_nonneg (by linarith only [hc, horder, hl₂]) h1.le)
          (div_nonneg hLc.le hcx.le)).2 hdist) (sq_nonneg _) (div_nonneg hK0 hLK.le)
      _ = K/(c+x)^2*((L-c)*((L-c)/(L+K))) := by
        field_simp [hcx.ne', hLK.ne']
      _ ≤ K/(c+x)^2*((U-c)*((U-c)/(U+K))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [hU]) hlen
          (div_nonneg hLc.le hLK.le) hUc.le) (div_nonneg hK0 (sq_nonneg _))
      _ = K/(U+K)*((U-c)/c)^2*(c/(c+x))^2 := by
        field_simp [hc.ne', hcx.ne', hUK.ne']
  · have hshift : (l₁+pole)/(l₂+pole) ≤ (l₁+K)/(l₂+K) :=
      (div_le_div_iff₀ h2pole h2K).2
        (by nlinarith only [mul_nonneg (sub_nonneg.2 horder) (sub_nonneg.2 hK)])
    have hnum : 1+K/l₁ ≤ 1+K/c := add_le_add_right
      (div_le_div_of_nonneg_left hK0 hc (by linarith only [hx, hl₁])) _
    have hden : 1+K/(U-c) ≤ 1+K/l₂ := add_le_add_right
      (div_le_div_of_nonneg_left hK0 h2 (by linarith only [hl₂, hU])) _
    have hratio : (l₂/l₁)*((l₁+K)/(l₂+K)) = (1+K/l₁)/(1+K/l₂) := by
      field_simp [h1.ne', h2.ne', h2K.ne']
    have hbd : (l₂/l₁)*((l₁+pole)/(l₂+pole)) ≤ (1+K/c)/(1+K/(U-c)) := calc
      _ ≤ (l₂/l₁)*((l₁+K)/(l₂+K)) := mul_le_mul_of_nonneg_left hshift (div_nonneg h2.le h1.le)
      _ = _ := hratio
      _ ≤ _ := div_le_div₀ (by positivity) hnum (by positivity) hden
    calc
      leftCoefficient L pole l₂ / leftCoefficient L pole l₁ =
          ((l₂/l₁)*((l₁+pole)/(l₂+pole)))^2 := by
        unfold leftCoefficient
        field_simp [hL.ne', hLl.ne', h1pole.ne', h2pole.ne', h1.ne']
      _ ≤ _ := (sq_le_sq₀ (by positivity) (by positivity)).2 hbd
end Krzyz.HandEstimates

end Source_KrzyzCoefficientBounds

-- Source file: OuterPairConvexity.lean
section Source_OuterPairConvexity

namespace Krzyz.OuterPair
open Lean.Grind
variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
local instance OuterPairConvexityIntCast {T : Type _} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast
local instance OuterPairConvexityNatCast {T : Type _} [Lean.Grind.Semiring T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 101) OuterPairConvexityOfNat {T : Type _} [Lean.Grind.Field T] (n : Nat) [Nat.AtLeastTwo n] : OfNat T n := Lean.Grind.Semiring.ofNat n
def offsetEnvelope (A B c g x : R) : R :=
  A * (c / (c + x))^2 + B * (1 + x/g)^3
theorem reciprocalSquareChord {c H x : R}
    (hc : 0 < c) (hx : 0 ≤ x) (hxH : x ≤ H) :
    H * (c / (c+x))^2 ≤ (H-x) + x * (c / (c+H))^2 := by
  let u := c / (c+x)
  let v := c / (c+H)
  have hcx : c+x ≠ 0 := by grind
  have hcH : c+H ≠ 0 := by grind
  have scaledSquare (a : R) (ha : a ≠ 0) : (c/a)^2 * a^2 = c^2 := calc
    _ = ((c/a)*a)^2 := by grind only
    _ = c^2 := by rw [Lean.Grind.Field.div_mul_cancel ha]
  have hu : u^2 * (c+x)^2 = c^2 := scaledSquare _ hcx
  have hv : v^2 * (c+H)^2 = c^2 := scaledSquare _ hcH
  let gap := (H-x) + x*v^2 - H*u^2
  have hfactor : gap * ((c+H)^2 * (c+x)^2) =
      H*x*(H-x) * (3*c^2 + 2*c*H + (2*c+H)*x) := calc
    _ = (H-x)*(c+H)^2*(c+x)^2 + x*(v^2*(c+H)^2)*(c+x)^2 -
        H*(u^2*(c+x)^2)*(c+H)^2 := by dsimp only [gap]; grind only
    _ = _ := by rw [hu, hv]; grind only
  have hH : 0 ≤ H := by grind
  have hproduct := Lean.Grind.OrderedRing.mul_nonneg
    (Lean.Grind.OrderedRing.mul_nonneg hH hx) (show 0 ≤ H-x by grind)
  have hc2 : 0 ≤ c^2 := Lean.Grind.OrderedRing.sq_nonneg
  have hcHprod := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ c by grind) hH
  have hlast := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ 2*c+H by grind) hx
  have hright := Lean.Grind.OrderedRing.mul_nonneg hproduct
    (show 0 ≤ 3*c^2 + 2*c*H + (2*c+H)*x by grind)
  have hden : 0 < (c+H)^2 * (c+x)^2 :=
    Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.sq_pos hcH) (Lean.Grind.OrderedRing.sq_pos hcx)
  have hgap : 0 ≤ gap := by
    apply Classical.byContradiction
    intro h
    have hneg := Lean.Grind.OrderedRing.mul_neg_of_neg_of_pos (show gap < 0 by grind) hden
    grind only
  change H*u^2 ≤ (H-x) + x*v^2
  dsimp only [gap] at hgap
  grind only
theorem cubicChord {g H x : R} (hg : 0 < g) (hx : 0 ≤ x) (hxH : x ≤ H) :
    H * (1+x/g)^3 ≤ (H-x) + x*(1+H/g)^3 := by
  let d := g⁻¹
  have hd : 0 ≤ d := Lean.Grind.Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
  have hproduct := Lean.Grind.OrderedRing.mul_nonneg
    (Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ H by grind) hx) (show 0 ≤ H-x by grind)
  have hd2 : 0 ≤ d^2 := Lean.Grind.OrderedRing.sq_nonneg
  have hterm := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ H+x by grind) hd
  have hright := Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg hproduct hd2)
    (show 0 ≤ 3+(H+x)*d by grind)
  have hfactor : (H-x) + x*(1+H*d)^3 - H*(1+x*d)^3 =
      H*x*(H-x)*d^2*(3+(H+x)*d) := by grind only
  rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
  change H*(1+x*d)^3 ≤ (H-x)+x*(1+H*d)^3
  grind only
theorem offsetEnvelope_zero (A B c g : R) (hc : 0 < c) :
    offsetEnvelope A B c g 0 = A+B := by
  have hne : c ≠ 0 := by grind
  have hself : c / c = 1 := by rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.mul_inv_cancel hne]
  unfold offsetEnvelope
  grind [Lean.Grind.Field.div_eq_mul_inv]
theorem offsetEnvelope_chord {A B c g H x : R}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hg : 0 < g)
    (hx : 0 ≤ x) (hxH : x ≤ H) :
    H * offsetEnvelope A B c g x ≤
      (H-x) * offsetEnvelope A B c g 0 + x * offsetEnvelope A B c g H := by
  have hrec := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (reciprocalSquareChord hc hx hxH) hA
  have hcub := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (cubicChord hg hx hxH) hB
  rw [offsetEnvelope_zero _ _ _ _ hc]
  unfold offsetEnvelope
  grind only
theorem offsetEnvelope_le_one_endpoint {A B c g H x : R}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hg : 0 < g)
    (hx : 0 ≤ x) (hxH : x ≤ H) :
    offsetEnvelope A B c g x ≤ offsetEnvelope A B c g 0 ∨
    offsetEnvelope A B c g x ≤ offsetEnvelope A B c g H := by
  by_cases hxzero : x = 0
  · left; grind only
  have hpos : 0 < x := by grind
  have hchord := offsetEnvelope_chord hA hB hc hg hx hxH
  apply Classical.byContradiction
  intro h
  have hleft : offsetEnvelope A B c g 0 ≤ offsetEnvelope A B c g x := by grind only
  have hright : offsetEnvelope A B c g H < offsetEnvelope A B c g x := by grind only
  have hl := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hleft (show 0 ≤ H-x by grind)
  have hr := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hright hpos
  grind only
theorem offsetEnvelope_lt_of_endpoints {A B c g H x M : R}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hg : 0 < g)
    (hx : 0 ≤ x) (hxH : x ≤ H)
    (hz : offsetEnvelope A B c g 0 < M) (he : offsetEnvelope A B c g H < M) :
    offsetEnvelope A B c g x < M := by
  cases offsetEnvelope_le_one_endpoint hA hB hc hg hx hxH <;> grind only
end Krzyz.OuterPair

end Source_OuterPairConvexity

-- Source file: KrzyzReflectedPair.lean
section Source_KrzyzReflectedPair

namespace Krzyz.HandEstimates
noncomputable def offsetA (c U K : ℝ) := K/(U+K)*((U-c)/c)^2
noncomputable def offsetB (c U K : ℝ) := ((1+K/c)/(1+K/(U-c)))^2
noncomputable def reflectedPair (L t l₁ l₂ h₁ k₁ h₂ k₂ v : ℝ) :=
  leftCoefficient L t l₁ * endpointWeight h₁ k₁ v +
    rightCoefficient L t l₁ * endpointWeight k₁ h₁ v +
    (leftCoefficient L t l₂ * endpointWeight k₂ h₂ v +
      rightCoefficient L t l₂ * endpointWeight h₂ k₂ v)
theorem reflectedPair_lt_of_transfer {c g H x l₁ l₂ L U t K h₁ k₁ h₂ k₂ v : ℝ}
    (hc : 0 < c) (hg : 0 < g) (hx : 0 ≤ x) (hxH : x ≤ H)
    (hl₁ : c+x ≤ l₁) (horder : l₁ ≤ l₂) (hl₂ : l₂ ≤ L-c)
    (hU : L ≤ U) (ht : 0 ≤ t) (hK : t ≤ K)
    (hh₁ : 0 < h₁) (hk₁ : h₁ ≤ k₁) (hh₂ : g ≤ h₂) (hk₂ : h₂ ≤ k₂)
    (hdiff : h₁-h₂ ≤ x) (hv : 0 < v)
    (htransfer : strongDrop h₂ k₂ v / strongDrop h₁ k₁ v ≤ max 1 ((h₁/h₂)^3))
    (hzero : Krzyz.OuterPair.offsetEnvelope (offsetA c U K) (offsetB c U K) c g 0 < 22)
    (hend : Krzyz.OuterPair.offsetEnvelope (offsetA c U K) (offsetB c U K) c g H < 22) :
    reflectedPair L t l₁ l₂ h₁ k₁ h₂ k₂ v < reflectedPair L t l₁ l₂ h₁ k₁ h₂ k₂ 0 := by
  have h2 := hg.trans_le hh₂
  have hL : 0 < L := by linarith only [hc, hx, hl₁, horder, hl₂]
  have hl1 : 0 < l₁ := by linarith only [hc, hx, hl₁]
  have hl2 := hl1.trans_le horder
  have hK0 := ht.trans hK
  have hUp := hL.trans_le hU
  have hC₁ : 0 < leftCoefficient L t l₁ := by unfold leftCoefficient; positivity
  have hC₂ : 0 < leftCoefficient L t l₂ := by unfold leftCoefficient; positivity
  have hD₁ : 0 ≤ rightCoefficient L t l₁ := by unfold rightCoefficient; positivity
  have hD₂ : 0 ≤ rightCoefficient L t l₂ := by unfold rightCoefficient; positivity
  have hB₁ : 0 < strongDrop h₁ k₁ v := (endpointWeight_comparison hh₁ hk₁ hv).1
  have hB₂ : 0 < strongDrop h₂ k₂ v := (endpointWeight_comparison h2 hk₂ hv).1
  have hA : 0 ≤ offsetA c U K := by unfold offsetA; positivity
  have hB : 0 ≤ offsetB c U K := sq_nonneg _
  have h1g : h₁/h₂ ≤ 1+x/g := calc
    h₁/h₂ ≤ (h₂+x)/h₂ := div_le_div_of_nonneg_right (by linarith only [hdiff]) h2.le
    _ = 1+x/h₂ := by rw [add_div, div_self h2.ne']
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left hx hg hh₂) _
  have hbase : (1:ℝ) ≤ 1+x/g := by linarith only [div_nonneg hx hg.le]
  have hmax : max 1 ((h₁/h₂)^3) ≤ (1+x/g)^3 := max_le
    (by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hbase 3)
    (pow_le_pow_left₀ (div_nonneg hh₁.le h2.le) h1g 3)
  have hcoef := chord_coefficient_bounds hc hx hl₁ horder hl₂ hU ht hK
  have hs : rightCoefficient L t l₁ / leftCoefficient L t l₁ +
      leftCoefficient L t l₂ / leftCoefficient L t l₁ *
        (strongDrop h₂ k₂ v / strongDrop h₁ k₁ v) < 22 := calc
    _ ≤ offsetA c U K * (c/(c+x))^2 + offsetB c U K * (1+x/g)^3 :=
      add_le_add hcoef.1 (mul_le_mul hcoef.2 (htransfer.trans hmax) (div_nonneg hB₂.le hB₁.le) hB)
    _ < 22 := Krzyz.OuterPair.offsetEnvelope_lt_of_endpoints hA hB hc hg hx hxH hzero hend
  apply reflected_weights_lt_of_budget hh₁ hk₁ h2 hk₂ hv hD₁ hD₂ hC₂.le
  rw [mul_assoc]
  apply (div_lt_iff₀ (mul_pos hC₁ hB₁)).1
  calc
    _ = rightCoefficient L t l₁ / leftCoefficient L t l₁ +
        leftCoefficient L t l₂ / leftCoefficient L t l₁ *
          (strongDrop h₂ k₂ v / strongDrop h₁ k₁ v) := by
      field_simp [hC₁.ne', hB₁.ne']
    _ < _ := hs
end Krzyz.HandEstimates

end Source_KrzyzReflectedPair

-- Source file: KrzyzTailCutoff.lean
section Source_KrzyzTailCutoff

namespace Krzyz.HandEstimates
noncomputable def tailPenalty (D L t : ℝ) :=
  D*(1+D/L)*(4/L + L/(t*(L+t)))
theorem penalty_alt {D L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    tailPenalty D L t = D*(1+D/L)*(3/L + 1/t + t/(L*(L+t))) := by
  unfold tailPenalty
  field_simp [hL.ne', ht.ne', (add_pos hL ht).ne']
  ring
theorem penalty_antitone {D l L K t : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hL : l ≤ L) (hK : 0 < K) (ht : K ≤ t) : tailPenalty D L t ≤ tailPenalty D l K := by
  have hL' := hl.trans_le hL
  have ht' := hK.trans_le ht
  have hden : K*(L+K) ≤ t*(L+t) :=
    mul_le_mul ht (by linarith only [ht]) (add_pos hL' hK).le ht'.le
  have hpole : tailPenalty D L t ≤ tailPenalty D L K := by
    unfold tailPenalty
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (div_le_div_of_nonneg_left hL'.le (mul_pos hK (add_pos hL' hK)) hden) _) (by positivity)
  apply hpole.trans
  rw [penalty_alt hL' hK, penalty_alt hl hK]
  have hden' : l*(l+K) ≤ L*(L+K) :=
    mul_le_mul hL (by linarith only [hL]) (add_pos hl hK).le hL'.le
  have hfirst : D*(1+D/L) ≤ D*(1+D/l) := mul_le_mul_of_nonneg_left
    (add_le_add_right (div_le_div_of_nonneg_left hD.le hl hL) _) hD.le
  have hsecond : 3/L + 1/K + K/(L*(L+K)) ≤ 3/l + 1/K + K/(l*(l+K)) :=
    add_le_add (add_le_add_left (div_le_div_of_nonneg_left (by norm_num) hl hL) _)
      (div_le_div_of_nonneg_left hK.le (mul_pos hl (add_pos hl hK)) hden')
  exact mul_le_mul hfirst hsecond (by positivity) (by positivity)
theorem tail_ratio_of_row {D c l K L t : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hK : 0 < K) (hL : l ≤ L) (ht : K ≤ t) (hc : 0 < c*l-2*D)
    (hrow : D*(l+D)*(l+2*K)^2 < K*(l+K)*(c*l-2*D)^2) :
    1/(1+c) < 1/(1+2*D/L+Real.sqrt (tailPenalty D L t)) := by
  have hL' := hl.trans_le hL
  have ht' := hK.trans_le ht
  have hpos : 0 < c-2*D/l := by
    have hh : 2*D/l < c := (div_lt_iff₀ hl).2 (by linarith only [hc])
    linarith only [hh]
  have hid : (c-2*D/l)^2 - tailPenalty D l K =
      (K*(l+K)*(c*l-2*D)^2-D*(l+D)*(l+2*K)^2)/(l^2*K*(l+K)) := by
    unfold tailPenalty
    field_simp [hl.ne', hK.ne', (add_pos hl hK).ne']
    ring
  have hstrict : tailPenalty D l K < (c-2*D/l)^2 := by
    apply sub_pos.1
    rw [hid]
    exact div_pos (sub_pos.2 hrow) (by positivity)
  have hroot := (Real.sqrt_lt' hpos).2 ((penalty_antitone hD hl hL hK ht).trans_lt hstrict)
  have hrec := div_le_div_of_nonneg_left (mul_pos (by norm_num : (0:ℝ) < 2) hD).le hl hL
  have hden : 1+2*D/L+Real.sqrt (tailPenalty D L t) < 1+c := by linarith only [hroot, hrec]
  have hposden : 0 < 1+2*D/L+Real.sqrt (tailPenalty D L t) := by positivity
  exact one_div_lt_one_div_of_lt hposden hden
theorem tail_ratio_normalization {D L t : ℝ} (hD : 0 < D) (hL : 0 < L) (ht : 0 < t) :
    L/(L+2*D+2*Real.sqrt (D*(L+D))/Real.sqrt (1-(L/(L+2*t))^2)) =
      1/(1+2*D/L+Real.sqrt (tailPenalty D L t)) := by
  have hd : 0 < L+2*t := by positivity
  have hs : 1-(L/(L+2*t))^2 = 4*t*(L+t)/(L+2*t)^2 := by
    field_simp [hd.ne']
    ring
  have hspos : 0 < 1-(L/(L+2*t))^2 := by rw [hs]; positivity
  have hrpos := Real.sqrt_pos.2 hspos
  have hppen : 0 < tailPenalty D L t := by unfold tailPenalty; positivity
  have hsqrt : Real.sqrt (tailPenalty D L t) =
      2*Real.sqrt (D*(L+D))/(Real.sqrt (1-(L/(L+2*t))^2)*L) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt hppen.le, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (mul_pos hD (add_pos hL hD)).le, Real.sq_sqrt hspos.le, hs]
    unfold tailPenalty
    field_simp [hL.ne', ht.ne', hd.ne', (add_pos hL ht).ne']
    ring
  rw [hsqrt]
  have hden : 0 < L+2*D+2*Real.sqrt (D*(L+D))/Real.sqrt (1-(L/(L+2*t))^2) := by positivity
  have hden' : 0 < 1+2*D/L+2*Real.sqrt (D*(L+D))/(Real.sqrt (1-(L/(L+2*t))^2)*L) := by positivity
  field_simp [hL.ne', hrpos.ne', hden.ne', hden'.ne']
theorem direct_tail_test_of_row {l K L t : ℝ}
    (hlo : 233/10 ≤ l) (hK : 13/4 ≤ K) (hL : l ≤ L) (ht : K ≤ t)
    (hmargin : 0 < (231/269)*l-2*(53/25))
    (hrow : (53/25)*(l+53/25)*(l+2*K)^2 < K*(l+K)*((231/269)*l-2*(53/25))^2) :
    let s := L/(L+2*t)
    s < 1 ∧ (269/500 : ℝ) < L/(L+2*(53/25)+2*Real.sqrt ((53/25)*(L+53/25))/Real.sqrt (1-s^2)) ∧
      311/1000 ≤ L*(1-s)/2 := by
  dsimp only
  have hl : 0 < l := by linarith only [hlo]
  have hk : 0 < K := by linarith only [hK]
  have hLength := hl.trans_le hL
  have ht' := hk.trans_le ht
  have hd : 0 < L+2*t := by positivity
  refine ⟨(div_lt_one hd).2 (by linarith only [ht']), ?_, ?_⟩
  · rw [tail_ratio_normalization (by norm_num : (0:ℝ) < 53/25) hLength ht']
    have hratio := tail_ratio_of_row (by norm_num : (0:ℝ) < 53/25) hl hk hL ht hmargin hrow
    norm_num at hratio ⊢
    exact hratio
  · have heq : L*(1-L/(L+2*t))/2 = L*t/(L+2*t) := by
      field_simp [hd.ne']
      ring
    rw [heq]
    apply (le_div_iff₀ hd).2
    nlinarith only [hlo, hL, hK, ht, mul_nonneg (sub_nonneg.2 (hlo.trans hL))
      (sub_nonneg.2 (hK.trans ht))]
end Krzyz.HandEstimates

end Source_KrzyzTailCutoff

-- Source file: KrzyzGapGeometry.lean
section Source_KrzyzGapGeometry

namespace Krzyz.OuterPair
open Lean.Grind
variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
local instance KrzyzGapGeometryIntCast {T : Type _} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast
local instance KrzyzGapGeometryNatCast {T : Type _} [Lean.Grind.Semiring T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 101) KrzyzGapGeometryOfNat {T : Type _} [Lean.Grind.Field T] (n : Nat) [Nat.AtLeastTwo n] : OfNat T n := Lean.Grind.Semiring.ofNat n
def gapDistance (T shift : R) (j : Nat) : R := (j : R)*T-shift
def gapSpan (T α β : R) (m : Nat) : R := (m : R)*T-α-β
def gapCoreRadius (T : R) : R := T/4-1
theorem scaledIndex_mono {a b : Nat} {T : R} (hab : a ≤ b) (hT : 0 ≤ T) :
    (a : R)*T ≤ (b : R)*T :=
  Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (Lean.Grind.OrderedRing.natCast_le_natCast_of_le _ _ hab) hT
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem reflectionSum {m j : Nat} (T : R) (hjm : j ≤ m) :
    (j : R)*T + ((m-j : Nat) : R)*T = (m : R)*T := by
  have hindex : j + (m-j) = m := by omega
  have hcast := congrArg (fun n : Nat => (n : R)) hindex
  change ((j + (m-j) : Nat) : R) = (m : R) at hcast
  rw [Semiring.natCast_add] at hcast
  calc
    _ = ((j : R) + ((m-j : Nat) : R))*T := by grind only
    _ = _ := by rw [hcast]
structure OuterGapBounds (L lj li h₁ h₂ k₁ k₂ ξ : R) : Prop where
  first_total : h₁+k₁ = L
  second_total : h₂+k₂ = L
  first_pos : 0 < h₁
  second_pos : 0 < h₂
  first_le_half : h₁ ≤ L/2
  second_le_half : h₂ ≤ L/2
  first_lt_far : h₁ < k₁
  second_lt_far : h₂ < k₂
  left_order : lj ≤ li
  left_lower : 27/5+ξ ≤ lj
  reflected_left_upper : li ≤ L-27/5
  reflected_near_lower : 241/50 < h₂
  near_difference : h₁-h₂ ≤ ξ
  offset_nonneg : 0 ≤ ξ
  offset_upper : ξ ≤ 881/500
theorem outerGapGeometry {m j : Nat} {T α β y : R}
    (hT : 2*(333/106) < T) (hj : 1 ≤ j) (houter : 4*j ≤ m)
    (hα : -(881/1000) ≤ α ∧ α ≤ 881/1000)
    (hβ : -(881/1000) ≤ β ∧ β ≤ 881/1000)
    (hy : -gapCoreRadius T ≤ y ∧ y ≤ gapCoreRadius T) :
    OuterGapBounds (gapSpan T α β m)
      (gapDistance T α j) (gapDistance T α (m-j))
      (gapDistance T α j + y) (gapDistance T β j + y)
      (gapDistance T β (m-j) - y) (gapDistance T α (m-j) - y)
      (881/1000 - α) := by
  have hT0 : 0 ≤ T := by grind
  have hstart := scaledIndex_mono hj hT0
  rw [Semiring.natCast_one, Semiring.one_mul] at hstart
  have hsep := scaledIndex_mono (show j+1 ≤ m-j by omega) hT0
  rw [Semiring.natCast_add, Semiring.natCast_one] at hsep
  have htotal := reflectionSum T (show j ≤ m by omega)
  obtain ⟨hαlo,hαhi⟩ := hα
  obtain ⟨hβlo,hβhi⟩ := hβ
  obtain ⟨hylo,hyhi⟩ := hy
  unfold gapCoreRadius at hylo hyhi
  constructor <;> (try dsimp only [gapSpan, gapDistance]) <;> grind only
structure MiddleGapBounds (L δ lj rj li ri : R) : Prop where
  left : L/4+δ < lj
  right : L/4+δ < rj
  reflected_left : L/4+δ < li
  reflected_right : L/4+δ < ri
theorem middleGapGeometry {m j : Nat} {T α β : R}
    (hT : 0 ≤ T) (hhalf : 2*j ≤ m) (hmiddle : m+1 ≤ 4*j)
    (hα : -(881/1000) ≤ α ∧ α ≤ 881/1000)
    (hβ : -(881/1000) ≤ β ∧ β ≤ 881/1000) :
    MiddleGapBounds (gapSpan T α β m) (gapCoreRadius T)
      (gapDistance T α j) (gapDistance T β (m-j))
      (gapDistance T α (m-j)) (gapDistance T β j) := by
  have hindex := scaledIndex_mono (show j ≤ m-j by omega) hT
  have hscaled := scaledIndex_mono hmiddle hT
  rw [Semiring.natCast_add, Semiring.natCast_one, Semiring.natCast_mul] at hscaled
  have hfour : ((4 : Nat) : R) = 4 := by grind
  rw [hfour] at hscaled
  obtain ⟨hαlo,hαhi⟩ := hα
  obtain ⟨hβlo,hβhi⟩ := hβ
  constructor <;> unfold gapSpan gapCoreRadius gapDistance <;> grind only
end Krzyz.OuterPair

end Source_KrzyzGapGeometry

-- Source file: KrzyzTableCover.lean
section Source_KrzyzTableCover

namespace Krzyz.OuterPair
open Lean.Grind Lean.Grind.Field.NormNum
variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
local instance KrzyzTableCoverIntCast {T : Type _} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast
local instance KrzyzTableCoverNatCast {T : Type _} [Lean.Grind.Semiring T] : NatCast T := Lean.Grind.Semiring.natCast
local instance (priority := 101) KrzyzTableCoverOfNat {T : Type _} [Lean.Grind.Field T] (n : Nat) [Nat.AtLeastTwo n] : OfNat T n := Lean.Grind.Semiring.ofNat n
def tableCoefficientA (U K : R) : R :=
  K/(U+K)*((U-27/5)/(27/5))^2
def tableCoefficientB (U K : R) : R :=
  ((1+K/(27/5))/(1+K/(U-27/5)))^2
structure TableRowBounds (lo U K : R) : Prop where
  lower_min : 233/10 ≤ lo
  pole_min : 13/4 ≤ K
  cutoff_margin : 0 < (231/269)*lo-2*(53/25)
  cutoff : (53/25)*(lo+53/25)*(lo+2*K)^2 <
    K*(lo+K)*((231/269)*lo-2*(53/25))^2
  zero_bound : offsetEnvelope (tableCoefficientA U K) (tableCoefficientB U K)
    (27/5) (241/50) 0 < 22
  end_bound : offsetEnvelope (tableCoefficientA U K) (tableCoefficientB U K)
    (27/5) (241/50) (881/500) < 22
structure TableCoverBounds (L lo U K : R) : Prop extends TableRowBounds lo U K where
  length_lower : lo ≤ L
  length_upper : L ≤ U
theorem someCertifiedRow {m : Nat} (hm : 4 ≤ m) (hm' : m ≤ 29) :
    ∃ (first last : Nat) (lo U K gc fz fe : Rat),
      first ≤ m ∧ m ≤ last ∧ RowOK first last lo U K gc fz fe := by
  obtain ⟨row4, row5, row11, row24, row29⟩ := fiveRows
  rcases spanCover m hm hm' with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | h
  · exact ⟨4, 4, _, _, _, _, _, _, by omega, by omega, row4⟩
  · exact ⟨5, 10, _, _, _, _, _, _, h₁, h₂, row5⟩
  · exact ⟨11, 23, _, _, _, _, _, _, h₁, h₂, row11⟩
  · exact ⟨24, 28, _, _, _, _, _, _, h₁, h₂, row24⟩
  · exact ⟨29, 29, _, _, _, _, _, _, by omega, by omega, row29⟩
theorem castRat_pos {q : Rat} (hq : 0 < q) : 0 < (ofRat q : R) := by
  have hnum : 0 < q.num := by simpa using (Rat.lt_iff 0 q).mp hq
  have hn := Lean.Grind.OrderedRing.pos_intCast_of_pos (R := R) _ hnum
  have hd := Lean.Grind.OrderedRing.pos_natCast_of_pos (R := R) _ q.den_pos
  rw [ofRat, Lean.Grind.Field.div_eq_mul_inv]
  exact Lean.Grind.OrderedRing.mul_pos hn (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr hd)
theorem castRat_lt {a b : Rat} (h : a < b) : (ofRat a : R) < ofRat b := by
  have hd := castRat_pos (R := R) ((Rat.lt_iff_sub_pos a b).mp h)
  rw [ofRat_sub] at hd
  grind only
theorem castRat_le {a b : Rat} (h : a ≤ b) : (ofRat a : R) ≤ ofRat b := by
  rcases Rat.le_iff_lt_or_eq.mp h with hlt | rfl
  · exact Lean.Grind.Preorder.le_of_lt (castRat_lt hlt)
  · exact Std.le_refl _
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
@[local simp] theorem castRat_numeral (n : Nat) :
    (ofRat (no_index (OfNat.ofNat n : Rat)) : R) = OfNat.ofNat n := (ofNat_eq n).symm
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
@[local simp] theorem castRat_natCast (n : Nat) : (ofRat (n : Rat) : R) = (n : R) :=
  (natCast_eq n).symm
@[local simp] theorem local_ofRat_add : type_of% @Lean.Grind.Field.NormNum.ofRat_add := @Lean.Grind.Field.NormNum.ofRat_add
@[local simp] theorem local_ofRat_sub : type_of% @Lean.Grind.Field.NormNum.ofRat_sub := @Lean.Grind.Field.NormNum.ofRat_sub
@[local simp] theorem local_ofRat_mul : type_of% @Lean.Grind.Field.NormNum.ofRat_mul := @Lean.Grind.Field.NormNum.ofRat_mul
@[local simp] theorem local_ofRat_div : type_of% @Lean.Grind.Field.NormNum.ofRat_div := @Lean.Grind.Field.NormNum.ofRat_div
@[local simp] theorem local_ofRat_npow : type_of% @Lean.Grind.Field.NormNum.ofRat_npow := @Lean.Grind.Field.NormNum.ofRat_npow
theorem liftCertifiedRow {first last : Nat} {lo U K gc fz fe : Rat}
    (hrow : RowOK first last lo U K gc fz fe) :
    (ofRat lo : R) ≤ 2*(333/106)*(first : R)-881/500 ∧
    2*(22/7)*(last : R)+881/500 ≤ ofRat U ∧
    TableRowBounds (ofRat lo : R) (ofRat U) (ofRat K) := by
  let den := (53/25)*(lo+53/25)*(lo+2*K)^2
  let num := K*(lo+K)*((231/269)*lo-2*(53/25))^2
  change lo ≤ 2*(333/106)*(first : Rat)-881/500 ∧
    2*(22/7)*(last : Rat)+881/500 ≤ U ∧ 233/10 ≤ lo ∧ 13/4 ≤ K ∧
    0 < (231/269)*lo-2*(53/25) ∧ 1 < gc ∧ gc < num/den ∧
    offsetEnvelope (tableCoefficientA U K) (tableCoefficientB U K) (27/5) (241/50) 0 < fz ∧
    fz < 22 ∧
    offsetEnvelope (tableCoefficientA U K) (tableCoefficientB U K) (27/5) (241/50)
      (881/500) < fe ∧ fe < 22 at hrow
  obtain ⟨lower,upper,loMin,poleMin,margin,hgc,ratio,hz,z22,he,e22⟩ := hrow
  have hden : 0 < den := Lean.Grind.OrderedRing.mul_pos
    (Lean.Grind.OrderedRing.mul_pos (by decide +kernel) (show 0 < lo+53/25 by grind))
    (Lean.Grind.OrderedRing.sq_pos (show lo+2*K ≠ 0 by grind))
  have hcut : den < num := calc
    _ = 1*den := by grind only
    _ < (num/den)*den := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right (Lean.Grind.Preorder.lt_trans hgc ratio) hden
    _ = _ := Lean.Grind.Field.div_mul_cancel (Lean.Grind.Preorder.ne_of_gt hden)
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa using (castRat_le (R := R) lower)
  · simpa using (castRat_le (R := R) upper)
  · simpa using (castRat_le (R := R) loMin)
  · simpa using (castRat_le (R := R) poleMin)
  · simpa using (castRat_lt (R := R) margin)
  · simpa [den, num] using (castRat_lt (R := R) hcut)
  · simpa only [offsetEnvelope, tableCoefficientA, tableCoefficientB,
      local_ofRat_add, local_ofRat_sub, local_ofRat_mul, local_ofRat_div,
      local_ofRat_npow, castRat_numeral] using
      (castRat_lt (R := R) (Lean.Grind.Preorder.lt_trans hz z22))
  · simpa [offsetEnvelope, tableCoefficientA, tableCoefficientB] using
      (castRat_lt (R := R) (Lean.Grind.Preorder.lt_trans he e22))
theorem tableCover {m : Nat} {T α β : R}
    (hm : 4 ≤ m) (hm' : m ≤ 29) (hT : 2*(333/106) ≤ T) (hT' : T ≤ 2*(22/7))
    (hα : -(881/1000) ≤ α ∧ α ≤ 881/1000)
    (hβ : -(881/1000) ≤ β ∧ β ≤ 881/1000) :
    ∃ lo U K : R, TableCoverBounds (gapSpan T α β m) lo U K := by
  obtain ⟨first,last,lo,U,K,gc,fz,fe,hfirst,hlast,hrow⟩ := someCertifiedRow hm hm'
  obtain ⟨lower,upper,facts⟩ := liftCertifiedRow (R := R) hrow
  have hlowIndex := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left
    (Lean.Grind.OrderedRing.natCast_le_natCast_of_le (R := R) _ _ hfirst)
    (show (0 : R) ≤ 2*(333/106) by grind)
  have hhighIndex := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left
    (Lean.Grind.OrderedRing.natCast_le_natCast_of_le (R := R) _ _ hlast)
    (show (0 : R) ≤ 2*(22/7) by grind)
  have hm0 : 0 ≤ (m : R) := Lean.Grind.OrderedRing.natCast_nonneg
  have hlowPeriod := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hT hm0
  have hhighPeriod := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hT' hm0
  obtain ⟨hαlo,hαhi⟩ := hα
  obtain ⟨hβlo,hβhi⟩ := hβ
  exact ⟨ofRat lo, ofRat U, ofRat K, facts, by unfold gapSpan; grind only,
    by unfold gapSpan; grind only⟩
end Krzyz.OuterPair

end Source_KrzyzTableCover

-- Source file: KrzyzOuterSpan.lean
section Source_KrzyzOuterSpan

namespace Krzyz.HandEstimates
open Krzyz.OuterPair
def directTailTest (L t : ℝ) : Prop :=
  let s := L/(L+2*t)
  s < 1 ∧ (269/500 : ℝ) < L/(L+2*(53/25)+2*Real.sqrt ((53/25)*(L+53/25))/Real.sqrt (1-s^2)) ∧
    311/1000 ≤ L*(1-s)/2
noncomputable def physicalPair (m j : ℕ) (α β y t v : ℝ) : ℝ :=
  let T := 2*Real.pi
  let lj := gapDistance T α j
  let li := gapDistance T α (m-j)
  let rj := gapDistance T β (m-j)
  let ri := gapDistance T β j
  reflectedPair (gapSpan T α β m) t lj li (lj+y) (rj-y) (ri+y) (li-y) v
theorem outer_span_of_fixed_length_transfer {m j : ℕ} {α β y t v : ℝ}
    (hm : 4 ≤ m) (hm' : m ≤ 29) (hj : 1 ≤ j) (hj' : 4*j ≤ m)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000)
    (hy : |y| ≤ Real.pi/2-1) (ht : 0 ≤ t) (hv : 0 < v)
    (htransfer : ∀ h₁ h₂ : ℝ, 0 < h₁ → h₁ ≤ gapSpan (2*Real.pi) α β m/2 →
      0 < h₂ → h₂ ≤ gapSpan (2*Real.pi) α β m/2 →
      strongDrop h₂ (gapSpan (2*Real.pi) α β m-h₂) v /
        strongDrop h₁ (gapSpan (2*Real.pi) α β m-h₁) v ≤ max 1 ((h₁/h₂)^3)) :
    directTailTest (gapSpan (2*Real.pi) α β m) t ∨
      physicalPair m j α β y t v < physicalPair m j α β y t 0 := by
  have htlo : 2*(333/106) < 2*Real.pi := by linarith only [Real.pi_gt_d6]
  have hthi : 2*Real.pi ≤ 2*(22/7) := by linarith only [Real.pi_lt_d6]
  have hδ : gapCoreRadius (2*Real.pi) = Real.pi/2-1 := by unfold gapCoreRadius; ring
  have hy' : -gapCoreRadius (2*Real.pi) ≤ y ∧ y ≤ gapCoreRadius (2*Real.pi) := by
    rw [hδ]; exact abs_le.1 hy
  obtain ⟨lo, U, K, row⟩ := tableCover hm hm' htlo.le hthi (abs_le.1 hα) (abs_le.1 hβ)
  by_cases hlarge : K ≤ t
  · exact Or.inl (direct_tail_test_of_row row.lower_min row.pole_min row.length_lower hlarge
      row.cutoff_margin row.cutoff)
  right
  have geo := outerGapGeometry htlo hj hj' (abs_le.1 hα) (abs_le.1 hβ) hy'
  have hrat := htransfer _ _ geo.first_pos geo.first_le_half geo.second_pos geo.second_le_half
  rw [show gapSpan (2*Real.pi) α β m - (gapDistance (2*Real.pi) β j+y) =
      gapDistance (2*Real.pi) α (m-j)-y by linarith only [geo.second_total],
    show gapSpan (2*Real.pi) α β m - (gapDistance (2*Real.pi) α j+y) =
      gapDistance (2*Real.pi) β (m-j)-y by linarith only [geo.first_total]] at hrat
  exact reflectedPair_lt_of_transfer (by norm_num) (by norm_num) geo.offset_nonneg geo.offset_upper
    geo.left_lower geo.left_order geo.reflected_left_upper row.length_upper ht (le_of_not_ge hlarge)
    geo.first_pos geo.first_lt_far.le geo.reflected_near_lower.le geo.second_lt_far.le
    geo.near_difference hv hrat row.zero_bound row.end_bound
theorem middle_span_pair_lt {m j : ℕ} {α β y t v : ℝ}
    (hm : 2 ≤ m) (hj : 2*j ≤ m) (hmiddle : m+1 ≤ 4*j)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000)
    (hy : |y| ≤ Real.pi/2-1) (ht : 0 ≤ t) (hv : 0 < v) :
    physicalPair m j α β y t v < physicalPair m j α β y t 0 := by
  let T := 2*Real.pi
  let L := gapSpan T α β m
  let δ := gapCoreRadius T
  let lj := gapDistance T α j
  let li := gapDistance T α (m-j)
  let rj := gapDistance T β (m-j)
  let ri := gapDistance T β j
  have hT : 0 < T := by dsimp [T]; positivity
  have hδeq : δ = Real.pi/2-1 := by dsimp [δ, gapCoreRadius, T]; ring
  have hδ : 0 ≤ δ := by rw [hδeq]; linarith only [Real.pi_gt_d6]
  have habs : -δ ≤ y ∧ y ≤ δ := by rw [hδeq]; exact abs_le.1 hy
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hL : 0 < L := by
    have hmt := mul_le_mul_of_nonneg_right hm' hT.le
    change 0 < (m:ℝ)*T-α-β
    dsimp only [T] at hmt ⊢
    linarith only [hmt, (abs_le.1 hα).2, (abs_le.1 hβ).2, Real.pi_gt_d6]
  have geom := middleGapGeometry hT.le hj hmiddle (abs_le.1 hα) (abs_le.1 hβ)
  have hlj : L/4+δ < lj := geom.left
  have hrj : L/4+δ < rj := geom.right
  have hli : L/4+δ < li := geom.reflected_left
  have hri : L/4+δ < ri := geom.reflected_right
  have hcast : ((m-j : ℕ) : ℝ) = (m:ℝ)-(j:ℝ) := Nat.cast_sub (by omega)
  have hsum : lj+rj = L := by dsimp [lj, rj, L, gapDistance, gapSpan]; rw [hcast]; ring
  have hsum' : ri+li = L := by dsimp [ri, li, L, gapDistance, gapSpan]; rw [hcast]; ring
  have h1 : L/4 < lj+y := by linarith only [hlj, habs.1]
  have hk1 : L/4 < rj-y := by linarith only [hrj, habs.2]
  have h2 : L/4 < ri+y := by linarith only [hri, habs.1]
  have hk2 : L/4 < li-y := by linarith only [hli, habs.2]
  have hL4 : 0 < L/4 := by positivity
  have a := middle_weight_lt (hL4.trans h1) (hL4.trans hk1) hv (by linarith only [hsum, hk1])
  have b := middle_weight_lt (hL4.trans hk1) (hL4.trans h1) hv (by linarith only [hsum, h1])
  have a' := middle_weight_lt (hL4.trans h2) (hL4.trans hk2) hv (by linarith only [hsum', hk2])
  have b' := middle_weight_lt (hL4.trans hk2) (hL4.trans h2) hv (by linarith only [hsum', h2])
  have hlj' : 0 < lj := by linarith only [hL4, hδ, hlj]
  have hli' : 0 < li := by linarith only [hL4, hδ, hli]
  have hC : 0 < leftCoefficient L t lj := by unfold leftCoefficient; positivity
  have hC' : 0 ≤ leftCoefficient L t li := by unfold leftCoefficient; positivity
  have hD : 0 ≤ rightCoefficient L t lj := by unfold rightCoefficient; positivity
  have hD' : 0 ≤ rightCoefficient L t li := by unfold rightCoefficient; positivity
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left a hC)
    (mul_le_mul_of_nonneg_left b.le hD)) (add_le_add (mul_le_mul_of_nonneg_left b'.le hC')
      (mul_le_mul_of_nonneg_left a'.le hD'))
end Krzyz.HandEstimates

end Source_KrzyzOuterSpan

-- Source file: KrzyzTransferVariables.lean
section Source_KrzyzTransferVariables

namespace Krzyz.HandEstimates
noncomputable def transferR (L h : ℝ) := h/(L-h)
noncomputable def transferT (v h : ℝ) := v^2/(h^2+v^2)
noncomputable def transferX (L v h : ℝ) := Real.sqrt ((h^2+v^2)*((L-h)^2+v^2))
noncomputable def transferB (L v h : ℝ) := transferR L h * transferX L v h / (h^2+v^2)
noncomputable def transferS (L v h : ℝ) := endpointWeight h (L-h) v / Real.sqrt ((L-h)/h)
end Krzyz.HandEstimates

end Source_KrzyzTransferVariables

-- Source file: KrzyzNormalizedDerivatives.lean
section Source_KrzyzNormalizedDerivatives

namespace Krzyz.HandEstimates
abbrev RelativeDeriv (f : ℝ → ℝ) (rate x : ℝ) := HasDerivAt f (f x * rate) x
theorem rel_mul {f g : ℝ → ℝ} {a b x : ℝ} (hf : RelativeDeriv f a x)
    (hg : RelativeDeriv g b x) : RelativeDeriv (fun y => f y * g y) (a+b) x := by
  change HasDerivAt _ ((f x * g x)*(a+b)) x
  rw [show (f x * g x)*(a+b) = f x*a*g x + f x*(g x*b) by ring]
  exact hf.mul hg
theorem rel_div {f g : ℝ → ℝ} {a b x : ℝ} (hf : RelativeDeriv f a x)
    (hg : RelativeDeriv g b x) (hg₀ : g x ≠ 0) : RelativeDeriv (fun y => f y / g y) (a-b) x := by
  change HasDerivAt _ ((f x / g x)*(a-b)) x
  rw [show (f x / g x)*(a-b) = (f x*a*g x-f x*(g x*b))/(g x)^2 by
    field_simp [hg₀]]
  exact hf.div hg hg₀
theorem rel_sqrt {f : ℝ → ℝ} {a x : ℝ} (hf : RelativeDeriv f a x)
    (hf₀ : 0 < f x) : RelativeDeriv (fun y => Real.sqrt (f y)) (a/2) x := by
  have hroot := Real.sqrt_pos.2 hf₀
  change HasDerivAt _ (Real.sqrt (f x)*(a/2)) x
  have hid : Real.sqrt (f x)*(a/2) = (f x*a)/(2*Real.sqrt (f x)) := by
    apply (eq_div_iff (mul_pos (by norm_num) hroot).ne').2
    nlinarith only [congrArg (fun u : ℝ => a*u) (Real.sq_sqrt hf₀.le)]
  rw [hid]
  exact hf.sqrt hf₀.ne'
theorem normalized_derivatives {L v h : ℝ} (hv : 0 < v) (hh : 0 < h) (hhL : h ≤ L/2) :
    (∃ b', HasDerivAt (transferB L v) b' h ∧ 0 ≤ h*b' ∧
      h*b' ≤ transferB L v h * (1+transferR L h) * transferT v h) ∧
    (∃ s', HasDerivAt (transferS L v) s' h ∧ 0 ≤ h*s' ∧
      h*s' ≤ transferS L v h * transferT v h) := by
  let k := fun y : ℝ => L-y
  let a := fun y : ℝ => y^2+v^2
  let c := fun y : ℝ => (k y)^2+v^2
  let X := transferX L v h
  let n := fun y : ℝ => transferX L v y + y*k y - v^2
  have hhk : h ≤ k h := by dsimp [k]; linarith only [hhL]
  have hk := hh.trans_le hhk
  have ha : 0 < a h := add_pos (sq_pos_of_pos hh) (sq_pos_of_pos hv)
  have hc : 0 < c h := add_pos (sq_pos_of_pos hk) (sq_pos_of_pos hv)
  have hX : 0 < X := Real.sqrt_pos.2 (mul_pos ha hc)
  have hXs : X^2 = a h*c h := Real.sq_sqrt (mul_pos ha hc).le
  have habs : |h*k h-v^2| < X := by
    apply (sq_lt_sq₀ (abs_nonneg _) hX.le).1
    rw [sq_abs, hXs]
    dsimp only [a, c]
    nlinarith only [mul_pos (sq_pos_of_pos (add_pos hh hk)) (sq_pos_of_pos hv)]
  have hn : 0 < n h := by
    change 0 < X+h*k h-v^2
    linarith only [(abs_lt.1 habs).1]
  have dk : HasDerivAt k (-1) h := by
    exact HasDerivAt.const_sub L (hasDerivAt_id' h)
  have da : HasDerivAt a (2*h) h := by
    simpa [a] using (hasDerivAt_pow 2 h).add_const (v^2)
  have dc : HasDerivAt c (-(2*k h)) h := by
    simpa [c] using (dk.pow 2).add_const (v^2)
  have rh : RelativeDeriv id (1/h) h := by
    change HasDerivAt id (h*(1/h)) h
    rw [show h*(1/h)=1 by field_simp [hh.ne']]
    exact hasDerivAt_id h
  have rk : RelativeDeriv k (-1/k h) h := by
    change HasDerivAt k (k h*(-1/k h)) h
    rwa [show k h*(-1/k h) = -1 by field_simp [hk.ne']]
  have ra : RelativeDeriv a (2*h/a h) h := by
    change HasDerivAt a (a h*(2*h/a h)) h
    rwa [show a h*(2*h/a h) = 2*h by field_simp [ha.ne']]
  have rc : RelativeDeriv c (-(2*k h)/c h) h := by
    change HasDerivAt c (c h*(-(2*k h)/c h)) h
    rwa [show c h*(-(2*k h)/c h) = -(2*k h) by field_simp [hc.ne']]
  have rX : RelativeDeriv (transferX L v) (h/a h-k h/c h) h := by
    have hroot := rel_sqrt (rel_mul ra rc) (mul_pos ha hc)
    rw [show (2*h/a h+ -(2*k h)/c h)/2=h/a h-k h/c h by ring] at hroot
    exact hroot
  have dX : HasDerivAt (transferX L v) ((k h-h)*(h*k h-v^2)/X) h := by
    have hsame : X*(h/a h-k h/c h) = (k h-h)*(h*k h-v^2)/X := by
      apply (eq_div_iff hX.ne').2
      calc
        _ = X^2*(h/a h-k h/c h) := by ring
        _ = _ := by rw [hXs]; field_simp [ha.ne', hc.ne']; dsimp only [a, c]; ring
    rw [← hsame]
    exact rX
  have rn : RelativeDeriv n ((k h-h)/X) h := by
    have d := (dX.add ((hasDerivAt_id h).mul dk)).sub_const (v^2)
    change HasDerivAt n ((k h-h)*(h*k h-v^2)/X + (1*k h+h*(-1))) h at d
    change HasDerivAt n (n h*((k h-h)/X)) h
    have hid : n h*((k h-h)/X) = (k h-h)*(h*k h-v^2)/X+(1*k h+h*(-1)) := by
      change (X+h*k h-v^2)*((k h-h)/X) = _
      field_simp [hX.ne']
      ring
    rwa [hid]
  have ra₂ : RelativeDeriv (fun y => 2*a y) (2*h/a h) h := by
    have rtwo : RelativeDeriv (fun _ : ℝ => (2:ℝ)) 0 h := by
      simpa only [RelativeDeriv, mul_zero] using hasDerivAt_const h (2:ℝ)
    simpa only [zero_add] using rel_mul rtwo ra
  let br := (1/h- -1/k h)+(h/a h-k h/c h)-2*h/a h
  let sr := (((k h-h)/X-2*h/a h)/2)-((-1/k h-1/h)/2)
  have rb : RelativeDeriv (transferB L v) br h :=
    rel_div (rel_mul (rel_div rh rk hk.ne') rX) ra ha.ne'
  have rs : RelativeDeriv (transferS L v) sr h :=
    rel_div (rel_sqrt (rel_div rn ra₂ (mul_pos (by norm_num) ha).ne')
      (div_pos hn (mul_pos (by norm_num) ha)))
      (rel_sqrt (rel_div rk rh hh.ne') (div_pos hk hh)) (Real.sqrt_pos.2 (div_pos hk hh)).ne'
  let r := transferR L h
  let t := transferT v h
  let tk := v^2/c h
  have hr : 0 < r := div_pos hh hk
  have hr' : r ≤ 1 := (div_le_one hk).2 hhk
  have ht : 0 < t := div_pos (sq_pos_of_pos hv) ha
  have htk : 0 < tk := div_pos (sq_pos_of_pos hv) hc
  have htkt : tk ≤ t := div_le_div_of_nonneg_left (sq_nonneg v) ha
    (by dsimp only [a, c]; linarith only [(sq_le_sq₀ hh.le hk.le).2 hhk])
  have hbval : 0 ≤ transferB L v h := div_nonneg (mul_nonneg hr.le hX.le) ha.le
  have hsval : 0 ≤ transferS L v h := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hbr : h*br = t+r*tk := by
    change h*((1/h- -1/k h)+(h/a h-k h/c h)-2*h/a h) = v^2/a h+(h/k h)*(v^2/c h)
    field_simp [hh.ne', hk.ne', ha.ne', hc.ne']
    dsimp only [a, c]
    ring
  have hsr : h*sr = t-(1-r)/2*(1-h*k h/X) := by
    change h*((((k h-h)/X-2*h/a h)/2)-((-1/k h-1/h)/2)) =
      v^2/a h-(1-h/k h)/2*(1-h*k h/X)
    field_simp [hh.ne', hk.ne', ha.ne', hX.ne']
    dsimp only [a]
    ring
  have hhkX : h*k h/X ≤ 1 := (div_le_one hX).2 <|
    (sq_le_sq₀ (mul_pos hh hk).le hX.le).1 (by
      rw [hXs]; dsimp only [a, c]
      nlinarith only [mul_nonneg (sq_nonneg v) (sq_nonneg h),
        mul_nonneg (sq_nonneg v) (sq_nonneg (k h)), sq_nonneg (v^2)])
  have hhX : h*X ≤ k h*a h := by
    apply (sq_le_sq₀ (mul_pos hh hX).le (mul_pos hk ha).le).1
    rw [mul_pow, mul_pow, hXs]
    have hrange := mul_nonneg (sub_nonneg.2 ((sq_le_sq₀ hh.le hk.le).2 hhk))
      (mul_nonneg (sq_nonneg v) ha.le)
    dsimp only [a, c] at hrange ⊢
    nlinarith only [hrange]
  have hlow : 1-t ≤ h*k h/X := by
    have hcanc : 1-t = h^2/a h := by
      change 1-v^2/a h = h^2/a h
      field_simp [ha.ne']
      dsimp only [a]
      ring
    rw [hcanc]
    apply (div_le_div_iff₀ ha hX).2
    nlinarith only [mul_le_mul_of_nonneg_left hhX hh.le]
  have hfrac : (1-r)/2 ≤ 1 := by linarith only [hr]
  have hterm := mul_le_mul_of_nonneg_right hfrac (sub_nonneg.2 hhkX)
  have hrange : 0 ≤ h*sr ∧ h*sr ≤ t := by
    rw [hsr]
    constructor
    · linarith only [hterm, hlow]
    · exact sub_le_self _ (mul_nonneg (by linarith only [hr']) (sub_nonneg.2 hhkX))
  refine ⟨⟨_, rb, ?_, ?_⟩, ⟨_, rs, ?_, ?_⟩⟩
  · rw [show h*(transferB L v h*br)=transferB L v h*(h*br) by ring, hbr]
    exact mul_nonneg hbval (add_pos ht (mul_pos hr htk)).le
  · rw [show h*(transferB L v h*br)=transferB L v h*(h*br) by ring, hbr]
    have hbd : t+r*tk ≤ (1+r)*t := by nlinarith only [mul_le_mul_of_nonneg_left htkt hr.le]
    exact (mul_le_mul_of_nonneg_left hbd hbval).trans_eq (mul_assoc _ _ _).symm
  · rw [show h*(transferS L v h*sr)=transferS L v h*(h*sr) by ring]
    exact mul_nonneg hsval hrange.1
  · rw [show h*(transferS L v h*sr)=transferS L v h*(h*sr) by ring]
    exact mul_le_mul_of_nonneg_left hrange.2 hsval
end Krzyz.HandEstimates

end Source_KrzyzNormalizedDerivatives

-- Source file: KrzyzTransfer.lean
section Source_KrzyzTransfer

namespace Krzyz.HandEstimates
open Set
theorem transfer_terms_bounds {r t b s db ds : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hrb : r ≤ b) (hb₁ : b ≤ 1) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (hdb : 0 ≤ db) (hdb₁ : db ≤ b*(1+r)*t) (hds : 0 ≤ ds) (hds₁ : ds ≤ s*t) :
    let q := (1-r)/2 + 2*(1-t) + r*(1+r)/(2+b-r) +
      (1-r)*db/((1+b)*(2+b-r)) + ds/(1+s)
    0 ≤ q ∧ q ≤ 3 := by
  dsimp only
  have hb := hr.trans hrb
  have hd : 2 ≤ 2+b-r := by linarith only [hrb]
  have hdpos : 0 < 2+b-r := by linarith only [hd]
  have hbpos : 0 < 1+b := by linarith only [hb]
  have hspos : 0 < 1+s := by linarith only [hs]
  have hprod := mul_pos hbpos hdpos
  have h1r : 0 ≤ 1-r := sub_nonneg.2 hr₁
  have h1t : 0 ≤ 1-t := sub_nonneg.2 ht₁
  have hpr : 0 ≤ r*(1+r) := by positivity
  have hbterm : (1-r)*db/((1+b)*(2+b-r)) ≤ t/4 := by
    apply (div_le_iff₀ hprod).2
    have hbnd := mul_le_mul_of_nonneg_left hdb₁ h1r
    have htbr := mul_nonneg (mul_nonneg hb ht) (sq_nonneg r)
    have hadd : 2*b ≤ 1+b := by linarith only [hb₁]
    have htwo : 4*b ≤ (1+b)*(2+b-r) := by
      calc
        4*b ≤ (1+b)*2 := by linarith only [hadd]
        _ ≤ (1+b)*(2+b-r) := mul_le_mul_of_nonneg_left hd hbpos.le
    have htden := mul_le_mul_of_nonneg_left htwo ht
    nlinarith only [hbnd, htbr, htden]
  have hrterm : r*(1+r)/(2+b-r) ≤ r*(1+r)/2 := by
    apply (div_le_iff₀ hdpos).2
    nlinarith only [mul_le_mul_of_nonneg_left hd hpr]
  have hsterm : ds/(1+s) ≤ t/2 := by
    apply (div_le_iff₀ hspos).2
    nlinarith only [hds₁, mul_nonneg (sub_nonneg.2 hs₁) ht]
  constructor
  · exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (by positivity)
      (by positivity)) (div_nonneg hpr hdpos.le))
      (div_nonneg (mul_nonneg h1r hdb) hprod.le)) (div_nonneg hds hspos.le)
  · nlinarith only [hbterm, hrterm, hsterm, ht, mul_nonneg h1r (show 0 ≤ 1+r by linarith only [hr])]
theorem transfer_of_logarithmic_derivative {L : ℝ} {B B' : ℝ → ℝ}
    (hB : ∀ x ∈ Ioc 0 (L/2), 0 < B x)
    (hder : ∀ x ∈ Ioc 0 (L/2), HasDerivAt B (B' x) x)
    (hslope : ∀ x ∈ Ioc 0 (L/2), 0 ≤ -x*B' x/B x ∧ -x*B' x/B x ≤ 3)
    {h₁ h₂ : ℝ} (hh₁ : h₁ ∈ Ioc 0 (L/2)) (hh₂ : h₂ ∈ Ioc 0 (L/2)) :
    B h₂ / B h₁ ≤ max 1 ((h₁/h₂)^3) := by
  let D := Ioc (0:ℝ) (L/2)
  have hsign (x : ℝ) (hx : x ∈ D) : B' x ≤ 0 ∧ 0 ≤ x*B' x + 3*B x := by
    obtain ⟨hlo, hhi⟩ := hslope x hx
    have hlo' := (le_div_iff₀ (hB x hx)).1 hlo
    have hhi' := (div_le_iff₀ (hB x hx)).1 hhi
    have hxpos : 0 < x := hx.1
    refine ⟨?_, by linarith only [hhi']⟩
    by_contra! h
    nlinarith only [hlo', mul_pos hxpos h]
  have hanti : AntitoneOn B D := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    · exact fun x hx => (hder x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hder x (interior_subset hx)).deriv]
      exact (hsign x (interior_subset hx)).1
  let C := fun x : ℝ => x^3*B x
  have hC (x : ℝ) (hx : x ∈ D) : HasDerivAt C (3*x^2*B x + x^3*B' x) x := by
    change HasDerivAt ((fun z : ℝ => z^3) * B) (3*x^2*B x + x^3*B' x) x
    apply ((hasDerivAt_pow 3 x).mul (hder x hx)).congr_deriv
    norm_num
  have hmono : MonotoneOn C D := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · exact fun x hx => (hC x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hC x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hC x (interior_subset hx)).deriv]
      nlinarith only [mul_nonneg (sq_nonneg x) (hsign x (interior_subset hx)).2]
  rcases le_total h₁ h₂ with hle | hle
  · exact ((div_le_one (hB h₁ hh₁)).2 (hanti hh₁ hh₂ hle)).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    have hc : h₂^3*B h₂ ≤ h₁^3*B h₁ := hmono hh₂ hh₁ hle
    rw [div_pow]
    apply (div_le_div_iff₀ (hB h₁ hh₁) (pow_pos hh₂.1 3)).2
    linarith only [mul_comm (B h₂) (h₂^3), hc]
end Krzyz.HandEstimates

end Source_KrzyzTransfer

-- Source file: KrzyzTransferFactors.lean
section Source_KrzyzTransferFactors

namespace Krzyz.HandEstimates
open Set
noncomputable def transferFactor (L v h : ℝ) :=
  Real.sqrt ((L-h)/h)*(1+transferR L h)/2 * transferT v h *
    ((2+transferB L v h-transferR L h)/(1+transferB L v h)) / (1+transferS L v h)
structure TransferFactorData (L v h : ℝ) : Prop where
  r_pos : 0 < transferR L h
  r_le : transferR L h ≤ 1
  t_pos : 0 < transferT v h
  t_lt : transferT v h < 1
  rb : transferR L h ≤ transferB L v h
  b_le : transferB L v h ≤ 1
  s_nonneg : 0 ≤ transferS L v h
  s_lt : transferS L v h < 1
  drop_eq : strongDrop h (L-h) v = transferFactor L v h
  factor_pos : 0 < transferFactor L v h
theorem transferFactor_data {L v h : ℝ} (hh : h ∈ Ioc 0 (L/2)) (hv : 0 < v) :
    TransferFactorData L v h := by
  let k := L-h
  let a := h^2+v^2
  let c := k^2+v^2
  let X := transferX L v h
  let N := X+h*k-v^2
  let d := Real.sqrt (k/h)
  let e := endpointWeight h k v
  let r := transferR L h
  let t := transferT v h
  let b := transferB L v h
  let s := transferS L v h
  have hh₀ : 0 < h := hh.1
  have hhk : h ≤ k := by dsimp [k]; linarith only [hh.2]
  have hk := hh₀.trans_le hhk
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hX₀ : 0 ≤ X := Real.sqrt_nonneg _
  have hX : X^2 = a*c := Real.sq_sqrt (mul_pos ha hc).le
  have hvX : v^2 ≤ X := by
    apply (sq_le_sq₀ (sq_nonneg v) hX₀).1
    rw [hX, pow_two (v^2)]
    exact mul_le_mul (by dsimp [a]; linarith only [sq_nonneg h])
      (by dsimp [c]; linarith only [sq_nonneg k]) (sq_nonneg v) ha.le
  have hN : 0 ≤ N := by dsimp [N]; linarith only [hvX, mul_pos hh₀ hk]
  have hd : 0 < d := Real.sqrt_pos.2 (div_pos hk hh₀)
  have hd₂ : d^2 = k/h := Real.sq_sqrt (div_pos hk hh₀).le
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have he₂ : e^2 = N/(2*a) := Real.sq_sqrt (div_nonneg hN (by linarith only [ha]))
  have hr : 0 < r := div_pos hh₀ hk
  have hr₁ : r ≤ 1 := (div_le_one hk).2 hhk
  have ht : 0 < t := div_pos (sq_pos_of_pos hv) ha
  have ht₁ : t < 1 := (div_lt_one ha).2 (by dsimp [a]; linarith only [sq_pos_of_pos hh₀])
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hr.le hX₀) ha.le
  have hs : 0 ≤ s := div_nonneg he hd.le
  have hdrop := (endpointWeight_comparison hh₀ hhk hv).1
  have hs₁ : s < 1 := (div_lt_one hd).2 (by change e < d; exact sub_pos.1 hdrop)
  have hb₂ : b^2 = 1-(1-r^2)*t := by
    change (r*X/a)^2 = 1-(1-(h/k)^2)*(v^2/a)
    change ((h/k)*X/a)^2 = _
    rw [div_pow, mul_pow, hX, div_pow]
    field_simp [ha.ne', hk.ne']
    dsimp [a, c]
    ring
  have hs₂ : 2*s^2 = 1+b-(1+r)*t := by
    change 2*(e/d)^2 = 1+(h/k)*X/a-(1+h/k)*(v^2/a)
    rw [div_pow, he₂, hd₂]
    field_simp [hh₀.ne', hk.ne', ha.ne']
    dsimp [N, a]
    ring
  have hr₂ : 0 ≤ 1-r^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hr₁) (show 0 ≤ 1+r by linarith only [hr])]
  have hrb : r ≤ b := by
    apply (sq_le_sq₀ hr.le hb).1
    nlinarith only [hb₂, mul_nonneg hr₂ (sub_nonneg.2 ht₁.le)]
  have hb₁ : b ≤ 1 := by
    apply (sq_le_sq₀ hb zero_le_one).1
    nlinarith only [hb₂, mul_nonneg hr₂ ht.le]
  have hnorm : 2*(1-s)*(1+s)*(1+b) = (1+r)*t*(2+b-r) := by
    nlinarith only [congrArg (fun z : ℝ => z*(1+b)) hs₂, hb₂]
  have hdif : d-e = d*(1-s) := by
    change d-e = d*(1-e/d)
    field_simp [hd.ne']
  have heq : strongDrop h k v = transferFactor L v h := by
    change d-e = d*(1+r)/2*t*((2+b-r)/(1+b))/(1+s)
    rw [hdif]
    field_simp [show 1+b ≠ 0 by linarith only [hb], show 1+s ≠ 0 by linarith only [hs]]
    nlinarith only [hnorm]
  exact ⟨hr, hr₁, ht, ht₁, hrb, hb₁, hs, hs₁, heq, heq ▸ hdrop⟩
abbrev ScaledSlope (f : ℝ → ℝ) (q x : ℝ) := HasDerivAt f (f x*q/x) x
theorem scaled_mul {f g : ℝ → ℝ} {p q x : ℝ} (hf : ScaledSlope f p x)
    (hg : ScaledSlope g q x) : ScaledSlope (fun y => f y*g y) (p+q) x := by
  apply HasDerivAt.congr_deriv (HasDerivAt.mul hf hg)
  change f x*p/x*g x + f x*(g x*q/x) = f x*g x*(p+q)/x
  ring
theorem scaled_div {f g : ℝ → ℝ} {p q x : ℝ} (hx : x ≠ 0) (hg₀ : g x ≠ 0)
    (hf : ScaledSlope f p x) (hg : ScaledSlope g q x) :
    ScaledSlope (fun y => f y/g y) (p-q) x := by
  apply HasDerivAt.congr_deriv (HasDerivAt.fun_div hf hg hg₀)
  change (f x*p/x*g x - f x*(g x*q/x))/(g x)^2 = f x/g x*(p-q)/x
  field_simp [hx, hg₀]
theorem scaled_sqrt {f : ℝ → ℝ} {p x : ℝ} (hx : x ≠ 0) (hf₀ : 0 < f x)
    (hf : ScaledSlope f p x) : ScaledSlope (fun y => Real.sqrt (f y)) (p/2) x := by
  let d := Real.sqrt (f x)
  have hd : 0 < d := Real.sqrt_pos.2 hf₀
  have hd₂ : d^2 = f x := Real.sq_sqrt hf₀.le
  apply HasDerivAt.congr_deriv (HasDerivAt.sqrt hf hf₀.ne')
  change (f x*p/x)/(2*d) = d*(p/2)/x
  rw [← hd₂]
  field_simp [hx, hd.ne']
theorem transferFactor_slope {L v h b' s' : ℝ} (hh : h ∈ Ioc 0 (L/2)) (hv : 0 < v)
    (hb' : HasDerivAt (transferB L v) b' h) (hs' : HasDerivAt (transferS L v) s' h)
    (hdb₀ : 0 ≤ h*b') (hdb₁ : h*b' ≤ transferB L v h*(1+transferR L h)*transferT v h)
    (hds₀ : 0 ≤ h*s') (hds₁ : h*s' ≤ transferS L v h*transferT v h) :
    DifferentiableAt ℝ (transferFactor L v) h ∧
    0 ≤ -h*deriv (transferFactor L v) h/transferFactor L v h ∧
      -h*deriv (transferFactor L v) h/transferFactor L v h ≤ 3 := by
  let k := L-h
  let r := transferR L h
  let t := transferT v h
  let b := transferB L v h
  let s := transferS L v h
  let a := h^2+v^2
  let d := Real.sqrt (k/h)
  let db := h*b'
  let ds := h*s'
  let dr := r*(1+r)
  have hh₀ : 0 < h := hh.1
  have hk : 0 < k := by dsimp [k]; linarith only [hh.1, hh.2]
  have ha : 0 < a := by dsimp [a]; positivity
  have data := transferFactor_data hh hv
  have hnb : 0 < 2+b-r := by linarith only [data.rb]
  have hbpos : 0 < 1+b := by linarith only [data.r_pos, data.rb]
  have hspos : 0 < 1+s := by linarith only [data.s_nonneg]
  have hid : ScaledSlope (fun z : ℝ => z) 1 h := by
    apply HasDerivAt.congr_deriv (hasDerivAt_id' h)
    change 1 = h*1/h
    field_simp [hh₀.ne']
  have ek : ScaledSlope (fun z : ℝ => L-z) (-r) h := by
    apply HasDerivAt.congr_deriv (HasDerivAt.const_sub L (hasDerivAt_id' h))
    change -1 = k * (-(h/k)) / h
    field_simp [hh₀.ne', hk.ne']
  have er : ScaledSlope (transferR L) (1+r) h := by
    change ScaledSlope (fun y : ℝ => y/(L-y)) (1+r) h
    simpa only [sub_neg_eq_add] using scaled_div hh₀.ne' hk.ne' hid ek
  have ed : ScaledSlope (fun z => Real.sqrt ((L-z)/z)) ((-r-1)/2) h :=
    scaled_sqrt hh₀.ne' (div_pos hk hh₀) (scaled_div hh₀.ne' hh₀.ne' ek hid)
  have e1r : ScaledSlope (fun z => 1+transferR L z) r h := by
    apply HasDerivAt.congr_deriv (HasDerivAt.const_add 1 er)
    change r*(1+r)/h = (1+r)*r/h
    ring
  have eu : ScaledSlope (fun z => Real.sqrt ((L-z)/z)*(1+transferR L z)/2) ((r-1)/2) h := by
    apply HasDerivAt.congr_deriv (HasDerivAt.div_const (scaled_mul ed e1r) 2)
    change (d*(1+r)*((-r-1)/2+r)/h)/2 = d*(1+r)/2*((r-1)/2)/h
    ring
  have ha' : HasDerivAt (fun z : ℝ => z^2+v^2) (2*h) h := by
    simpa using HasDerivAt.add_const (v^2) (hasDerivAt_pow 2 h)
  have et : ScaledSlope (transferT v) (-2*(1-t)) h := by
    apply HasDerivAt.congr_deriv (HasDerivAt.fun_div (hasDerivAt_const h (v^2)) ha' ha.ne')
    change (0*a-v^2*(2*h))/a^2 = (v^2/a)*(-2*(1-v^2/a))/h
    field_simp [hh₀.ne', ha.ne']
    dsimp [a]
    ring
  have en : ScaledSlope (fun z => 2+transferB L v z-transferR L z) ((db-dr)/(2+b-r)) h := by
    apply HasDerivAt.congr_deriv (HasDerivAt.sub (HasDerivAt.const_add 2 hb') er)
    change b'-dr/h = (2+b-r)*((db-dr)/(2+b-r))/h
    dsimp only [db]
    field_simp [hh₀.ne', hnb.ne']
  have eb : ScaledSlope (fun z => 1+transferB L v z) (db/(1+b)) h := by
    apply HasDerivAt.congr_deriv (HasDerivAt.const_add 1 hb')
    change b' = (1+b)*((h*b')/(1+b))/h
    field_simp [hh₀.ne', hbpos.ne']
  have es : ScaledSlope (fun z => 1+transferS L v z) (ds/(1+s)) h := by
    apply HasDerivAt.congr_deriv (HasDerivAt.const_add 1 hs')
    change s' = (1+s)*((h*s')/(1+s))/h
    field_simp [hh₀.ne', hspos.ne']
  let p := (r-1)/2 + -2*(1-t) + ((db-dr)/(2+b-r)-db/(1+b)) - ds/(1+s)
  have ef : ScaledSlope (transferFactor L v) p h :=
    scaled_div hh₀.ne' hspos.ne' (scaled_mul (scaled_mul eu et)
      (scaled_div hh₀.ne' hbpos.ne' en eb)) es
  have hf : HasDerivAt (transferFactor L v) (transferFactor L v h*p/h) h := ef
  have hlog : -h*deriv (transferFactor L v) h/transferFactor L v h = -p := by
    rw [hf.deriv]
    field_simp [hh₀.ne', data.factor_pos.ne']
  have hsum : -p = (1-r)/2 + 2*(1-t) + r*(1+r)/(2+b-r) +
      (1-r)*db/((1+b)*(2+b-r)) + ds/(1+s) := by
    dsimp only [p, dr]
    field_simp [hnb.ne', hbpos.ne', hspos.ne']
    ring
  rw [hlog, hsum]
  exact ⟨hf.differentiableAt, transfer_terms_bounds data.r_pos.le data.r_le data.t_pos.le
    data.t_lt.le data.rb data.b_le data.s_nonneg data.s_lt.le hdb₀ hdb₁ hds₀ hds₁⟩
theorem strongDrop_transfer_of_normalized_derivatives {L v h₁ h₂ : ℝ} (hv : 0 < v)
    (hb : ∀ h ∈ Ioc 0 (L/2), ∃ b', HasDerivAt (transferB L v) b' h ∧ 0 ≤ h*b' ∧
      h*b' ≤ transferB L v h*(1+transferR L h)*transferT v h)
    (hs : ∀ h ∈ Ioc 0 (L/2), ∃ s', HasDerivAt (transferS L v) s' h ∧ 0 ≤ h*s' ∧
      h*s' ≤ transferS L v h*transferT v h)
    (hh₁ : h₁ ∈ Ioc 0 (L/2)) (hh₂ : h₂ ∈ Ioc 0 (L/2)) :
    strongDrop h₂ (L-h₂) v / strongDrop h₁ (L-h₁) v ≤ max 1 ((h₁/h₂)^3) := by
  rw [(transferFactor_data hh₂ hv).drop_eq, (transferFactor_data hh₁ hv).drop_eq]
  have slope (x : ℝ) (hx : x ∈ Ioc 0 (L/2)) :
      DifferentiableAt ℝ (transferFactor L v) x ∧
      0 ≤ -x*deriv (transferFactor L v) x/transferFactor L v x ∧
      -x*deriv (transferFactor L v) x/transferFactor L v x ≤ 3 := by
    obtain ⟨b', hb', hb₀, hb₁⟩ := hb x hx
    obtain ⟨s', hs', hs₀, hs₁⟩ := hs x hx
    exact transferFactor_slope hx hv hb' hs' hb₀ hb₁ hs₀ hs₁
  exact transfer_of_logarithmic_derivative (fun x hx => (transferFactor_data hx hv).factor_pos)
    (fun x hx => (slope x hx).1.hasDerivAt) (fun x hx => (slope x hx).2) hh₁ hh₂
end Krzyz.HandEstimates

end Source_KrzyzTransferFactors

-- Source file: KrzyzOuterComparison.lean
section Source_KrzyzOuterComparison

namespace Krzyz.HandEstimates
theorem strongDrop_transfer {L v h₁ h₂ : ℝ} (hv : 0 < v)
    (h₁pos : 0 < h₁) (h₁half : h₁ ≤ L/2) (h₂pos : 0 < h₂) (h₂half : h₂ ≤ L/2) :
    strongDrop h₂ (L-h₂) v / strongDrop h₁ (L-h₁) v ≤ max 1 ((h₁/h₂)^3) :=
  strongDrop_transfer_of_normalized_derivatives hv
    (fun _ hx => (normalized_derivatives hv hx.1 hx.2).1)
    (fun _ hx => (normalized_derivatives hv hx.1 hx.2).2) ⟨h₁pos, h₁half⟩ ⟨h₂pos, h₂half⟩
theorem zero_pole_pair_all_spans {m j : ℕ} {α β y v : ℝ}
    (hm : 2 ≤ m) (hj : 1 ≤ j) (hhalf : 2*j ≤ m)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000)
    (hy : |y| ≤ Real.pi/2-1) (hv : 0 < v) :
    physicalPair m j α β y 0 v < physicalPair m j α β y 0 0 := by
  by_cases houter : 4*j ≤ m
  · let T := 2*Real.pi
    let L := Krzyz.OuterPair.gapSpan T α β m
    have hT : 2*(333/106) < T := by dsimp [T]; linarith only [Real.pi_gt_d6]
    have hδ : Krzyz.OuterPair.gapCoreRadius T = Real.pi/2-1 := by
      unfold Krzyz.OuterPair.gapCoreRadius T; ring
    have hy' : -Krzyz.OuterPair.gapCoreRadius T ≤ y ∧ y ≤ Krzyz.OuterPair.gapCoreRadius T := by
      rw [hδ]; exact abs_le.1 hy
    have geo := Krzyz.OuterPair.outerGapGeometry hT hj houter (abs_le.1 hα) (abs_le.1 hβ) hy'
    have hrat := strongDrop_transfer hv geo.first_pos geo.first_le_half geo.second_pos geo.second_le_half
    rw [show Krzyz.OuterPair.gapSpan T α β m - (Krzyz.OuterPair.gapDistance T β j+y) =
        Krzyz.OuterPair.gapDistance T α (m-j)-y by linarith only [geo.second_total],
      show Krzyz.OuterPair.gapSpan T α β m - (Krzyz.OuterPair.gapDistance T α j+y) =
        Krzyz.OuterPair.gapDistance T β (m-j)-y by linarith only [geo.first_total]] at hrat
    apply reflectedPair_lt_of_transfer (c := 27/5) (g := 241/50) (H := 881/500)
      (U := L) (K := 0) (by norm_num) (by norm_num) geo.offset_nonneg geo.offset_upper
      geo.left_lower geo.left_order geo.reflected_left_upper le_rfl le_rfl le_rfl geo.first_pos
      geo.first_lt_far.le geo.reflected_near_lower.le geo.second_lt_far.le geo.near_difference hv hrat
    · norm_num [Krzyz.OuterPair.offsetEnvelope, offsetA, offsetB]
    · norm_num [Krzyz.OuterPair.offsetEnvelope, offsetA, offsetB]
  · exact middle_span_pair_lt hm hhalf (by omega) hα hβ hy le_rfl hv
theorem inequality_thirteen {m j : ℕ} {α β y t v : ℝ}
    (hm : 4 ≤ m) (hm' : m ≤ 29) (hj : 1 ≤ j) (hhalf : 2*j ≤ m)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000)
    (hy : |y| ≤ Real.pi/2-1) (ht : 0 ≤ t) (hv : 0 < v)
    (hresidual : ¬ directTailTest (Krzyz.OuterPair.gapSpan (2*Real.pi) α β m) t) :
    physicalPair m j α β y t v < physicalPair m j α β y t 0 := by
  by_cases houter : 4*j ≤ m
  · exact (outer_span_of_fixed_length_transfer hm hm' hj houter hα hβ hy ht hv
      (fun _ _ h₁pos h₁half h₂pos h₂half => strongDrop_transfer hv h₁pos h₁half h₂pos h₂half)).resolve_left hresidual
  · exact middle_span_pair_lt (by omega) hhalf (by omega) hα hβ hy ht hv
def slopeTailTest (L s : ℝ) : Prop :=
  s < 1 ∧ (269/500 : ℝ) < L/(L+2*(53/25)+2*Real.sqrt ((53/25)*(L+53/25))/Real.sqrt (1-s^2)) ∧
    311/1000 ≤ L*(1-s)/2
noncomputable def poleFromSlope (L s : ℝ) := L*(1-s)/(2*s)
theorem inequality_thirteen_at_slope {m j : ℕ} {α β y s v : ℝ}
    (hm : 4 ≤ m) (hm' : m ≤ 29) (hj : 1 ≤ j) (hhalf : 2*j ≤ m)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000)
    (hy : |y| ≤ Real.pi/2-1) (hs : 0 < s) (hs' : s ≤ 1) (hv : 0 < v)
    (hresidual : ¬ slopeTailTest (Krzyz.OuterPair.gapSpan (2*Real.pi) α β m) s) :
    let t := poleFromSlope (Krzyz.OuterPair.gapSpan (2*Real.pi) α β m) s
    physicalPair m j α β y t v < physicalPair m j α β y t 0 := by
  let L := Krzyz.OuterPair.gapSpan (2*Real.pi) α β m
  have hmR : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hL : 0 < L := by
    change 0 < (m:ℝ)*(2*Real.pi)-α-β
    linarith only [mul_le_mul_of_nonneg_right hmR (by positivity : 0 ≤ 2*Real.pi),
      (abs_le.1 hα).2, (abs_le.1 hβ).2, Real.pi_gt_d6]
  have ht : 0 ≤ poleFromSlope L s := div_nonneg (mul_nonneg hL.le (sub_nonneg.2 hs')) (by positivity)
  have hback : L/(L+2*poleFromSlope L s) = s := by
    have hsum : L+2*poleFromSlope L s = L/s := by
      unfold poleFromSlope
      field_simp [hs.ne']
      ring
    rw [hsum]
    field_simp [hL.ne', hs.ne']
  apply inequality_thirteen hm hm' hj hhalf hα hβ hy ht hv
  intro hd
  change slopeTailTest L (L/(L+2*poleFromSlope L s)) at hd
  rw [hback] at hd
  exact hresidual hd
end Krzyz.HandEstimates

end Source_KrzyzOuterComparison

-- Source file: KrzyzMomentBridge.lean
section Source_KrzyzMomentBridge

noncomputable section
namespace Krzyz.HandAddendum
open MeasureTheory Set ReferenceFiniteAngular ReferenceNear ReferenceResidual
open scoped Real
def handWeight (L u x : ℝ) : ℝ :=
  Real.sqrt (x * (L - x)) / (1 - u * (2 * x / L - 1))
def handMoment (m : ℕ) (α β u : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..spanLength m α β,
    spanLoad m (α + x) * handWeight (spanLength m α β) u x
theorem handWeight_neg_eq_scaled {L x : ℝ} (hL : 0 < L) (hx : 0 ≤ x) (s : ℝ) :
    handWeight L (-s) x = L * √L * MiddleBlock.weight L s x := by
  have hRad : x * (L - x) = x * (L * (1 - x / L)) := by
    field_simp [hL.ne']
  have hDen : 1 - -s * (2 * x / L - 1) = (L * (1 - s) + 2 * s * x) / L := by
    field_simp [hL.ne']
    ring
  unfold handWeight MiddleBlock.weight
  rw [hRad, Real.sqrt_mul hx, Real.sqrt_mul hL.le, hDen, div_div_eq_mul_div]
  ring
theorem momentMinus_eq_handMoment {m : ℕ} (hm : 2 ≤ m) {α β s : ℝ}
    (hα : |α| ≤ 881 / 1000) (hβ : |β| ≤ 881 / 1000) (hs : s ∈ Icc 0 1) :
    momentMinus m α β s = handMoment m α β (-s) := by
  have hα' : |α| ≤ 9 * π / 32 := by linarith only [hα, Real.pi_gt_d4]
  have hβ' : |β| ≤ 9 * π / 32 := by linarith only [hβ, Real.pi_gt_d4]
  let L := spanLength m α β
  have hLength : 2 * radius m α β = L := by unfold L spanLength radius; ring
  have hL : 0 < L := hLength ▸ mul_pos (by norm_num) (radius_pos_of_offsets hm hα' hβ')
  have hRight : α + L = opposite m β := by unfold L spanLength opposite; ring
  let f (z : ℝ) := spanLoad m z * MiddleBlock.weight L s (z - α)
  have hShift : (∫ x in (0 : ℝ)..L, f (α + x)) = ∫ z in α..opposite m β, f z := by
    simpa only [add_zero, hRight] using
      (intervalIntegral.integral_comp_add_left (f := f) (a := 0) (b := L) α)
  rw [momentMinus_eq_physical hm hα' hβ' hs]
  change 2 * radius m α β * √L * (∫ z in α..opposite m β, f z) =
    ∫ x in (0 : ℝ)..L, spanLoad m (α + x) * handWeight L (-s) x
  rw [hLength, ← hShift, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le hL.le
  intro x hx
  change L * √L * (spanLoad m (α + x) * MiddleBlock.weight L s (α + x - α)) =
    spanLoad m (α + x) * handWeight L (-s) x
  rw [add_sub_cancel_left, handWeight_neg_eq_scaled hL hx.1.le]
  ring
theorem conjecture_of_nonpositive_parameter_hand_moments
    (hJ : ∀ {m : ℕ} {α β u : ℝ}, 2 ≤ m → |α| ≤ 881 / 1000 → |β| ≤ 881 / 1000 →
      u ∈ Icc (-1) 0 → handMoment m α β u < 0) : Krzyz.Conjecture := by
  apply Proofs.OrderedCapConclusion.conjecture_of_uniform_span_moments
  intro m α β s hm hα hβ hs
  have hu : -s ∈ Icc (-1 : ℝ) 0 := ⟨neg_le_neg hs.2, neg_nonpos.mpr hs.1⟩
  have hMinus : momentMinus m α β s < 0 := by
    rw [momentMinus_eq_handMoment hm hα hβ hs]
    exact hJ hm hα hβ hu
  have hSwapped : momentMinus m β α s < 0 := by
    rw [momentMinus_eq_handMoment hm hβ hα hs]
    exact hJ hm hβ hα hu
  rw [momentMinus_eq_momentPlus_swap] at hSwapped
  exact ⟨hSwapped, hMinus⟩
end Krzyz.HandAddendum

end
end Source_KrzyzMomentBridge

-- Source file: KrzyzLargeSpanMargin.lean
section Source_KrzyzLargeSpanMargin

namespace Krzyz.HandEstimates
theorem largeSpan_taper_loss {L A : ℝ} (hL : 185 ≤ L) (hA : A ≤ 36/5) :
    1-Real.sqrt (1-A/L) < 1/50 := by
  have hp : 0 < L := by linarith only [hL]
  have hr : A/L < 99/2500 := (div_lt_iff₀ hp).2 (by linarith only [hA,hL])
  have hs : (49/50:ℝ) < Real.sqrt (1-A/L) := Real.lt_sqrt_of_sq_lt (by linarith only [hr])
  linarith only [hs]
theorem arctan_ge_rational {x : ℝ} (hx : 0 ≤ x) : 3*x/(3+x^2) ≤ Real.arctan x := by
  let f := fun y : ℝ => Real.arctan y - 3*y/(3+y^2)
  have df (y : ℝ) : HasDerivAt f (4*y^4/((1+y^2)*(3+y^2)^2)) y := by
    have hy : HasDerivAt (fun z : ℝ => z^2) (2*y) y := by simpa using hasDerivAt_pow 2 y
    have hnum := HasDerivAt.const_mul (3:ℝ) (hasDerivAt_id' y)
    have hden := HasDerivAt.const_add (3:ℝ) hy
    have hd : 0 < 3+y^2 := by positivity
    apply HasDerivAt.congr_deriv (HasDerivAt.sub (Real.hasDerivAt_arctan y)
      (HasDerivAt.fun_div hnum hden hd.ne'))
    change 1/(1+y^2) - ((3*1)*(3+y^2)-(3*y)*(2*y))/(3+y^2)^2 = _
    field_simp [hd.ne', show 1+y^2 ≠ 0 by positivity]
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg (fun y => (df y).differentiableAt) (fun y => by
    rw [(df y).deriv]
    positivity)
  have h := hm hx
  have hzero : f 0 = 0 := by simp [f]
  rw [hzero] at h
  exact sub_nonneg.1 h
theorem largeSpan_mass_gt {p : ℝ} (hp : 213/500 ≤ p) (hp' : p ≤ 1) :
    18/25 < 2*p/(1+p^2) := by
  let r : ℝ := 213/500
  have hfac : 0 ≤ 1-r*p := by dsimp [r]; linarith only [hp']
  have horder : 2*r/(1+r^2) ≤ 2*p/(1+p^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_nonneg (show 0 ≤ p-r from sub_nonneg.2 hp) hfac]
  exact (show (18/25:ℝ) < 2*r/(1+r^2) by norm_num [r]).trans_le horder
end Krzyz.HandEstimates

end Source_KrzyzLargeSpanMargin

-- Source file: KrzyzRealProfile.lean
section Source_KrzyzRealProfile

namespace Krzyz.HandEstimates
open Krzyz.ReferenceProfile
noncomputable def realProfileRoot (t : ℝ) : ℝ := (exteriorParameter (Real.pi+t))⁻¹
theorem realProfileRoot_equations {t : ℝ} (ht : 0 ≤ t) :
    Real.pi/2 ≤ realProfileRoot t ∧
    (t : ℂ) + 2*Complex.arctan (realProfileRoot t) = realProfileRoot t ∧
    exterior (Real.pi+t) = 2/(1+(realProfileRoot t)^2) := by
  let p := exteriorParameter (Real.pi+t)
  have hp := exteriorParameter_mem (Real.pi+t)
  have hcap : capRadius ≤ Real.pi+t := by unfold capRadius; linarith only [ht, Real.pi_gt_d6]
  have hinv : p⁻¹+2*Real.arctan p = Real.pi+t := exteriorParameter_eq_distance hcap
  have harct : Real.arctan p ≤ Real.pi/4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_mono hp.2
  have hh : Real.pi/2 ≤ p⁻¹ := by linarith only [hinv, harct, ht]
  refine ⟨hh, ?_, ?_⟩
  · have hre : t+2*Real.arctan p⁻¹ = p⁻¹ := by
      rw [Real.arctan_inv_of_pos hp.1]
      linarith only [hinv]
    change (t : ℂ)+2*Complex.arctan ((p⁻¹:ℝ):ℂ) = ((p⁻¹:ℝ):ℂ)
    rw [← Complex.ofReal_arctan]
    exact_mod_cast hre
  · change 2*p^2/(1+p^2) = 2/(1+(p⁻¹)^2)
    have h1 : 0 < 1+p^2 := by positivity
    have h2 : 0 < 1+(p⁻¹)^2 := by positivity
    field_simp [h1.ne', h2.ne', hp.1.ne']
    have hpc : p^2*(1/p^2) = 1 := by field_simp [show p ≠ 0 from hp.1.ne']
    rw [mul_add, mul_one, hpc, add_comm]
open MeasureTheory Set Krzyz.ReferencePrimitives
theorem equal_profile_half_masses :
    (∫ y in Ioi (0:ℝ), exterior (Real.pi+y)) =
      (∫ y in (0:ℝ)..contactRadius, contact y - exterior (Real.pi-y)) ∧
    0 < (∫ y in Ioi (0:ℝ), exterior (Real.pi+y)) ∧
      (∫ y in Ioi (0:ℝ), exterior (Real.pi+y)) < 1 := by
  have hcap : capRadius < Real.pi := by unfold capRadius; linarith only [Real.pi_gt_d6]
  let p := exteriorParameter Real.pi
  have hp : p ∈ Ioc 0 1 := exteriorParameter_mem _
  have hd : exteriorDistance p = Real.pi := exteriorParameter_eq_distance hcap.le
  have hp' : p < 1 := lt_of_le_of_ne hp.2 (fun heq => hcap.ne (by
    rw [heq, exteriorDistance_one] at hd; exact hd))
  have hpre : (fun y : ℝ => Real.pi + y) ⁻¹' Ioi Real.pi = Ioi 0 := by
    ext y; change (Real.pi < Real.pi+y) ↔ (0 < y); constructor <;> intro h <;> linarith only [h]
  have htrans := (measurePreserving_add_left (volume : Measure ℝ) Real.pi).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft Real.pi).measurableEmbedding exterior (Ioi Real.pi)
  rw [hpre] at htrans
  have hmass : (∫ y in Ioi (0:ℝ), exterior (Real.pi+y)) = primitiveParameter p :=
    htrans.trans (integral_exterior_Ioi hcap.le)
  have hdiff : Real.pi-contactRadius = capRadius := by unfold contactRadius capRadius; ring
  have hseg : (∫ y in (0:ℝ)..contactRadius, exterior (Real.pi-y)) = 1 - primitiveParameter p := by
    rw [intervalIntegral.integral_comp_sub_left, sub_zero, hdiff]
    have he := integral_exterior hp.1 hp.2 (q := 1) le_rfl
    rw [exteriorDistance_one, hd, show primitiveParameter 1 = 1 by norm_num [primitiveParameter]] at he
    exact he
  have hext : IntervalIntegrable (fun y : ℝ => exterior (Real.pi-y)) volume 0 contactRadius :=
    (continuous_exterior.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rw [hmass, intervalIntegral.integral_sub (continuous_contact.intervalIntegrable _ _) hext,
    integral_contact_core, hseg]
  refine ⟨by ring, ?_, ?_⟩
  · unfold primitiveParameter; exact div_pos (mul_pos (by norm_num) hp.1) (by positivity)
  · unfold primitiveParameter
    apply (div_lt_one (by positivity)).2
    nlinarith only [sq_pos_of_pos (sub_pos.2 hp')]
end Krzyz.HandEstimates

end Source_KrzyzRealProfile

-- Source file: KrzyzActualGapProfiles.lean
section Source_KrzyzActualGapProfiles

noncomputable section
namespace Krzyz.HandChord
open ReferenceProfile ReferencePrimitives Set
open scoped Real
def gapExterior (y : ℝ) : ℝ := exterior (π+|y|)
def gapDeficit (y : ℝ) : ℝ := contact |y| - exterior (π-|y|)
theorem continuous_gapExterior : Continuous gapExterior :=
  continuous_exterior.comp (continuous_const.add continuous_abs)
theorem continuous_gapDeficit : Continuous gapDeficit :=
  (continuous_contact.comp continuous_abs).sub (continuous_exterior.comp (continuous_const.sub continuous_abs))
theorem gapExterior_nonneg (y : ℝ) : 0 ≤ gapExterior y := exterior_nonneg _
theorem gapDeficit_nonneg (y : ℝ) : 0 ≤ gapDeficit y :=
  sub_nonneg.mpr ((exterior_le_one _).trans (one_le_contact _))
theorem gapDeficit_le_two (y : ℝ) : gapDeficit y ≤ 2 := by
  have h : contact |y| ≤ 2 := by
    unfold contact
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [sq_nonneg (contactParameter |y|)]
  exact (sub_le_self _ (exterior_nonneg _)).trans h
theorem gapDeficit_eq_zero {y : ℝ} (hy : contactRadius ≤ |y|) : gapDeficit y = 0 := by
  have he : exteriorParameter capRadius = 1 := by
    simpa only [exteriorDistance_one] using exteriorParameter_leftInverse (p:=1) ⟨zero_lt_one, le_rfl⟩
  have hg : contactParameter contactRadius = 1 := by
    simpa only [contactDistance_one] using contactParameter_leftInverse (p:=1) ⟨zero_le_one, le_rfl⟩
  have he' : exterior capRadius = 1 := by norm_num [exterior, he]
  have hg' : contact contactRadius = 1 := by norm_num [contact, hg]
  have hY : π-|y| ≤ capRadius := by unfold contactRadius at hy; unfold capRadius; linarith only [hy]
  have hE : exterior (π-|y|) = 1 :=
    le_antisymm (exterior_le_one _) (he'.symm.trans_le (exterior_antitone hY))
  have hG : contact |y| = 1 :=
    le_antisymm ((contact_antitone hy).trans_eq hg') (one_le_contact _)
  simp only [gapDeficit, hG, hE, sub_self]
theorem gapExterior_retained {y : ℝ} (hy : |y| ≤ 4) : 19/500 ≤ gapExterior y := by
  let u := exteriorParameter (π+|y|)
  have hu : 0 < u := (exteriorParameter_mem _).1
  have hcap : capRadius ≤ π+|y| := by
    unfold capRadius
    linarith only [abs_nonneg y, Real.pi_gt_three]
  have hdist : u⁻¹+2*Real.arctan u = π+|y| := exteriorParameter_eq_distance hcap
  have hinv : u⁻¹ ≤ 50/7 := by
    linarith only [hdist, Real.arctan_pos.mpr hu, hy, Real.pi_lt_d6]
  have hmul := mul_le_mul_of_nonneg_right hinv hu.le
  rw [inv_mul_cancel₀ hu.ne'] at hmul
  have hu' : (7/50:ℝ) ≤ u := by linarith only [hmul]
  change (19/500:ℝ) ≤ 2*u^2/(1+u^2)
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/50) hu' 2]
theorem contactRadius_le_curvature_cutoff : contactRadius ≤ 143/250 := by
  unfold contactRadius
  linarith only [Real.pi_lt_d6]
end Krzyz.HandChord

end
end Source_KrzyzActualGapProfiles

-- Source file: KrzyzQuarticIntegral.lean
section Source_KrzyzQuarticIntegral

namespace Krzyz.HandEstimates
open MeasureTheory Set
set_option maxHeartbeats 600000 in
theorem reciprocal_quartic_moments {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    (∫ u in Ioi (0:ℝ), ((u^2-d)^2+e^2*u^2)⁻¹) = Real.pi/(2*d*e) ∧
    (∫ u in Ioi (0:ℝ), u^2*((u^2-d)^2+e^2*u^2)⁻¹) = Real.pi/(2*e) := by
  let S := Ioi (0:ℝ)
  let Q := fun u : ℝ => (u^2-d)^2+e^2*u^2
  let F := fun u : ℝ => (Q u)⁻¹
  let G := fun u : ℝ => (u^2/d)*F u
  let C := fun x : ℝ => (1+x^2)⁻¹
  let φ := fun u : ℝ => (u-d/u)/e
  let j := fun u : ℝ => (1+d/u^2)/e
  let ι := fun u : ℝ => d/u
  let i' := fun u : ℝ => -d/u^2
  have hQ (u : ℝ) : 0 < Q u := by
    by_cases hu : u = 0
    · subst u
      simpa [Q] using sq_pos_of_pos hd
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos he) (sq_pos_of_ne_zero hu))
  have hf₀ (u : ℝ) : 0 ≤ F u := (inv_pos.2 (hQ u)).le
  have hg₀ (u : ℝ) : 0 ≤ G u := mul_nonneg (div_nonneg (sq_nonneg u) hd.le) (hf₀ u)
  have hi' (u : ℝ) (hu : u ∈ S) : HasDerivAt ι (i' u) u := by
    change HasDerivAt (fun z : ℝ => d/z) (-d/u^2) u
    simpa only [zero_mul, mul_one, zero_sub] using
      HasDerivAt.fun_div (hasDerivAt_const u d) (hasDerivAt_id' u) (ne_of_gt hu)
  have hφ' (u : ℝ) (hu : u ∈ S) : HasDerivAt φ (j u) u := by
    apply HasDerivAt.congr_deriv (HasDerivAt.div_const (HasDerivAt.sub (hasDerivAt_id' u) (hi' u hu)) e)
    change (1- -d/u^2)/e = (1+d/u^2)/e
    ring
  have hiInj : InjOn ι S := by
    apply StrictAntiOn.injOn
    intro u hu w _ huw
    exact div_lt_div_of_pos_left hd hu huw
  have hφInj : InjOn φ S := by
    apply StrictMonoOn.injOn
    intro u hu w _ huw
    apply (div_lt_div_iff_of_pos_right he).2
    have hdown := div_le_div_of_nonneg_left hd.le (show 0 < u from hu) huw.le
    linarith only [huw, hdown]
  have hiIm : ι '' S = S := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact div_pos hd hu
    · intro hx
      refine ⟨d/x, div_pos hd hx, ?_⟩
      change d/(d/x) = x
      field_simp [hd.ne', ne_of_gt (show 0 < x from hx)]
  have hφIm : φ '' S = univ := by
    apply eq_univ_of_forall
    intro y
    let z := Real.sqrt ((e*y)^2+4*d)
    have hz₀ : 0 ≤ z := Real.sqrt_nonneg _
    have hz : z^2 = (e*y)^2+4*d := Real.sq_sqrt (by positivity)
    have hlarge : -(e*y) < z := by
      by_contra! hz'
      nlinarith only [hz, hd, mul_self_le_mul_self hz₀ hz']
    let u := (e*y+z)/2
    have hu : 0 < u := by dsimp [u]; linarith only [hlarge]
    have hu₂ : u^2-e*y*u = d := by dsimp only [u]; nlinarith only [hz]
    refine ⟨u, hu, ?_⟩
    change (u-d/u)/e = y
    field_simp [hu.ne', he.ne']
    nlinarith only [hu₂]
  have hJ (u : ℝ) (hu : u ∈ S) : |j u| • C (φ u) = d*e*(F u+G u) := by
    have hu₀ : 0 < u := hu
    have hj : 0 < j u := by dsimp [j]; positivity
    have hC : 1+(φ u)^2 = Q u/(e^2*u^2) := by
      dsimp only [φ, Q]
      field_simp [hu₀.ne', he.ne']
      ring
    change |j u| * (1+(φ u)^2)⁻¹ = d*e*((Q u)⁻¹+(u^2/d)*(Q u)⁻¹)
    rw [abs_of_pos hj, hC]
    dsimp only [j]
    field_simp [hu₀.ne', he.ne', hd.ne', (hQ u).ne']
    ring
  have hI (u : ℝ) (hu : u ∈ S) : |i' u| • F (ι u) = G u := by
    have hu₀ : 0 < u := hu
    have hQi : Q (ι u) = d^2*Q u/u^4 := by
      dsimp only [Q, ι]
      field_simp [hu₀.ne']
      ring
    change |-d/u^2| * (Q (ι u))⁻¹ = (u^2/d)*(Q u)⁻¹
    rw [abs_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr hd) (sq_pos_of_pos hu₀)), hQi]
    field_simp [hu₀.ne', hd.ne', (hQ u).ne']
  have hJC := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u hu => (hφ' u hu).hasDerivWithinAt) hφInj C
  have hJI := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u hu => (hi' u hu).hasDerivWithinAt) hiInj F
  have hIC := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u hu => (hφ' u hu).hasDerivWithinAt) hφInj C
  rw [hφIm, integrableOn_univ] at hIC
  have hM := hIC.1 integrable_inv_one_add_sq
  have hsum : IntegrableOn (fun u => F u+G u) S := by
    apply Integrable.congr (Integrable.const_mul hM ((d*e)⁻¹))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change (d*e)⁻¹*(|j u| • C (φ u)) = F u+G u
    rw [hJ u hu]
    field_simp [hd.ne', he.ne']
  have hFm : Measurable F := by dsimp [F, Q]; fun_prop
  have hGm : Measurable G := by dsimp only [G]; fun_prop
  have hF : IntegrableOn F S := by
    apply Integrable.mono' hsum hFm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ u)]
      exact le_add_of_nonneg_right (hg₀ u)
  have hG : IntegrableOn G S := by
    apply Integrable.mono' hsum hGm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg₀ u)]
      exact le_add_of_nonneg_left (hf₀ u)
  rw [hiIm] at hJI
  have hi : (∫ u in S, F u) = ∫ u in S, G u := hJI.trans (setIntegral_congr_fun measurableSet_Ioi hI)
  rw [hφIm, setIntegral_univ] at hJC
  have hπ : Real.pi = d*e*((∫ u in S, F u)+(∫ u in S, G u)) := calc
    Real.pi = ∫ x, C x := integral_univ_inv_one_add_sq.symm
    _ = ∫ u in S, |j u| • C (φ u) := hJC
    _ = ∫ u in S, d*e*(F u+G u) := setIntegral_congr_fun measurableSet_Ioi hJ
    _ = _ := by rw [integral_const_mul, integral_add hF hG]
  rw [← hi] at hπ
  have hvalue : (∫ u in S, F u) = Real.pi/(2*d*e) := by
    apply (eq_div_iff (show (2*d*e) ≠ 0 by positivity)).2
    nlinarith only [hπ]
  refine ⟨hvalue, ?_⟩
  change (∫ u in S, u^2*F u) = Real.pi/(2*e)
  calc
    (∫ u in S, u^2*F u) = d * ∫ u in S, G u := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      change u^2*F u = d*((u^2/d)*F u)
      field_simp [hd.ne']
    _ = d*(Real.pi/(2*d*e)) := by rw [← hi, hvalue]
    _ = Real.pi/(2*e) := by field_simp [hd.ne', he.ne']
theorem integral_reciprocal_quartic {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    (∫ u in Ioi (0:ℝ), ((u^2-d)^2+e^2*u^2)⁻¹) = Real.pi/(2*d*e) :=
  (reciprocal_quartic_moments hd he).1
theorem integral_quadratic_over_reciprocal_quartic {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    (∫ u in Ioi (0:ℝ), u^2*((u^2-d)^2+e^2*u^2)⁻¹) = Real.pi/(2*e) :=
  (reciprocal_quartic_moments hd he).2
theorem integral_even_quartic {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb : -Real.sqrt (a*c) < b) :
    (∫ u in Ioi (0:ℝ), (a*u^4+2*b*u^2+c)⁻¹) =
      Real.pi/(2*Real.sqrt (2*c*(Real.sqrt (a*c)+b))) := by
  let d := Real.sqrt (c/a)
  have hd : 0 < d := Real.sqrt_pos.2 (div_pos hc ha)
  have hd₂ : d^2 = c/a := Real.sq_sqrt (div_pos hc ha).le
  have had : a*d = Real.sqrt (a*c) := by
    apply (sq_eq_sq₀ (mul_pos ha hd).le (Real.sqrt_nonneg _)).1
    rw [mul_pow, hd₂, Real.sq_sqrt (mul_pos ha hc).le]
    field_simp [ha.ne']
  have hgap : 0 < b+a*d := by rw [had]; linarith only [hb]
  let e := Real.sqrt (2*(b+a*d)/a)
  have he : 0 < e := Real.sqrt_pos.2 (div_pos (mul_pos (by norm_num) hgap) ha)
  have he₂ : e^2 = 2*(b+a*d)/a := Real.sq_sqrt (div_pos (mul_pos (by norm_num) hgap) ha).le
  have hfactor (u : ℝ) : a*u^4+2*b*u^2+c = a*((u^2-d)^2+e^2*u^2) := by
    rw [he₂]
    have hscale : a*d^2 = c := by rw [hd₂]; field_simp [ha.ne']
    calc
      a*u^4+2*b*u^2+c = a*u^4+2*b*u^2+a*d^2 := by rw [hscale]
      _ = _ := by field_simp [ha.ne']; ring
  have hrad : 0 ≤ 2*c*(Real.sqrt (a*c)+b) := by
    exact mul_nonneg (mul_pos (by norm_num) hc).le (by linarith only [hb])
  have hden : a*d*e = Real.sqrt (2*c*(Real.sqrt (a*c)+b)) := by
    apply (sq_eq_sq₀ (mul_pos (mul_pos ha hd) he).le (Real.sqrt_nonneg _)).1
    rw [mul_pow, mul_pow, hd₂, he₂, Real.sq_sqrt hrad, ← had]
    field_simp [ha.ne']
    ring
  calc
    (∫ u in Ioi (0:ℝ), (a*u^4+2*b*u^2+c)⁻¹) =
        a⁻¹ * ∫ u in Ioi (0:ℝ), ((u^2-d)^2+e^2*u^2)⁻¹ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      dsimp only
      rw [hfactor, mul_inv_rev, mul_comm]
    _ = _ := by
      rw [integral_reciprocal_quartic hd he, ← hden]
      field_simp [ha.ne', hd.ne', he.ne']
end Krzyz.HandEstimates

end Source_KrzyzQuarticIntegral

-- Source file: KrzyzLargeSpanReduction.lean
section Source_KrzyzLargeSpanReduction

namespace Krzyz.HandEstimates
open Krzyz.OuterPair
theorem span_ge_185 {m : ℕ} {α β : ℝ} (hm : 30 ≤ m)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000) :
    185 ≤ gapSpan (2*Real.pi) α β m := by
  have hm' : (30:ℝ) ≤ m := by exact_mod_cast hm
  unfold gapSpan
  linarith only [mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ 2*Real.pi),
    (abs_le.1 hα).2,(abs_le.1 hβ).2, Real.pi_gt_d6]
theorem direct_tail_of_large_length {L t : ℝ} (hL : 185 ≤ L) (ht : 13/4 ≤ t) : directTailTest L t :=
  direct_tail_test_of_row (l := 185) (K := 13/4) (by norm_num) le_rfl hL ht
    (by norm_num) (by norm_num)
theorem direct_tail_at_zero {L : ℝ} (hL : 233/10 ≤ L) : slopeTailTest L 0 := by
  let D : ℝ := 53/25
  have hD : 0 < D := by norm_num [D]
  have hl : 0 < L := by linarith only [hL]
  have hP : 0 < (231/269)*L-2*D := by dsimp only [D]; linarith only [hL]
  have hs : (2*Real.sqrt (D*(L+D)))^2 < ((231/269)*L-2*D)^2 := by
    rw [mul_pow,Real.sq_sqrt (mul_pos hD (add_pos hl hD)).le]
    let x := L-233/10
    have hx : 0 ≤ x := sub_nonneg.2 hL
    have he : L = 233/10+x := by dsimp [x]; ring
    rw [he]
    apply sub_pos.1
    dsimp only [D]
    ring_nf
    positivity
  have hs' := (sq_lt_sq₀ (by positivity : 0 ≤ 2*Real.sqrt (D*(L+D))) hP.le).1 hs
  unfold slopeTailTest
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one, div_one, mul_one]
  refine ⟨zero_lt_one,?_,by linarith only [hL]⟩
  apply (lt_div_iff₀ (by positivity)).2
  dsimp only [D] at hs'
  linarith only [hs']
end Krzyz.HandEstimates
noncomputable section
namespace Krzyz.HandEstimates
open MeasureTheory Set HandAddendum ReferenceProfile ReferenceResidual ReferenceNear
open ReferenceFiniteAngular
open scoped Real
def largePoleWeight (t x : ℝ) : ℝ := √x / (x + t)
def largeTaperedWeight (L t x : ℝ) : ℝ := largePoleWeight t x * √(1 - x/L)
def largePeriodPart (m : ℕ) (α β t lo hi : ℝ) : ℝ :=
  ∫ z in lo..hi, spanLoad m z * largeTaperedWeight (spanLength m α β) t (z-α)
theorem largeTaperedWeight_eq {L s t : ℝ} (hs : 0 < s) (ht : 2*s*t = L*(1-s))
    (x : ℝ) : largeTaperedWeight L t x = (2*s) * MiddleBlock.weight L s x := by
  have hden : L*(1-s) + 2*s*x = (2*s)*(x+t) := by rw [← ht]; ring
  unfold largeTaperedWeight largePoleWeight MiddleBlock.weight
  rw [hden]
  by_cases hx : x+t = 0
  · simp [hx]
  · field_simp [hs.ne', hx]
theorem largePeriodPart_eq {m : ℕ} {α β s t : ℝ} (hs : 0 < s)
    (ht : 2*s*t = spanLength m α β*(1-s)) (lo hi : ℝ) :
    largePeriodPart m α β t lo hi = (2*s) * (∫ z in lo..hi,
      spanLoad m z * MiddleBlock.weight (spanLength m α β) s (z-α)) := by
  unfold largePeriodPart
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  change spanLoad m z * largeTaperedWeight (spanLength m α β) t (z-α) = _
  rw [largeTaperedWeight_eq hs ht]
  ring
theorem handMoment_neg_of_large_period_sum {m : ℕ} {α β s t : ℝ} (hm : 9 ≤ m)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000) (hs : 0 < s) (hs₁ : s ≤ 1)
    (ht : 2*s*t = spanLength m α β*(1-s))
    (hparts : largePeriodPart m α β t α (2*π) +
      largePeriodPart m α β t (2*π) (opposite m (4*π)) ≤ 0) :
    handMoment m α β (-s) < 0 := by
  let L := spanLength m α β
  let b := opposite m (4*π)
  let c := opposite m β
  let g := fun z => spanLoad m z * MiddleBlock.weight L s (z-α)
  have hmπ : (9:ℝ)*π ≤ (m:ℝ)*π :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) Real.pi_pos.le
  have hαT : α ≤ 2*π := by linarith only [(abs_le.1 hα).2,Real.pi_gt_d6]
  have hα₁₄ : α ≤ 14*π := by linarith only [hαT,Real.pi_pos]
  have hTb : 2*π ≤ b := by dsimp only [b,opposite]; linarith only [hmπ,Real.pi_pos]
  have hfirstInt : IntervalIntegrable g volume α (2*π) := by
    apply (intervalIntegrable_near_weightedSpan hm hα hβ hs.le hs₁).mono_set
    rw [uIcc_of_le hαT,uIcc_of_le hα₁₄]
    exact fun z hz => ⟨hz.1, hz.2.trans (by linarith only [Real.pi_pos])⟩
  have hmiddleInt : IntervalIntegrable g volume (2*π) b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTb]
    apply ContinuousOn.mul
    · apply (continuousOn_spanLoad_active m).mono
      intro z hz
      have hz₀ : 2*π ≤ z := hz.1
      have hz₁ : z ≤ 2*(m:ℝ)*π-4*π := hz.2
      constructor
      · linarith only [hz₀, Real.pi_pos, contactRadius_pos]
      · unfold opposite
        linarith only [hz₁, Real.pi_pos, contactRadius_pos]
    · intro z hz
      have hz₀ : 2*π ≤ z := hz.1
      have hz₁ : z ≤ 2*(m:ℝ)*π-4*π := hz.2
      have hd : 0 < z-α := by linarith only [hz₀,(abs_le.1 hα).2,Real.pi_gt_d6]
      have hd' : z-α < L := by
        dsimp only [L,spanLength]
        linarith only [hz₁,(abs_le.1 hβ).2,Real.pi_gt_d6]
      have hw := (MiddleBlock.hasDerivAt_weight hd hd' hs.le hs₁).continuousAt
      have hsub : ContinuousAt (fun z : ℝ => z-α) z :=
        ((hasDerivAt_id' z).sub_const α).continuousAt
      exact (hw.comp (f := fun z : ℝ => z-α) hsub).continuousWithinAt
  have hfar : (∫ z in b..c, g z) < 0 :=
    ReferenceFarIntegral.integral_rightSpanLoad_middleWeight_neg hm hα hβ hs.le hs₁
  have hfarInt : IntervalIntegrable g volume b c := by
    by_contra h
    exact (ne_of_lt hfar) (intervalIntegral.integral_undef h)
  simp only [largePeriodPart_eq hs ht] at hparts
  have hnear : (∫ z in α..2*π, g z) + (∫ z in 2*π..b, g z) ≤ 0 := by
    by_contra! hp
    have hp' := mul_pos (show 0 < 2*s by positivity) hp
    rw [mul_add] at hp'
    exact (not_lt_of_ge hparts) hp'
  have htotal : (∫ z in α..c, g z) < 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfirstInt.trans hmiddleInt) hfarInt,
      ← intervalIntegral.integral_add_adjacent_intervals hfirstInt hmiddleInt]
    exact add_neg_of_nonpos_of_neg hnear hfar
  have hm₂ : 2 ≤ m := by omega
  have hα' : |α| ≤ 9*π/32 := by linarith only [hα,Real.pi_gt_d4]
  have hβ' : |β| ≤ 9*π/32 := by linarith only [hβ,Real.pi_gt_d4]
  have hr := radius_pos_of_offsets hm₂ hα' hβ'
  have hL : 0 < spanLength m α β := by linarith only [spanLength_gt hm hα hβ]
  rw [← momentMinus_eq_handMoment hm₂ hα hβ ⟨hs.le,hs₁⟩,
    momentMinus_eq_physical hm₂ hα' hβ' ⟨hs.le,hs₁⟩]
  exact mul_neg_of_pos_of_neg (by positivity) htotal
theorem handMoment_neg_of_first_middle_bounds {m : ℕ} {α β s t K : ℝ} (hm : 30 ≤ m)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000) (hs : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 ≤ t) (hpole : 2*s*t = spanLength m α β*(1-s))
    (hK : 18/25 ≤ K)
    (hfirst : largePeriodPart m α β t α (2*π) ≤ largePoleWeight t (2*π-α) *
      (29/25-K*√(1-(2*π-α)/spanLength m α β)))
    (hmiddle : largePeriodPart m α β t (2*π) (opposite m (4*π)) ≤
      largePoleWeight t (2*π-α)*(-(23/50))) : handMoment m α β (-s) < 0 := by
  have hmπ : (30:ℝ)*π ≤ (m:ℝ)*π :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) Real.pi_pos.le
  have hL : 185 ≤ spanLength m α β := by
    unfold spanLength
    linarith only [hmπ,(abs_le.1 hα).2,(abs_le.1 hβ).2,Real.pi_gt_d6]
  have hA : 0 < 2*π-α := by linarith only [(abs_le.1 hα).2,Real.pi_gt_d6]
  have hA' : 2*π-α ≤ 36/5 := by linarith only [(abs_le.1 hα).1,Real.pi_lt_d6]
  have hW : 0 ≤ largePoleWeight t (2*π-α) :=
    div_nonneg (Real.sqrt_nonneg _) (add_nonneg hA.le ht)
  have hkpos : 0 < K := by linarith only [hK]
  have hloss := mul_lt_mul_of_pos_left (largeSpan_taper_loss hL hA') hkpos
  have hsum : 29/25-K*√(1-(2*π-α)/spanLength m α β) + -(23/50) ≤ 0 := by
    linarith only [hloss,hK]
  apply handMoment_neg_of_large_period_sum (by omega) hα hβ hs hs₁ hpole
  apply (add_le_add hfirst hmiddle).trans
  rw [← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos hW hsum
end Krzyz.HandEstimates
noncomputable section
namespace Krzyz.HandEstimates
open MeasureTheory Set ReferenceProfile ReferenceResidual ReferenceTail ReferencePrimitives HandChord
open scoped Real
def firstPeriodMass : ℝ := primitiveParameter (exteriorParameter π)
theorem firstPeriodMass_bounds : 18/25 < firstPeriodMass ∧ firstPeriodMass ≤ 1 := by
  let r : ℝ := 213/500
  have hr : r ∈ Ioc (0:ℝ) 1 := by norm_num [r]
  have hπ : π ≤ exteriorDistance r := by
    have har := arctan_ge_rational hr.1.le
    unfold exteriorDistance
    dsimp [r] at har ⊢
    norm_num at har ⊢
    linarith only [har, Real.pi_lt_d6]
  have hp : r ≤ exteriorParameter π := by
    rw [← exteriorParameter_leftInverse hr]
    exact exteriorParameter_antitone hπ
  have hmem := exteriorParameter_mem π
  refine ⟨largeSpan_mass_gt hp hmem.2, ?_⟩
  unfold firstPeriodMass primitiveParameter
  apply (div_le_one (by positivity)).2
  nlinarith only [sq_nonneg (1-exteriorParameter π)]
theorem firstPeriodMass_eq_deficit :
    firstPeriodMass = ∫ y in (0:ℝ)..contactRadius, gapDeficit y := by
  have hcap : capRadius ≤ π := by unfold capRadius; linarith only [Real.pi_gt_three]
  have hpre : (fun y : ℝ => π+y) ⁻¹' Ioi π = Ioi 0 := by
    ext y; change (π < π+y) ↔ (0 < y); constructor <;> intro h <;> linarith only [h]
  have htrans := (measurePreserving_add_left (volume : Measure ℝ) π).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft π).measurableEmbedding exterior (Ioi π)
  rw [hpre, integral_exterior_Ioi hcap] at htrans
  calc
    firstPeriodMass = ∫ y in Ioi (0:ℝ), exterior (π+y) := htrans.symm
    _ = ∫ y in (0:ℝ)..contactRadius, contact y - exterior (π-y) := equal_profile_half_masses.1
    _ = _ := by
      apply intervalIntegral.integral_congr_Ioo_of_le contactRadius_pos.le
      intro y hy
      simp only [gapDeficit, abs_of_pos hy.1]
theorem firstPeriod_contact_lower {z : ℝ} (hz : z ≤ 2/5) : 8/5 ≤ contact z := by
  have h := contact_ge_of_arctan_lower (p:=1/2) (t:=3*(1/2)/(3+(1/2)^2))
    (by norm_num) (arctan_ge_rational (by norm_num))
    (show z ≤ 2*(3*(1/2)/(3+(1/2)^2)) - 1/2 by linarith only [hz])
  norm_num at h
  exact h
theorem arctan_le_fifth {p : ℝ} (hp : 0 ≤ p) :
    Real.arctan p ≤ p - p^3/3 + p^5/5 := by
  have h := (arctanPartial_bounds hp 1).2
  norm_num [arctanPartial, Finset.sum_range_succ] at h
  linarith only [h]
theorem firstPeriod_exterior_le {y : ℝ} (hy : 0 ≤ y) :
    exterior (π+y) ≤ 2/((y+31/25)*(y+503/100)) := by
  let p := exteriorParameter (π+y)
  let r : ℝ := 11/25
  have hp : p ∈ Ioc (0:ℝ) 1 := exteriorParameter_mem _
  have hr : r ∈ Ioc (0:ℝ) 1 := by norm_num [r]
  have hdr : exteriorDistance r ≤ π+y := by
    have hu := arctan_le_fifth hr.1.le
    unfold exteriorDistance
    dsimp only [r] at hu ⊢
    norm_num at hu ⊢
    linarith only [hu, Real.pi_gt_d6, hy]
  have hpr : p ≤ r := (exteriorParameter_antitone hdr).trans_eq (exteriorParameter_leftInverse hr)
  have hd : p⁻¹+2*Real.arctan p = π+y :=
    exteriorParameter_eq_distance (by unfold capRadius; linarith only [hy, Real.pi_gt_three])
  have hsmall : 3+(8/3)*p^2+(4/5)*p^4 ≤ 18/5 := by
    have h₂ := pow_le_pow_left₀ hp.1.le hpr 2
    have h₄ := pow_le_pow_left₀ hp.1.le hpr 4
    dsimp only [r] at h₂ h₄
    linarith only [h₂,h₄]
  have hfrac : p⁻¹*Real.arctan p ≤ 1-p^2/3+p^4/5 := by
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ hp.1).2
    linarith only [arctan_le_fifth hp.1.le]
  have hlin : Real.arctan p ≤ p := by
    have h := (arctanPartial_bounds hp.1.le 0).2
    simpa [arctanPartial] using h
  have har₂ := pow_le_pow_left₀ (Real.arctan_nonneg.mpr hp.1.le) hlin 2
  have hsq : (π+y)^2 ≤ (p⁻¹)^2+1+18/5 := by
    rw [← hd]
    nlinarith only [hfrac,har₂,hsmall]
  have hπ : 3141/1000 ≤ π := by linarith only [Real.pi_gt_d6]
  have hxy : (y+31/25)*(y+503/100) ≤ (π+y)^2-18/5 := by
    nlinarith only [mul_le_mul_of_nonneg_right hπ hy, pow_le_pow_left₀ (by norm_num) hπ 2, hy]
  have hg : (y+31/25)*(y+503/100) ≤ 1+(p⁻¹)^2 := by linarith only [hsq,hxy]
  have he : (1+(p⁻¹)^2)*p^2 = 1+p^2 := by
    rw [add_mul,one_mul,← mul_pow,inv_mul_cancel₀ hp.1.ne',one_pow,add_comm]
  have hb := mul_le_mul_of_nonneg_right hg (sq_nonneg p)
  rw [he] at hb
  change 2*p^2/(1+p^2) ≤ _
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [hb]
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open Krzyz.ReferenceProfile Krzyz.ReferenceTail Krzyz.RayTail
open scoped Real
theorem missing_ray_split {z : ℝ} (hz : -contactRadius ≤ z) :
    missingRay z = exterior (z+π) + missingRay (z+2*π) := by
  have h := (missingRay_summable hz).tsum_eq_zero_add
  have hshift : (fun j : ℕ => exterior (location (z+π) (2*π) (j+1))) =
      fun j : ℕ => exterior (location (z+2*π+π) (2*π) j) := by
    funext j
    congr 1
    rw [location_succ]
    unfold location
    ring
  simpa only [missingRay, location_zero, hshift] using h
theorem rational_tail_two_terms {x : ℝ} (hx : 0 ≤ x) :
    let z := x+881/1000
    1/(π*(x+53/25)) ≤ 2/((z+π)^2+1) + (z+4*π)/(π*((z+3*π)^2+1)) := by
  let z := x+881/1000
  let A := (z+π)^2+1
  let B := (z+3*π)^2+1
  let U := (z+22/7)^2+1
  let V := (z+3*(22/7))^2+1
  have hz : 0 < z := by dsimp only [z]; linarith only [hx]
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hU : 0 < U := by dsimp only [U]; positivity
  have hV : 0 < V := by dsimp only [V]; positivity
  have hD : 0 < x+53/25 := by linarith only [hx]
  have hp : 157/50 ≤ π := by linarith only [Real.pi_gt_d6]
  have hp' : π ≤ 22/7 := by linarith only [Real.pi_lt_d6]
  have hAU : A ≤ U := by
    dsimp only [A, U]
    gcongr
  have hBV : B ≤ V := by
    dsimp only [B, V]
    gcongr
  have hrat : 1/(x+53/25) ≤ 2*(157/50)/U + (z+4*(157/50))/V := by
    rw [div_add_div _ _ hU.ne' hV.ne']
    apply (div_le_div_iff₀ hD (mul_pos hU hV)).2
    apply sub_nonneg.1
    dsimp only [U, V, z]
    ring_nf
    positivity
  have hle : 1/(x+53/25) ≤ 2*π/A+(z+4*π)/B := hrat.trans (add_le_add
    (div_le_div₀ (by positivity) (by linarith only [hp]) hA hAU)
    (div_le_div₀ (by positivity) (by linarith only [hp]) hB hBV))
  have hfinal := div_le_div_of_nonneg_right hle Real.pi_pos.le
  change 1/(π*(x+53/25)) ≤ 2/A+(z+4*π)/(π*B)
  calc
    1/(π*(x+53/25)) = (1/(x+53/25))/π := by rw [div_div, mul_comm π]
    _ ≤ (2*π/A+(z+4*π)/B)/π := hfinal
    _ = _ := by field_simp [Real.pi_ne_zero, hA.ne', hB.ne']
theorem missing_ray_lower_at_offset {a x : ℝ} (ha : a ≤ 881/1000) (hx : 0 ≤ x)
    (hclip : -contactRadius ≤ a+x) : 1/(π*(x+53/25)) ≤ missingRay (a+x) := by
  let z := x+881/1000
  have hax : a+x ≤ z := by dsimp only [z]; linarith only [ha]
  have hz := hclip.trans hax
  have hcap : capRadius ≤ z+π := by unfold capRadius contactRadius at *; linarith only [hz]
  have hmore : -contactRadius ≤ z+2*π := by linarith only [hz,Real.pi_pos]
  have hshift := missingRay_lower hmore
  rw [show z+2*π+2*π=z+4*π by ring, show z+2*π+π=z+3*π by ring] at hshift
  have hmono : missingRay z ≤ missingRay (a+x) := by
    apply Summable.tsum_le_tsum _ (missingRay_summable hz) (missingRay_summable hclip)
    intro j
    apply exterior_antitone
    unfold location
    linarith only [hax]
  apply le_trans _ hmono
  rw [missing_ray_split hz]
  exact (rational_tail_two_terms hx).trans (add_le_add (exterior_rational_bounds hcap).1 hshift)
open MeasureTheory Set Krzyz.ReferenceResidual
theorem outer_periodic_ray_lower {z : ℝ} (hz : z ∈ Icc contactRadius π) :
    exterior (2*π) ≤ periodicLoad z := by
  have hz0 := contactRadius_pos.le.trans hz.1
  have e0 : exterior (rayDistance z 0) = 1 := by
    have he : rayDistance z 0 = π-z := by
      simp [rayDistance, abs_sub_comm z π, abs_of_nonneg (sub_nonneg.2 hz.2)]
    rw [he]
    apply exterior_eq_one_of_le_capRadius
    unfold capRadius
    have h := hz.1
    unfold contactRadius at h
    linarith only [h]
  have em : rayDistance z (-1) = z+π := by
    unfold rayDistance
    norm_num
    exact add_nonneg hz0 Real.pi_pos.le
  have hsum := (summable_periodic_exterior z).sum_le_tsum ({0,-1} : Finset ℤ)
    (fun j _ => exterior_nonneg _)
  have hne : (0:ℤ) ≠ -1 := by decide
  simp only [Finset.mem_singleton, hne, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, em, e0] at hsum
  rw [periodicLoad, latticeDistance_eq_self_of_nonneg_of_le_pi hz0 hz.2,
    contact_eq_one_of_contactRadius_le hz.1]
  have hmono := exterior_antitone (show z+π ≤ 2*π by linarith only [hz.2])
  linarith only [hsum,hmono]
theorem clipped_primitive_margin : (3/25:ℝ) < referencePrimitive (-contactRadius) := by
  have hd : contactRadius ≤ π := by unfold contactRadius; linarith only [Real.pi_pos]
  have hg := intervalIntegral.integral_mono_on hd
    (intervalIntegrable_const (μ := volume) (c := exterior (2*π)))
    (continuous_periodicLoad.intervalIntegrable contactRadius π)
    (fun _ hz => outer_periodic_ray_lower hz)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hg
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (continuous_periodicLoad.intervalIntegrable (μ := volume) 0 contactRadius)
    (continuous_periodicLoad.intervalIntegrable contactRadius π)
  change referencePrimitive contactRadius + _ = referencePrimitive π at hadd
  rw [referencePrimitive_pi] at hadd
  have hcap : capRadius ≤ 2*π := by unfold capRadius; linarith only [Real.pi_gt_d6]
  have half := (exterior_rational_bounds hcap).1
  have hpos : 0 < π-contactRadius := by unfold contactRadius; linarith only [Real.pi_pos]
  have hp : π^2 ≤ (22/7:ℝ)^2 :=
    pow_le_pow_left₀ Real.pi_pos.le (by linarith only [Real.pi_lt_d6]) 2
  have hnum : (3/25:ℝ) < (π-contactRadius)*(2/((2*π)^2+1)) := by
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ (by positivity)).2
    unfold contactRadius
    nlinarith only [hp,Real.pi_gt_d6]
  rw [referencePrimitive_odd]
  linarith only [hadd,hg,hnum,mul_le_mul_of_nonneg_left half hpos.le]
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open MeasureTheory Set Krzyz.HandAddendum
noncomputable def weightPeak (L s : ℝ) := L*(1+s)/2
noncomputable def slopeDenominator (L s x : ℝ) := 1-s*(2*x/L-1)
noncomputable def weightDerivative (L s x : ℝ) :=
  (weightPeak L s-x)/(Real.sqrt (x*(L-x))*(slopeDenominator L s x)^2)
theorem weight_den_pos {L s x : ℝ} (hL : 0 < L) (hs : |s| < 1) (hx : x ∈ Icc 0 L) :
    0 < slopeDenominator L s x := by
  have hq : |2*x/L-1| ≤ 1 := by
    apply abs_le.2
    have hlo : 0 ≤ 2*x/L := div_nonneg (mul_nonneg (by norm_num) hx.1) hL.le
    have hhi : 2*x/L ≤ 2 := (div_le_iff₀ hL).2 (by linarith only [hx.2])
    constructor <;> linarith only [hlo,hhi]
  have h := mul_le_mul_of_nonneg_left hq (abs_nonneg s)
  rw [← abs_mul, mul_one] at h
  exact sub_pos.2 ((le_abs_self _).trans_lt (h.trans_lt hs))
theorem handWeight_continuous {L s : ℝ} (hL : 0 < L) (hs : |s| < 1) :
    ContinuousOn (handWeight L s) (Icc 0 L) := by
  unfold handWeight
  apply (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))).continuousOn.div
    (by fun_prop)
  exact fun x hx => (weight_den_pos hL hs hx).ne'
theorem physical_weight_deriv {L s x : ℝ} (hL : 0 < L) (hs : |s| < 1) (hx : x ∈ Ioo 0 L) :
    HasDerivAt (handWeight L s) (weightDerivative L s x) x := by
  let w := Real.sqrt (x*(L-x))
  let d := slopeDenominator L s x
  have hpos := mul_pos hx.1 (sub_pos.2 hx.2)
  have hw : 0 < w := Real.sqrt_pos.2 hpos
  have hw2 : w^2 = x*(L-x) := Real.sq_sqrt hpos.le
  have hd : 0 < d := weight_den_pos hL hs ⟨hx.1.le,hx.2.le⟩
  have dr : HasDerivAt (fun y : ℝ => y*(L-y)) (L-2*x) x := by
    apply HasDerivAt.congr_deriv ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub L))
    ring
  have dd : HasDerivAt (slopeDenominator L s) (-(s*(2/L))) x := by
    unfold slopeDenominator
    apply HasDerivAt.congr_deriv ((((((hasDerivAt_id' x).const_mul 2).div_const L).sub_const 1).const_mul s).const_sub 1)
    simp only [mul_one]
  apply HasDerivAt.congr_deriv ((dr.sqrt hpos.ne').div dd hd.ne')
  change ((L-2*x)/(2*w)*d-w*(-(s*(2/L))))/d^2 = (L*(1+s)/2-x)/(w*d^2)
  field_simp [hL.ne',hw.ne',hd.ne']
  dsimp only [d,slopeDenominator]
  field_simp [hL.ne']
  linear_combination (4*s) * hw2
theorem handWeight_at_peak {L s : ℝ} (hL : 0 < L) (hs : |s| < 1) :
    handWeight L s (weightPeak L s) = L/(2*Real.sqrt (1-s^2)) := by
  have hs2 : s^2 < 1 := by simpa using (sq_lt_sq₀ (abs_nonneg s) zero_le_one).2 hs
  have hp : 0 < 1-s^2 := sub_pos.2 hs2
  have hden : slopeDenominator L s (weightPeak L s) = 1-s^2 := by
    unfold slopeDenominator weightPeak
    field_simp [hL.ne']
    ring
  have hnum : weightPeak L s*(L-weightPeak L s) = (L/2)^2*(1-s^2) := by unfold weightPeak; ring
  change Real.sqrt (weightPeak L s*(L-weightPeak L s))/(slopeDenominator L s (weightPeak L s)) = _
  rw [hden, hnum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ L/2)]
  apply (div_eq_div_iff hp.ne' (mul_pos (by norm_num) (Real.sqrt_pos.2 hp)).ne').2
  nlinarith only [congrArg (fun u : ℝ => L*u) (Real.sq_sqrt hp.le)]
theorem two_sided_variation_bound {a p b M : ℝ} {W W' P : ℝ → ℝ}
    (hap : a ≤ p) (hpb : p ≤ b) (hP : Continuous P)
    (hW : ContinuousOn W (Icc a b)) (hD : ∀ x ∈ Ioo a b, HasDerivAt W (W' x) x)
    (hbound : ∀ x ∈ Icc a b, |P x| ≤ M)
    (hrise : ∀ x ∈ Ioo a p, 0 ≤ W' x) (hfall : ∀ x ∈ Ioo p b, W' x ≤ 0) :
    (∫ x in a..b, P x*W' x) ≤ M*(2*W p-W a-W b) := by
  have h1 := hW.mono (Icc_subset_Icc le_rfl hpb)
  have h2 := hW.mono (Icc_subset_Icc hap le_rfl)
  have d1 (x : ℝ) (hx : x ∈ Ioo a p) := hD x ⟨hx.1,hx.2.trans_le hpb⟩
  have d2 (x : ℝ) (hx : x ∈ Ioo p b) := hD x ⟨hap.trans_lt hx.1,hx.2⟩
  have i1 : IntervalIntegrable W' volume a p := (intervalIntegrable_iff_integrableOn_Ioc_of_le hap).2
    (intervalIntegral.integrableOn_deriv_of_nonneg h1 d1 hrise)
  have ineg : IntegrableOn (fun x => -W' x) (Ioc p b) :=
    intervalIntegral.integrableOn_deriv_of_nonneg h2.neg (fun x hx => (d2 x hx).neg)
      (fun x hx => neg_nonneg.2 (hfall x hx))
  have i2 : IntervalIntegrable W' volume p b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpb).2
    (by simpa using ineg.neg)
  have iP1 := i1.continuousOn_mul hP.continuousOn
  have iP2 := i2.continuousOn_mul hP.continuousOn
  have hL := intervalIntegral.integral_mono_on_of_le_Ioo hap iP1 (i1.const_mul M) (fun x hx =>
    mul_le_mul_of_nonneg_right (abs_le.1 (hbound x ⟨hx.1.le,hx.2.le.trans hpb⟩)).2 (hrise x hx))
  have hR := intervalIntegral.integral_mono_on_of_le_Ioo hpb iP2 (i2.const_mul (-M)) (fun x hx =>
    mul_le_mul_of_nonpos_right (abs_le.1 (hbound x ⟨hap.trans hx.1.le,hx.2.le⟩)).1 (hfall x hx))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hap h1 d1 i1] at hL
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpb h2 d2 i2] at hR
  rw [← intervalIntegral.integral_add_adjacent_intervals iP1 iP2]
  linarith only [hL,hR]
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open MeasureTheory Set
noncomputable def spanCoord (L u : ℝ) := L*u^2/(1+u^2)
theorem span_substitution {L : ℝ} (hL : 0 < L) (W : ℝ → ℝ) :
    (∫ x in (0:ℝ)..L, W x) =
      ∫ u in Ioi (0:ℝ), (2*L*u/(1+u^2)^2)*W (spanCoord L u) := by
  let φ := spanCoord L
  let j := fun u : ℝ => 2*L*u/(1+u^2)^2
  have hd (u : ℝ) : 0 < 1+u^2 := by positivity
  have hc (u : ℝ) : L-φ u = L/(1+u^2) := by
    dsimp only [φ, spanCoord]
    field_simp [(hd u).ne']
    ring
  have hder (u : ℝ) : HasDerivAt φ (j u) u := by
    have hu : HasDerivAt (fun x : ℝ => x^2) (2*u) u := by simpa using hasDerivAt_pow 2 u
    apply HasDerivAt.congr_deriv (HasDerivAt.fun_div (hu.const_mul L) (hu.const_add 1) (hd u).ne')
    dsimp only [j]
    ring
  have himg : φ '' Ioi (0:ℝ) = Ioo 0 L := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨div_pos (mul_pos hL (sq_pos_of_pos hu)) (hd u), sub_pos.1 ((hc u) ▸ div_pos hL (hd u))⟩
    · intro hx
      have hx' := sub_pos.2 hx.2
      let u := Real.sqrt (x/(L-x))
      have hu : 0 < u := Real.sqrt_pos.2 (div_pos hx.1 hx')
      have hu2 : u^2 = x/(L-x) := Real.sq_sqrt (div_pos hx.1 hx').le
      refine ⟨u, hu, (div_eq_iff (hd u).ne').2 ?_⟩
      rw [hu2]
      field_simp [hx'.ne']
      ring
  have hmono : StrictMonoOn φ (Ioi 0) := by
    intro u hu v _ huv
    have hpow := (sq_lt_sq₀ (le_of_lt hu) (hu.trans huv).le).2 huv
    have hinv := div_lt_div_of_pos_left hL (hd u) (add_lt_add_right hpow 1)
    linarith only [hc u, hc v, hinv]
  have hJac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ => (hder u).hasDerivWithinAt) hmono.injOn W
  rw [himg] at hJac
  rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo, hJac]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change |j u| * W (φ u) = j u * W (φ u)
  rw [abs_of_nonneg (show 0 ≤ j u from div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL.le) hu.le)
    (sq_nonneg _))]
noncomputable def quadraticFraction (a b u : ℝ) := u^2/((a^2+u^2)*(b^2+u^2))
theorem quadratic_fraction_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ u in Ioi (0:ℝ), quadraticFraction a b u) = Real.pi/(2*(a+b)) := by
  have h := integral_quadratic_over_reciprocal_quartic (mul_pos ha hb) (add_pos ha hb)
  have hfun (u : ℝ) : quadraticFraction a b u = u^2*(((u^2-a*b)^2+(a+b)^2*u^2)⁻¹) := by
    unfold quadraticFraction
    rw [div_eq_mul_inv, show (a^2+u^2)*(b^2+u^2) = (u^2-a*b)^2+(a+b)^2*u^2 by ring]
  simpa only [hfun] using h
noncomputable def normalizedSpanWeight (L R x : ℝ) :=
  2*R*Real.sqrt (x/(L-x))/(R^2+x/(L-x))
theorem normalized_tail_integral {L D R : ℝ} (hL : 0 < L) (hD : 0 < D) (hR : 0 < R) :
    (1/(2*Real.pi)) * (∫ x in (0:ℝ)..L,
      normalizedSpanWeight L R x*((x+D)⁻¹+(L-x+D)⁻¹)) =
      R/(R+Real.sqrt (D/(L+D)))-R/(R+Real.sqrt ((L+D)/D)) := by
  let t := L+D
  let b := Real.sqrt (D/t)
  let c := Real.sqrt (t/D)
  have ht : 0 < t := add_pos hL hD
  have hb : 0 < b := Real.sqrt_pos.2 (div_pos hD ht)
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos ht hD)
  have hb2 : b^2 = D/t := Real.sq_sqrt (div_pos hD ht).le
  have hc2 : c^2 = t/D := Real.sq_sqrt (div_pos ht hD).le
  have htrans (u : ℝ) (hu : 0 < u) :
      (2*L*u/(1+u^2)^2)*(normalizedSpanWeight L R (spanCoord L u)*
        ((spanCoord L u+D)⁻¹+(L-spanCoord L u+D)⁻¹)) =
      4*R*(quadraticFraction R b u-quadraticFraction R c u) := by
    have hd : 0 < 1+u^2 := by positivity
    have hlow : L-spanCoord L u = L/(1+u^2) := by
      unfold spanCoord
      field_simp [hd.ne']
      ring
    have hr : spanCoord L u / (L-spanCoord L u) = u^2 := by
      rw [hlow]
      unfold spanCoord
      field_simp [hd.ne', hL.ne']
    have hleft : spanCoord L u+D = (D+t*u^2)/(1+u^2) := by
      unfold spanCoord t
      field_simp [hd.ne']
      ring
    have hright : L-spanCoord L u+D = (t+D*u^2)/(1+u^2) := by
      rw [hlow]
      dsimp only [t]
      field_simp [hd.ne']
      ring
    have h1 : 0 < D+t*u^2 := by positivity
    have h2 : 0 < t+D*u^2 := by positivity
    have h3 : 0 < R^2+u^2 := by positivity
    have h4 : 0 < D/t+u^2 := by positivity
    have h5 : 0 < t/D+u^2 := by positivity
    rw [normalizedSpanWeight, hr, Real.sqrt_sq hu.le, hleft, hright]
    dsimp only [quadraticFraction]
    rw [hb2, hc2]
    field_simp [hL.ne',hD.ne',ht.ne',hd.ne',h1.ne',h2.ne',h3.ne',h4.ne',h5.ne']
    dsimp only [t]
    ring
  have hIb := quadratic_fraction_integral hR hb
  have hIc := quadratic_fraction_integral hR hc
  have hbI := Integrable.of_integral_ne_zero (hIb.trans_ne (div_pos Real.pi_pos (by positivity)).ne')
  have hcI := Integrable.of_integral_ne_zero (hIc.trans_ne (div_pos Real.pi_pos (by positivity)).ne')
  rw [span_substitution hL, setIntegral_congr_fun measurableSet_Ioi htrans,
    integral_const_mul, integral_sub hbI hcI, hIb, hIc]
  change _ = R/(R+b)-R/(R+c)
  field_simp [Real.pi_ne_zero,(add_pos hR hb).ne',(add_pos hR hc).ne']
  ring
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open MeasureTheory Set
theorem clipped_variation_estimate {u p v L M C : ℝ} {W W' P P' R f : ℝ → ℝ}
    (hup : u ≤ p) (hpv : p ≤ v) (hM : 0 ≤ M) (hWu : 0 ≤ W u) (hWv : 0 ≤ W v)
    (hW : ContinuousOn W (Icc u v)) (hWD : ∀ x ∈ Ioo u v, HasDerivAt W (W' x) x)
    (hP : Continuous P) (hPD : ∀ x, HasDerivAt P (P' x) x) (hPc : Continuous P')
    (hbound : ∀ x ∈ Icc u v, |P x| ≤ M)
    (hrise : ∀ x ∈ Ioo u p, 0 ≤ W' x) (hfall : ∀ x ∈ Ioo p v, W' x ≤ 0)
    (htrim : (∫ x in (0:ℝ)..L, f x*W x) ≤ (∫ x in u..v, W x*P' x) - ∫ x in u..v, R x*W x)
    (htails : (∫ x in (0:ℝ)..L, R x*W x) ≤ (∫ x in u..v, R x*W x) + C*(W u+W v))
    (hclip : W v*P v-W u*P u + C*(W u+W v) ≤ 0) :
    (∫ x in (0:ℝ)..L, f x*W x) ≤ 2*M*W p - ∫ x in (0:ℝ)..L, R x*W x := by
  have huv := hup.trans hpv
  have d1 (x : ℝ) (hx : x ∈ Ioo u p) := hWD x ⟨hx.1,hx.2.trans_le hpv⟩
  have d2 (x : ℝ) (hx : x ∈ Ioo p v) := hWD x ⟨hup.trans_lt hx.1,hx.2⟩
  have i1 : IntervalIntegrable W' volume u p := (intervalIntegrable_iff_integrableOn_Ioc_of_le hup).2
    (intervalIntegral.integrableOn_deriv_of_nonneg (hW.mono (Icc_subset_Icc le_rfl hpv)) d1 hrise)
  have ineg : IntegrableOn (fun x => -W' x) (Ioc p v) := intervalIntegral.integrableOn_deriv_of_nonneg
    (hW.mono (Icc_subset_Icc hup le_rfl)).neg (fun x hx => (d2 x hx).neg)
    (fun x hx => neg_nonneg.2 (hfall x hx))
  have i2 : IntervalIntegrable W' volume p v := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpv).2
    (by simpa using ineg.neg)
  have hI := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=u) (b:=v) (by simpa only [uIcc_of_le huv] using hW) hP.continuousOn
    (by simpa only [min_eq_left huv,max_eq_right huv] using hWD)
    (fun x _ => hPD x) (i1.trans i2) (hPc.intervalIntegrable u v)
  have hvar := two_sided_variation_bound hup hpv hP.neg hW hWD
    (fun x hx => by simpa only [Pi.neg_apply,abs_neg] using hbound x hx) hrise hfall
  have he (x : ℝ) : (-P) x*W' x = -(W' x*P x) := by change (-P x)*W' x = _; ring
  simp_rw [he] at hvar
  rw [intervalIntegral.integral_neg] at hvar
  linarith only [htrim,htails,hclip,hI,hvar,mul_nonneg hM hWu,mul_nonneg hM hWv]
theorem outside_piece {a b C : ℝ} {R W : ℝ → ℝ} (hab : a ≤ b)
    (hR : ContinuousOn R (Icc a b)) (hW : ContinuousOn W (Icc a b))
    (hR0 : ∀ x ∈ Icc a b, 0 ≤ R x) (hRbound : ∀ x ∈ Icc a b, R x ≤ C)
    {top : ℝ} (htop : 0 ≤ top) (hWbound : ∀ x ∈ Icc a b, W x ≤ top) :
    (∫ x in a..b, R x*W x) ≤ (b-a)*C*top := by
  have h := intervalIntegral.integral_mono_on hab ((hR.mul hW).intervalIntegrable_of_Icc hab)
    (intervalIntegrable_const (μ := volume) (c := C*top))
    (fun x hx => (mul_le_mul_of_nonneg_left (hWbound x hx) (hR0 x hx)).trans
      (mul_le_mul_of_nonneg_right (hRbound x hx) htop))
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  simpa only [Pi.mul_apply, mul_assoc] using h
theorem clipping_tail_cost {u v L C e : ℝ} {R W : ℝ → ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L) (hC : 0 ≤ C)
    (hleft : u ≤ e) (hright : L-v ≤ e)
    (hR : ContinuousOn R (Icc 0 L)) (hW : ContinuousOn W (Icc 0 L))
    (hR0 : ∀ x ∈ Icc 0 L, 0 ≤ R x) (hRb : ∀ x ∈ Icc 0 L, R x ≤ C)
    (hWu : 0 ≤ W u) (hWv : 0 ≤ W v)
    (hWl : ∀ x ∈ Icc 0 u, W x ≤ W u) (hWr : ∀ x ∈ Icc v L, W x ≤ W v) :
    (∫ x in (0:ℝ)..L, R x*W x) ≤ (∫ x in u..v, R x*W x) + (e*C)*(W u+W v) := by
  have hA : Icc 0 u ⊆ Icc 0 L := Icc_subset_Icc le_rfl (huv.trans hv)
  have hB : Icc u v ⊆ Icc 0 L := Icc_subset_Icc hu hv
  have hE : Icc v L ⊆ Icc 0 L := Icc_subset_Icc (hu.trans huv) le_rfl
  have ha := outside_piece hu (hR.mono hA) (hW.mono hA) (fun x hx => hR0 x (hA hx))
    (fun x hx => hRb x (hA hx)) hWu hWl
  have hb := outside_piece hv (hR.mono hE) (hW.mono hE) (fun x hx => hR0 x (hE hx))
    (fun x hx => hRb x (hE hx)) hWv hWr
  have i1 : IntervalIntegrable (fun x => R x*W x) volume 0 u :=
    ((hR.mul hW).mono hA).intervalIntegrable_of_Icc hu
  have i2 : IntervalIntegrable (fun x => R x*W x) volume u v :=
    ((hR.mul hW).mono hB).intervalIntegrable_of_Icc huv
  have i3 : IntervalIntegrable (fun x => R x*W x) volume v L :=
    ((hR.mul hW).mono hE).intervalIntegrable_of_Icc hv
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  rw [sub_zero] at ha
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hleft (mul_nonneg hC hWu),
    mul_le_mul_of_nonneg_right hright (mul_nonneg hC hWv)]
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open MeasureTheory Set Krzyz.HandAddendum
theorem slope_radicals {s : ℝ} (hs : |s| < 1) :
    let A := Real.sqrt (1-s^2)
    let R := (1+s)/A
    0 < A ∧ 0 < R ∧ R^2 = (1+s)/(1-s) ∧ R+1/R = 2/A ∧ R/A = 1/(1-s) := by
  let A := Real.sqrt (1-s^2)
  have hp : 0 < 1+s := by linarith only [(abs_lt.1 hs).1]
  have hq : 0 < 1-s := sub_pos.2 (abs_lt.1 hs).2
  have hz : 0 < 1-s^2 := by nlinarith only [mul_pos hp hq]
  have ha : 0 < A := Real.sqrt_pos.2 hz
  have ha2 : A^2 = 1-s^2 := Real.sq_sqrt hz.le
  refine ⟨ha,div_pos hp ha,?_,?_,?_⟩
  · change ((1+s)/A)^2 = (1+s)/(1-s)
    rw [div_pow, ha2]
    field_simp [hz.ne',hq.ne']
    ring
  · change (1+s)/A+1/((1+s)/A) = 2/A
    field_simp [hp.ne',ha.ne']
    nlinarith only [ha2]
  · change ((1+s)/A)/A = 1/(1-s)
    rw [div_div, ← sq, ha2]
    field_simp [hq.ne',hz.ne']
    ring
theorem scale_weight_fraction {k z d q N b : ℝ} (hd : d ≠ 0) (hq : q ≠ 0) (hb : b ≠ 0)
    (h : b*q*k = N*d) : k*z/d = (N/b)*z/q := by
  field_simp [hd, hq, hb]
  linear_combination z*h
theorem physical_weight_normalized {L s x : ℝ} (hL : 0 < L) (hs : |s| < 1)
    (hx : x ∈ Ioo 0 L) :
    let A := Real.sqrt (1-s^2)
    let R := (1+s)/A
    handWeight L s x = L/(2*A)*normalizedSpanWeight L R x := by
  let A := Real.sqrt (1-s^2)
  let R := (1+s)/A
  obtain ⟨ha,hr,hr2,_,hra⟩ := slope_radicals hs
  have hq : 0 < 1-s := sub_pos.2 (abs_lt.1 hs).2
  have hk := sub_pos.2 hx.2
  have hd := weight_den_pos hL hs ⟨hx.1.le,hx.2.le⟩
  have hden : 0 < R^2+x/(L-x) := add_pos (sq_pos_of_pos hr) (div_pos hx.1 hk)
  have hw : Real.sqrt (x*(L-x)) = (L-x)*Real.sqrt (x/(L-x)) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hk.le (Real.sqrt_nonneg _))).1
    rw [Real.sq_sqrt (mul_pos hx.1 hk).le, mul_pow, Real.sq_sqrt (div_pos hx.1 hk).le]
    field_simp [hk.ne']
  have hD : (1-s)*(R^2+x/(L-x))*(L-x) = L*slopeDenominator L s x := by
    rw [show R^2 = (1+s)/(1-s) from hr2]
    unfold slopeDenominator
    field_simp [hq.ne',hL.ne',hk.ne']
    ring
  have hquad : L/(2*A)*(2*R) = L/(1-s) := by
    rw [show L/(2*A)*(2*R) = L*(R/A) by ring, show R/A = 1/(1-s) from hra]
    ring
  change Real.sqrt (x*(L-x))/slopeDenominator L s x = L/(2*A)*((2*R)*Real.sqrt (x/(L-x))/(R^2+x/(L-x)))
  rw [hw, ← mul_div_assoc, ← mul_assoc, hquad]
  exact scale_weight_fraction hd.ne' hden.ne' hq.ne' hD
theorem normalized_tail_ratio {L D R A : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hR : 0 < R) (hA : 0 < A) (hRs : R+1/R = 2/A) :
    R/(R+Real.sqrt (D/(L+D)))-R/(R+Real.sqrt ((L+D)/D)) =
      L/(L+2*D+2*Real.sqrt (D*(L+D))/A) := by
  let b := Real.sqrt (D/(L+D))
  have ht := add_pos hL hD
  have hb : 0 < b := Real.sqrt_pos.2 (div_pos hD ht)
  have hb2 : b^2 = D/(L+D) := Real.sq_sqrt (div_pos hD ht).le
  have hc : Real.sqrt ((L+D)/D) = 1/b := by
    rw [show (L+D)/D = (D/(L+D))⁻¹ by rw [inv_div], Real.sqrt_inv, one_div]
  have hB : Real.sqrt (D*(L+D)) = b*(L+D) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_pos hb ht).le).1
    rw [Real.sq_sqrt (mul_pos hD ht).le, mul_pow, hb2]
    field_simp [ht.ne']
  have hden : 0 < 1+b^2+b*(R+1/R) := by positivity
  rw [hc]
  change R/(R+b)-R/(R+1/b) = _
  calc
    _ = (1-b^2)/(1+b^2+b*(R+1/R)) := by
      field_simp [hb.ne',hR.ne',(add_pos hR hb).ne',(add_pos hR (one_div_pos.2 hb)).ne',hden.ne']
      ring
    _ = _ := by
      rw [hb2,hRs,hB]
      have hd1 : 0 < 1+D/(L+D)+b*(2/A) := by positivity
      have hd2 : 0 < L+2*D+2*(b*(L+D))/A := by positivity
      field_simp [ht.ne',hA.ne',hd1.ne',hd2.ne']
      ring
theorem physical_two_tail_integral {L D s : ℝ} (hL : 0 < L) (hD : 0 < D) (hs : |s| < 1) :
    (1/Real.pi)*(∫ x in (0:ℝ)..L, handWeight L s x*((x+D)⁻¹+(L-x+D)⁻¹)) =
      (L/Real.sqrt (1-s^2))*(L/(L+2*D+2*Real.sqrt (D*(L+D))/Real.sqrt (1-s^2))) := by
  let A := Real.sqrt (1-s^2)
  let R := (1+s)/A
  obtain ⟨ha,hr,_,hrs,_⟩ := slope_radicals hs
  have heq : (∫ x in (0:ℝ)..L, handWeight L s x*((x+D)⁻¹+(L-x+D)⁻¹)) =
      (L/(2*A))*(∫ x in (0:ℝ)..L, normalizedSpanWeight L R x*((x+D)⁻¹+(L-x+D)⁻¹)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le hL.le
    intro x hx
    change handWeight L s x * _ = L/(2*A)*(normalizedSpanWeight L R x * _)
    rw [physical_weight_normalized hL hs hx]
    ring
  have h := (normalized_tail_integral hL hD hr).trans (normalized_tail_ratio hL hD hr ha hrs)
  rw [heq, ← h]
  dsimp only [A, R]
  ring
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open MeasureTheory Set Krzyz.HandAddendum Krzyz.ReferenceResidual Krzyz.ReferenceNear
open Krzyz.ReferenceProfile Krzyz.ReferenceTail
open scoped Real
theorem clip_integral {u v L : ℝ} {f : ℝ → ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L)
    (hl : ∀ x ∈ Ioo 0 u, f x = 0) (hr : ∀ x ∈ Ioo v L, f x = 0)
    (hmid : ContinuousOn f (Icc u v)) : (∫ x in (0:ℝ)..L, f x) = ∫ x in u..v, f x := by
  have hli : IntervalIntegrable f volume 0 u := (intervalIntegrable_congr_uIoo
    (by rw [uIoo_of_le hu]; exact hl : EqOn f (fun _ => 0) (uIoo 0 u))).2 intervalIntegrable_const
  have hri : IntervalIntegrable f volume v L := (intervalIntegrable_congr_uIoo
    (by rw [uIoo_of_le hv]; exact hr : EqOn f (fun _ => 0) (uIoo v L))).2 intervalIntegrable_const
  have hmi : IntervalIntegrable f volume u v := hmid.intervalIntegrable_of_Icc huv
  rw [← intervalIntegral.integral_add_adjacent_intervals (hli.trans hmi) hri,
    ← intervalIntegral.integral_add_adjacent_intervals hli hmi,
    intervalIntegral.integral_congr_Ioo_of_le hu hl, intervalIntegral.integral_congr_Ioo_of_le hv hr]
  simp
theorem negative_moment_of_direct_test {m : ℕ} {α β s : ℝ} (hα : |α| ≤ 881/1000)
    (hβ : |β| ≤ 881/1000) (hs : 0 ≤ s) (hL : 1 ≤ spanLength m α β)
    (hdirect : slopeTailTest (spanLength m α β) s) : handMoment m α β (-s) < 0 := by
  let L := spanLength m α β
  let δ := contactRadius
  let D : ℝ := 53/25
  let e : ℝ := 311/1000
  let M : ℝ := 269/500
  let C := 2/(π*D)
  let u := max 0 (-δ-α)
  let b := max 0 (-δ-β)
  let v := L-b
  let p := weightPeak L (-s)
  let W := handWeight L (-s)
  let g := weightDerivative L (-s)
  let P := fun x => referencePrimitive (α+x)
  let P' := fun x => periodicLoad (α+x)
  let R := fun x : ℝ => (1/π)*((x+D)⁻¹+(L-x+D)⁻¹)
  let f := fun x => spanLoad m (α+x)
  obtain ⟨hs1,hfrac,hpeak⟩ := hdirect
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have habs : |-s| < 1 := by rw [abs_neg,abs_of_nonneg hs]; exact hs1
  have hD : 0 < D := by norm_num [D]
  have hc : 0 ≤ C := by dsimp only [C]; positivity
  have hec : e*C ≤ 3/25 := by
    dsimp only [e,C,D]
    rw [mul_div_assoc']
    apply (div_le_iff₀ (by positivity)).2
    linarith only [Real.pi_gt_d6]
  have hwidth (a : ℝ) (ha : |a| ≤ 881/1000) : max 0 (-δ-a) ≤ e := by
    apply max_le (by norm_num [e])
    dsimp only [e,δ,contactRadius]
    linarith only [(abs_le.1 ha).1,Real.pi_gt_d6]
  have hu : 0 ≤ u := le_max_left _ _
  have hb : 0 ≤ b := le_max_left _ _
  have hue : u ≤ e := hwidth _ hα
  have hbe : b ≤ e := hwidth _ hβ
  have hpe : e ≤ p := by simpa only [p,weightPeak,sub_eq_add_neg] using hpeak
  have hpr : e ≤ L-p := by
    dsimp only [p,weightPeak,e]
    nlinarith only [hL,mul_nonneg hl.le hs]
  have hup := hue.trans hpe
  have hpv : p ≤ v := by dsimp only [v]; linarith only [hpr,hbe]
  have huv := hup.trans hpv
  have hv : v ≤ L := by dsimp only [v]; linarith only [hb]
  have hopen : ∀ x ∈ Ioo u v, x ∈ Ioo 0 L := fun x hx => ⟨hu.trans_lt hx.1,hx.2.trans_le hv⟩
  have hclosed : Icc u v ⊆ Icc 0 L := Icc_subset_Icc hu hv
  have hOpp (x : ℝ) : opposite m (α+x) = β+(L-x) := by dsimp only [L,spanLength,opposite]; ring
  have hactive (x : ℝ) (hx : x ∈ Icc u v) :
      -contactRadius ≤ α+x ∧ -contactRadius ≤ opposite m (α+x) := by
    have h1 : -δ-α ≤ u := le_max_right _ _
    have h2 : -δ-β ≤ b := le_max_right _ _
    rw [hOpp]
    change -δ ≤ α+x ∧ -δ ≤ β+(L-x)
    dsimp only [v] at hx
    constructor <;> linarith only [hx.1,hx.2,h1,h2]
  have hW := handWeight_continuous hl habs
  have hWD (x : ℝ) (hx : x ∈ Ioo 0 L) : HasDerivAt W (g x) x := physical_weight_deriv hl habs hx
  have rise (x : ℝ) (hx : x ≤ p) : 0 ≤ g x := div_nonneg (sub_nonneg.2 hx)
    (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  have fall (x : ℝ) (hx : p ≤ x) : g x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx)
    (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  have hp0 := hu.trans hup
  have hpL := hpv.trans hv
  have hmon : MonotoneOn W (Icc 0 p) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hW.mono (Icc_subset_Icc le_rfl hpL))
      (f' := g)
    · intro x hx
      rw [interior_Icc] at hx
      exact (hWD x ⟨hx.1,hx.2.trans_le hpL⟩).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact rise x hx.2.le
  have hant : AntitoneOn W (Icc p L) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hW.mono (Icc_subset_Icc hp0 le_rfl))
      (f' := g)
    · intro x hx
      rw [interior_Icc] at hx
      exact (hWD x ⟨hp0.trans_lt hx.1,hx.2⟩).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact fall x hx.1.le
  have hWpos (x : ℝ) (hx : x ∈ Icc 0 L) : 0 ≤ W x :=
    div_nonneg (Real.sqrt_nonneg _) (weight_den_pos hl habs hx).le
  have hWu := hWpos u ⟨hu,(huv.trans hv)⟩
  have hWv := hWpos v ⟨hu.trans huv,hv⟩
  have hRc : ContinuousOn R (Icc 0 L) := by
    apply continuousOn_const.mul
    apply ContinuousOn.add
    · exact (continuous_id.add continuous_const).continuousOn.inv₀ (fun x hx => (add_pos_of_nonneg_of_pos hx.1 hD).ne')
    · exact ((continuous_const.sub continuous_id).add continuous_const).continuousOn.inv₀
        (fun x hx => (add_pos_of_nonneg_of_pos (sub_nonneg.2 hx.2) hD).ne')
  have hRb (x : ℝ) (hx : x ∈ Icc 0 L) : 0 ≤ R x ∧ R x ≤ C := by
    have h1 : D ≤ x+D := by linarith only [hx.1]
    have h2 : D ≤ L-x+D := by linarith only [hx.2]
    have hfrac' := add_le_add (inv_anti₀ hD h1) (inv_anti₀ hD h2)
    constructor
    · exact mul_nonneg (by positivity) (add_nonneg (inv_nonneg.2 (hD.le.trans h1)) (inv_nonneg.2 (hD.le.trans h2)))
    · apply (mul_le_mul_of_nonneg_left hfrac' (by positivity : 0 ≤ 1/π)).trans
      dsimp only [C]
      apply le_of_eq
      field_simp [Real.pi_ne_zero,hD.ne']
      norm_num
  have hpay := clipping_tail_cost hu huv hv hc hue (by dsimp only [v]; linarith only [hbe]) hRc hW
    (fun x hx => (hRb x hx).1) (fun x hx => (hRb x hx).2) hWu hWv
    (fun x hx => hmon ⟨hx.1,hx.2.trans hup⟩ ⟨hu,hup⟩ hx.2)
    (fun x hx => hant ⟨hpv,hv⟩ ⟨hpv.trans hx.1,hx.2⟩ hx.1)
  have hPD (x : ℝ) : HasDerivAt P (P' x) x := (hasDerivAt_referencePrimitive (α+x)).comp_const_add α x
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun x => (hPD x).continuousAt
  have hP'c : Continuous P' := continuous_periodicLoad.comp (continuous_const.add continuous_id)
  have ha1 : (e*C)*W u ≤ W u*P u := by
    by_cases hz : u = 0
    · have hw : W u = 0 := by rw [hz]; simp [W,handWeight]
      rw [hw,mul_zero,zero_mul]
    · have he : u = -δ-α := max_eq_right (by exact le_of_lt (lt_of_not_ge fun hh => hz (max_eq_left hh)))
      have harg : α+u = -contactRadius := by change α+u = -δ; linarith only [he]
      have hp' : e*C ≤ P u := by dsimp only [P]; rw [harg]; exact hec.trans clipped_primitive_margin.le
      simpa only [mul_comm (W u)] using mul_le_mul_of_nonneg_right hp' hWu
  have ha2 : W v*P v ≤ -(e*C)*W v := by
    by_cases hz : b = 0
    · have hw : W v = 0 := by dsimp only [v]; rw [hz,sub_zero]; simp [W,handWeight]
      rw [hw,mul_zero,zero_mul]
    · have he : b = -δ-β := max_eq_right (by exact le_of_lt (lt_of_not_ge fun hh => hz (max_eq_left hh)))
      have harg : α+v = contactRadius + (m:ℝ)*(2*π) := by dsimp only [v,L,spanLength]; rw [he]; dsimp only [δ]; ring
      have hp' : P v ≤ -(e*C) := by
        dsimp only [P]
        rw [harg, referencePrimitive_periodic.nat_mul m contactRadius]
        have hneg := clipped_primitive_margin
        rw [referencePrimitive_odd] at hneg
        simpa only [neg_neg] using neg_le_neg (hec.trans hneg.le)
      simpa only [mul_comm (W v)] using mul_le_mul_of_nonneg_right hp' hWv
  have hfact : ContinuousOn f (Icc u v) := (continuousOn_spanLoad_active m).comp
    (continuous_const.add continuous_id).continuousOn (fun x hx => hactive x hx)
  have hcut := clip_integral hu huv hv (f := fun x => f x*W x)
    (fun x hx => by
      have hx' : x < -δ-α := (lt_max_iff.1 hx.2).resolve_left (not_lt.2 hx.1.le)
      have hn' : ¬(-contactRadius ≤ α+x ∧ -contactRadius ≤ opposite m (α+x)) := by
        intro h
        have hleft := h.1
        change -δ ≤ α+x at hleft
        linarith only [hx',hleft]
      simp [f,spanLoad,hn'])
    (fun x hx => by
      have hx' : L-x < b := by dsimp only [v] at hx; linarith only [hx.1]
      have hn : L-x < -δ-β := (lt_max_iff.1 hx').resolve_left (not_lt.2 (sub_nonneg.2 hx.2.le))
      have hn' : ¬(-contactRadius ≤ α+x ∧ -contactRadius ≤ opposite m (α+x)) := by
        intro h
        have hr := h.2
        rw [hOpp] at hr
        change -δ ≤ β+(L-x) at hr
        linarith only [hn,hr]
      simp [f,spanLoad,hn'])
    (hfact.mul (hW.mono hclosed))
  have htrim : (∫ x in (0:ℝ)..L, f x*W x) ≤ (∫ x in u..v, W x*P' x) - ∫ x in u..v, R x*W x := by
    have hWP : IntervalIntegrable (fun x => W x*P' x) volume u v :=
      ((hW.mono hclosed).mul hP'c.continuousOn).intervalIntegrable_of_Icc huv
    have hRW : IntervalIntegrable (fun x => R x*W x) volume u v :=
      ((hRc.mono hclosed).mul (hW.mono hclosed)).intervalIntegrable_of_Icc huv
    rw [hcut, ← intervalIntegral.integral_sub hWP hRW]
    apply intervalIntegral.integral_mono_on huv ((hfact.mul (hW.mono hclosed)).intervalIntegrable_of_Icc huv)
      ((((hW.mono hclosed).mul hP'c.continuousOn).sub ((hRc.mono hclosed).mul (hW.mono hclosed))).intervalIntegrable_of_Icc huv)
    intro x hx
    obtain ⟨ha,hb'⟩ := hactive x hx
    have h1 := missing_ray_lower_at_offset (abs_le.1 hα).2 (hclosed hx).1 ha
    rw [hOpp] at hb'
    have h2 := missing_ray_lower_at_offset (abs_le.1 hβ).2 (sub_nonneg.2 (hclosed hx).2) hb'
    have hr0 : R x = 1/(π*(x+53/25))+1/(π*(L-x+53/25)) := by
      dsimp only [R,D]
      have hleft : 0 < x+53/25 := add_pos_of_nonneg_of_pos (hclosed hx).1 (by norm_num)
      have hright : 0 < L-x+53/25 := add_pos_of_nonneg_of_pos (sub_nonneg.2 (hclosed hx).2) (by norm_num)
      field_simp [Real.pi_ne_zero, hleft.ne', hright.ne']
    have hload : f x ≤ P' x-R x := by
      dsimp only [f,P']
      rw [spanLoad_eq_periodic_sub_tails ha (hactive x hx).2,hOpp,hr0]
      linarith only [h1,h2]
    change f x * W x ≤ W x * P' x - R x * W x
    calc
      _ ≤ (P' x - R x) * W x := mul_le_mul_of_nonneg_right hload (hWpos x (hclosed hx))
      _ = _ := by ring
  have hmaster := clipped_variation_estimate hup hpv (by norm_num [M] : 0 ≤ M) hWu hWv
    (hW.mono hclosed) (fun x hx => hWD x (hopen x hx)) hPc hPD hP'c
    (fun x _ => (Krzyz.ReferenceMiddle.referencePrimitive_bound (α+x)).le.trans (by norm_num [M]))
    (fun x hx => rise x hx.2.le) (fun x hx => fall x hx.1.le) htrim hpay
    (by linarith only [ha1,ha2])
  have heq : (∫ x in (0:ℝ)..L, R x*W x) =
      (L/Real.sqrt (1-(-s)^2))*(L/(L+2*D+2*Real.sqrt (D*(L+D))/Real.sqrt (1-(-s)^2))) := by
    rw [← physical_two_tail_integral hl hD habs,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [W,R]
    ring
  rw [heq,show W p = L/(2*Real.sqrt (1-(-s)^2)) from handWeight_at_peak hl habs,neg_sq] at hmaster
  have hs2 : s^2 < 1 := by simpa using (sq_lt_sq₀ hs zero_le_one).2 hs1
  have hr0 : 0 < Real.sqrt (1-s^2) := Real.sqrt_pos.2 (sub_pos.2 hs2)
  have hs' : M < L/(L+2*D+2*Real.sqrt (D*(L+D))/Real.sqrt (1-s^2)) := hfrac
  have hstrict := mul_lt_mul_of_pos_left hs' (div_pos hl hr0)
  change (∫ x in (0:ℝ)..L, f x*W x) < 0
  apply hmaster.trans_lt
  rw [show 2*M*(L/(2*Real.sqrt (1-s^2))) = (L/Real.sqrt (1-s^2))*M by ring]
  linarith only [hstrict]
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open Krzyz.HandAddendum Krzyz.ReferenceNear
theorem direct_tail_at_physical_pole {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    directTailTest L (poleFromSlope L s) ↔ slopeTailTest L s := by
  have hsum : L+2*poleFromSlope L s = L/s := by
    unfold poleFromSlope
    field_simp [hs.ne']
    ring
  have hback : L/(L+2*poleFromSlope L s) = s := by
    rw [hsum]
    field_simp [hL.ne', hs.ne']
  change slopeTailTest L (L/(L+2*poleFromSlope L s)) ↔ slopeTailTest L s
  rw [hback]
theorem large_direct_handMoment_neg {m : ℕ} {α β s : ℝ} (hm : 30 ≤ m)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000) (hs : 0 ≤ s)
    (hcase : s = 0 ∨ 13/4 ≤ poleFromSlope (spanLength m α β) s) :
    handMoment m α β (-s) < 0 := by
  have hlen : spanLength m α β = Krzyz.OuterPair.gapSpan (2*Real.pi) α β m := by
    unfold spanLength Krzyz.OuterPair.gapSpan
    ring
  have hL : 185 ≤ spanLength m α β := by
    rw [hlen]
    exact span_ge_185 hm hα hβ
  apply negative_moment_of_direct_test hα hβ hs (by linarith only [hL])
  by_cases hzero : s = 0
  · subst s
    exact direct_tail_at_zero (by linarith only [hL])
  · exact (direct_tail_at_physical_pole (by linarith only [hL]) (lt_of_le_of_ne hs (Ne.symm hzero))).1
      (direct_tail_of_large_length hL (hcase.resolve_left hzero))
end Krzyz.HandEstimates

end
end
end Source_KrzyzLargeSpanReduction

-- Source file: KrzyzLargeSpanEstimates.lean
section Source_KrzyzLargeSpanEstimates

noncomputable section
namespace Krzyz.HandEstimates
open Set ReferenceProfile ReferenceResidual ReferenceTail ReferencePrimitives RayTail HandChord
open scoped Real
theorem firstPeriod_telescoping_ray {z : ℝ} (hz : 0 ≤ z) :
    exterior (π+(z+2*π)) ≤ 1/(π*(z+6)) - 1/(π*(z+6+2*π)) := by
  have hx : 0 ≤ z+2*π := by positivity
  have h₁ : 0 < z+6 := by positivity
  have h₂ : 0 < z+6+2*π := by positivity
  have hprod : (z+6)*(z+6+2*π) ≤ (z+2*π+31/25)*(z+2*π+503/100) := by
    nlinarith only [hz, Real.pi_gt_three,
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le hz,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) Real.pi_gt_three.le 2]
  calc
    _ ≤ 2/((z+2*π+31/25)*(z+2*π+503/100)) := firstPeriod_exterior_le hx
    _ ≤ 2/((z+6)*(z+6+2*π)) := div_le_div_of_nonneg_left (by norm_num) (mul_pos h₁ h₂) hprod
    _ = _ := by
      field_simp [Real.pi_ne_zero, h₁.ne', h₂.ne']
      ring
theorem firstPeriod_missingRay_le {y : ℝ} (hy : 0 ≤ y) :
    missingRay y ≤ 2/((y+31/25)*(y+503/100)) + 1/(π*(y+6)) := by
  let f := fun j : ℕ => exterior (location (y+π) (2*π) j)
  let g := fun j : ℕ => 1/(π*(y+6+2*π*j))
  have hs : Summable f := missingRay_summable ((neg_nonpos.mpr contactRadius_pos.le).trans hy)
  have hstep (j : ℕ) : f (j+1) ≤ g j-g (j+1) := by
    have hx : 0 ≤ y+2*π*j := by positivity
    convert firstPeriod_telescoping_ray hx using 1 <;> dsimp [f,g,location] <;> push_cast <;> ring_nf
  have hpartial (j : ℕ) : (∑ i ∈ Finset.range (j+1), f i) ≤ f 0 + g 0 - g j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, hstep j]
  have hall : ∀ j : ℕ, (∑ i ∈ Finset.range j, f i) ≤ f 0 + g 0 := by
    intro j
    cases j with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty]
      exact add_nonneg (exterior_nonneg _) (by dsimp [g]; positivity)
    | succ j =>
      have hg : 0 ≤ g j := by dsimp [g]; positivity
      exact (hpartial j).trans (sub_le_self _ hg)
  have hu : missingRay y ≤ f 0 + g 0 := le_of_tendsto' hs.hasSum.tendsto_sum_nat hall
  apply hu.trans
  simpa only [f, g, location, Nat.cast_zero, mul_zero, add_zero, add_comm y π] using
    add_le_add_left (firstPeriod_exterior_le hy) (1/(π*(y+6)))
theorem firstPeriod_next_ray {z : ℝ} (hz : z ≤ 2*π) (j : ℕ) :
    rayDistance z ((j+1:ℕ):ℤ) = location ((2*π-z)+π) (2*π) j := by
  unfold rayDistance location
  push_cast
  have hj : 0 ≤ (j:ℝ)*π := mul_nonneg (Nat.cast_nonneg j) Real.pi_pos.le
  have hd : z-(2*((j:ℝ)+1)+1)*π ≤ 0 := by nlinarith only [hz,Real.pi_pos,hj]
  rw [abs_of_nonpos hd]
  ring
theorem firstPeriod_sum_le {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : z ≤ 2*π) :
    (∑ j ∈ Finset.range m, exterior (rayDistance z j)) ≤
      exterior |z-π| + missingRay (2*π-z) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [Finset.sum_range_succ']
  have hs := missingRay_summable (z:=2*π-z)
    ((neg_nonpos.mpr contactRadius_pos.le).trans (sub_nonneg.mpr hz))
  have hu := hs.sum_le_tsum (Finset.range k) (fun j _ => exterior_nonneg _)
  have hsum : (∑ j ∈ Finset.range k, exterior (rayDistance z ((j+1:ℕ):ℤ))) =
      ∑ j ∈ Finset.range k, exterior (location ((2*π-z)+π) (2*π) j) :=
    Finset.sum_congr rfl (fun j _ => congrArg exterior (firstPeriod_next_ray hz j))
  rw [hsum]
  simp only [Nat.cast_zero, rayDistance, Int.cast_zero,
    mul_zero, zero_add, one_mul]
  exact (add_le_add_left hu _).trans_eq (add_comm _ _)
theorem firstPeriod_lattice_at_right {z : ℝ} (hz : z ≤ 2*π)
    (hn : 2*π-z ≤ contactRadius) : latticeDistance z = 2*π-z := by
  have hp := latticeDistance_periodic (z-2*π)
  rw [sub_add_cancel] at hp
  rw [hp, ←neg_sub (2*π) z, latticeDistance_even]
  exact latticeDistance_eq_self_of_nonneg_of_le_pi (sub_nonneg.mpr hz)
    (by unfold contactRadius at hn; linarith only [hn, Real.pi_pos])
theorem firstPeriod_density_upper {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : z ≤ 2*π) :
    spanLoad m z ≤ missingRay (2*π-z) - gapDeficit (2*π-z) -
      (if z ∈ Icc (3/20:ℝ) (2/5) then 3/5 else 0) := by
  have htop : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hr : -contactRadius ≤ opposite m z := by
    unfold opposite
    nlinarith only [contactRadius_pos, hz, mul_le_mul_of_nonneg_right htop Real.pi_pos.le]
  have hq : 0 ≤ 2*π-z := sub_nonneg.mpr hz
  have hmiss : 0 ≤ missingRay (2*π-z) := tsum_nonneg (fun _ => exterior_nonneg _)
  by_cases ha : -contactRadius ≤ z
  · rw [spanLoad, if_pos ⟨ha,hr⟩]
    have hsum := firstPeriod_sum_le hm hz
    by_cases hn : 2*π-z ≤ contactRadius
    · have hz' : π ≤ z := by unfold contactRadius at hn; linarith only [hn,Real.pi_pos]
      have hnb : z ∉ Icc (3/20:ℝ) (2/5) := fun h => by linarith only [h.2,hz',Real.pi_gt_three]
      rw [if_neg hnb, sub_zero, firstPeriod_lattice_at_right hz hn, gapDeficit, abs_of_nonneg hq]
      have he : |z-π| = π-(2*π-z) := by rw [abs_of_nonneg (sub_nonneg.mpr hz')]; ring
      rw [he] at hsum
      linarith only [hsum]
    · rw [gapDeficit_eq_zero (by rw [abs_of_nonneg hq]; exact (lt_of_not_ge hn).le), sub_zero]
      by_cases hb : z ∈ Icc (3/20:ℝ) (2/5)
      · rw [if_pos hb, latticeDistance_eq_self_of_nonneg_of_le_pi
          (by linarith only [hb.1]) (by linarith only [hb.2, Real.pi_gt_three])]
        linarith only [hsum, exterior_le_one |z-π|, firstPeriod_contact_lower hb.2]
      · rw [if_neg hb, sub_zero]
        linarith only [hsum, exterior_le_one |z-π|, one_le_contact (latticeDistance z)]
  · have hnb : z ∉ Icc (3/20:ℝ) (2/5) := fun h => by linarith only [lt_of_not_ge ha,h.1,contactRadius_pos]
    have hq' : contactRadius ≤ |2*π-z| := by
      rw [abs_of_nonneg hq]
      linarith only [lt_of_not_ge ha,Real.pi_pos]
    simpa only [spanLoad, ha, false_and, if_false, gapDeficit_eq_zero hq', if_neg hnb, sub_zero]
      using hmiss
end Krzyz.HandEstimates
noncomputable section
namespace Krzyz.HandEstimates
open MeasureTheory Set
def firstPolynomial (q : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, v => firstPolynomial q n v + q^(n+1)*v^(2*n)
def firstCoefficients (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => firstCoefficients q n + q^(n+1)/(2*n+1:ℕ)
def firstReciprocalIntegral (q : ℝ) := ∫ v in (0:ℝ)..1, q/(1-q*v^2)
theorem firstPolynomial_continuous (q : ℝ) (n : ℕ) : Continuous (firstPolynomial q n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.add (continuous_const.mul (continuous_id.pow _))
theorem firstPolynomial_identity (q v : ℝ) (n : ℕ) :
    (1-q*v^2)*firstPolynomial q n v = q - q^(n+1)*v^(2*n) := by
  induction n with
  | zero => simp [firstPolynomial]
  | succ n ih =>
    rw [firstPolynomial,mul_add,ih, show 2*(n+1)=2*n+2 by omega, pow_add,
      pow_succ q (n+1)]
    ring
theorem firstPolynomial_integral (q : ℝ) (n : ℕ) :
    (∫ v in (0:ℝ)..1, firstPolynomial q n v) = firstCoefficients q n := by
  induction n with
  | zero => simp [firstPolynomial,firstCoefficients]
  | succ n ih =>
    simp only [firstPolynomial,firstCoefficients]
    have hn : IntervalIntegrable (fun v : ℝ => q^(n+1)*v^(2*n)) volume 0 1 :=
      (continuous_const.mul (continuous_id.pow (2*n))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((firstPolynomial_continuous q n).intervalIntegrable (μ:=volume) 0 1) hn,
      ih, intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
theorem firstReciprocal_integrable {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    IntervalIntegrable (fun v : ℝ => q/(1-q*v^2)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  apply continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2)))
  intro v hv
  have hv2 : v^2 ≤ 1 := by simpa using pow_le_pow_left₀ hv.1 hv.2 2
  exact (sub_pos.mpr ((by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv2 hq :
    q*v^2 ≤ q).trans_lt hq')).ne'
theorem firstReciprocal_bounds {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    firstCoefficients q n ≤ firstReciprocalIntegral q ∧
    firstReciprocalIntegral q ≤ firstCoefficients q n + q^(n+1)/((1-q)*(2*n+1:ℕ)) := by
  let p := firstPolynomial q n
  let c := q^(n+1)/(1-q)
  have hp := (firstPolynomial_continuous q n).intervalIntegrable (μ:=volume) 0 1
  have hk := firstReciprocal_integrable hq hq'
  have hrem : IntervalIntegrable (fun v : ℝ => c*v^(2*n)) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow (2*n))).intervalIntegrable _ _
  have hpoint (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      p v ≤ q/(1-q*v^2) ∧ q/(1-q*v^2) ≤ p v + c*v^(2*n) := by
    have hv₂ : v^2 ≤ 1 := by simpa using pow_le_pow_left₀ hv.1 hv.2 2
    have hvq : q*v^2 ≤ q := by simpa using mul_le_mul_of_nonneg_left hv₂ hq
    have hden : 0 < 1-q*v^2 := sub_pos.mpr (hvq.trans_lt hq')
    have hN : 0 ≤ q^(n+1)*v^(2*n) := mul_nonneg (pow_nonneg hq _) (pow_nonneg hv.1 _)
    have he : q/(1-q*v^2)-p v = (q^(n+1)*v^(2*n))/(1-q*v^2) := by
      field_simp [hden.ne']
      linarith only [firstPolynomial_identity q v n]
    have hu := div_le_div_of_nonneg_left hN (sub_pos.mpr hq') (sub_le_sub_left hvq 1)
    have hmul : q^(n+1)*v^(2*n)/(1-q) = c*v^(2*n) := by dsimp [c]; ring
    rw [hmul] at hu
    constructor
    · linarith only [he, div_nonneg hN hden.le]
    · linarith only [he,hu]
  have lo := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one hp hk
    (fun v hv => (hpoint v hv).1)
  have hi := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one hk (hp.add hrem)
    (fun v hv => (hpoint v hv).2)
  change _ ≤ (∫ v in (0:ℝ)..1, firstPolynomial q n v+c*v^(2*n)) at hi
  rw [intervalIntegral.integral_add hp hrem, firstPolynomial_integral,
    intervalIntegral.integral_const_mul, integral_pow] at hi
  rw [firstPolynomial_integral] at lo
  refine ⟨lo, hi.trans_eq ?_⟩
  congr 1
  dsimp only [c]
  simp [div_eq_mul_inv, mul_comm, mul_assoc]
end Krzyz.HandEstimates
noncomputable section
namespace Krzyz.HandEstimates
open MeasureTheory Set ReferenceProfile ReferenceTail ReferenceResidual
open scoped Real
def firstRationalMajorant (A t : ℝ) :=
  4*A/((A*t+31/25)*(A*t+503/100)) + (100/157)*A/(A*t+6)
theorem firstMajorantNumerator {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ 8) (hv' : v ≤ 8) :
    0 ≤ 4*((31/25)*(503/100)-u*v)*(u+6)*(v+6) +
      (600/157)*(u+31/25)*(u+503/100)*(v+31/25)*(v+503/100) := by
  have huv := mul_nonneg hu hv
  have hmax : u*v ≤ 64 := (mul_le_mul hu' hv' hv (by norm_num)).trans_eq (by norm_num)
  nlinarith only [hu,hv,huv,sq_nonneg u,sq_nonneg v,
    mul_le_mul_of_nonneg_right hu' huv, mul_le_mul_of_nonneg_right hv' huv,
    mul_le_mul_of_nonneg_right hmax huv]
theorem firstRationalMajorant_mono {A M t : ℝ} (hA : 0 ≤ A) (hAM : A ≤ M)
    (hM : M ≤ 8) (ht : t ∈ Icc 0 1) : firstRationalMajorant A t ≤ firstRationalMajorant M t := by
  let u := A*t
  let v := M*t
  have hu : 0 ≤ u := mul_nonneg hA ht.1
  have hv : 0 ≤ v := mul_nonneg (hA.trans hAM) ht.1
  have hu' : u ≤ 8 := (by simpa only [u,mul_one] using mul_le_mul_of_nonneg_left ht.2 hA :
    u ≤ A).trans (hAM.trans hM)
  have hv' : v ≤ 8 := (by simpa only [v,mul_one] using mul_le_mul_of_nonneg_left ht.2 (hA.trans hAM) :
    v ≤ M).trans hM
  let d := (u+31/25)*(u+503/100)*(v+31/25)*(v+503/100)*(u+6)*(v+6)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hscale : (firstRationalMajorant M t - firstRationalMajorant A t)*d =
      (M-A)*(4*((31/25)*(503/100)-u*v)*(u+6)*(v+6) +
       (600/157)*(u+31/25)*(u+503/100)*(v+31/25)*(v+503/100)) := by
    change ((4*M/((v+31/25)*(v+503/100))+(100/157)*M/(v+6))-
      (4*A/((u+31/25)*(u+503/100))+(100/157)*A/(u+6)))*d = _
    dsimp only [d]
    field_simp [show u+31/25 ≠ 0 by positivity, show v+31/25 ≠ 0 by positivity,
      show u+503/100 ≠ 0 by positivity, show v+503/100 ≠ 0 by positivity,
      show u+6 ≠ 0 by positivity, show v+6 ≠ 0 by positivity]
    dsimp only [u,v]
    ring
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hd).mp
    (hscale ▸ mul_nonneg (sub_nonneg.mpr hAM) (firstMajorantNumerator hu hv hu' hv')))
theorem firstMajorant_integrable {M : ℝ} (hM : 0 < M) :
    IntervalIntegrable (fun v : ℝ => firstRationalMajorant M (1-v^2)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  have hn (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : 0 ≤ M*(1-v^2) :=
    mul_nonneg hM.le (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hv.1 hv.2 2))
  unfold firstRationalMajorant
  exact (continuousOn_const.div (by fun_prop) (fun v hv => by have := hn v hv; positivity)).add
    (continuousOn_const.div (by fun_prop) (fun v hv => by have := hn v hv; positivity))
def firstQ (M B : ℝ) := M/(M+B)
theorem firstQ_mem {M B : ℝ} (hM : 0 < M) (hB : 0 < B) : firstQ M B ∈ Ico 0 1 :=
  ⟨div_nonneg hM.le (add_pos hM hB).le, (div_lt_one (add_pos hM hB)).2 (lt_add_of_pos_right _ hB)⟩
theorem firstMajorant_integral {M : ℝ} (hM : 0 < M) :
    (∫ v in (0:ℝ)..1, firstRationalMajorant M (1-v^2)) =
      (400/379)*(firstReciprocalIntegral (firstQ M (31/25)) -
        firstReciprocalIntegral (firstQ M (503/100))) +
        (100/157)*firstReciprocalIntegral (firstQ M 6) := by
  let F (b v : ℝ) := firstQ M b/(1-firstQ M b*v^2)
  have hF (b : ℝ) (hb : 0 < b) : IntervalIntegrable (F b) volume 0 1 :=
    firstReciprocal_integrable (firstQ_mem hM hb).1 (firstQ_mem hM hb).2
  have he (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (b : ℝ) (hb : 0 < b) :
      F b v = M/(M*(1-v^2)+b) := by
    have hn : 0 ≤ M*(1-v^2) :=
      mul_nonneg hM.le (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hv.1 hv.2 2))
    have H : 0 < M*(1-v^2)+b := add_pos_of_nonneg_of_pos hn hb
    have hf : 1-firstQ M b*v^2 = (M*(1-v^2)+b)/(M+b) := by
      dsimp only [firstQ]
      field_simp [(add_pos hM hb).ne']
      ring
    dsimp only [F]
    rw [hf]
    dsimp only [firstQ]
    field_simp [H.ne', (add_pos hM hb).ne']
  have hEq : (∫ v in (0:ℝ)..1, firstRationalMajorant M (1-v^2)) =
      ∫ v in (0:ℝ)..1, (400/379)*(F (31/25) v-F (503/100) v)+(100/157)*F 6 v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    change firstRationalMajorant M (1-v^2) =
      (400/379)*(F (31/25) v - F (503/100) v)+(100/157)*F 6 v
    rw [he v hv (31/25) (by norm_num), he v hv (503/100) (by norm_num), he v hv 6 (by norm_num)]
    unfold firstRationalMajorant
    have hn : 0 ≤ M*(1-v^2) :=
      mul_nonneg hM.le (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hv.1 hv.2 2))
    field_simp [show M*(1-v^2)+31/25 ≠ 0 by positivity,
      show M*(1-v^2)+503/100 ≠ 0 by positivity, show M*(1-v^2)+6 ≠ 0 by positivity]
    ring
  rw [hEq, intervalIntegral.integral_add
    (((hF (31/25) (by norm_num)).sub (hF (503/100) (by norm_num))).const_mul (400/379))
    ((hF 6 (by norm_num)).const_mul (100/157)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hF (31/25) (by norm_num)) (hF (503/100) (by norm_num))]
  rfl
def firstUpper (q : ℝ) :=
  firstCoefficients q 11 + q^12/((1-q)*23)
theorem firstMajorant_endpoint {M c : ℝ} (hM : 0 < M)
    (hc : (400/379)*(firstUpper (firstQ M (31/25))-firstCoefficients (firstQ M (503/100)) 11)+
      (100/157)*firstUpper (firstQ M 6) < c) :
    (∫ v in (0:ℝ)..1, firstRationalMajorant M (1-v^2)) < c := by
  have h (b : ℝ) (hb : 0 < b) := firstReciprocal_bounds
    (firstQ_mem hM hb).1 (firstQ_mem hM hb).2 11
  have h₁ := (h (31/25) (by norm_num)).2
  have h₂ := (h (503/100) (by norm_num)).1
  have h₃ := (h 6 (by norm_num)).2
  change firstReciprocalIntegral _ ≤ firstUpper _ at h₁ h₃
  rw [firstMajorant_integral hM]
  linarith only [h₁,h₂,h₃,hc]
theorem firstPeriod_scaled_missingRay {A M c : ℝ} (hA : 0 < A) (hAM : A ≤ M) (hM : M ≤ 8)
    (hc : (∫ v in (0:ℝ)..1, firstRationalMajorant M (1-v^2)) < c) :
    (∫ v in (0:ℝ)..1, 2*A*missingRay (A*(1-v^2))) < c := by
  have hx (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : 1-v^2 ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hv.1 hv.2 2), by linarith only [sq_nonneg v]⟩
  have hI : IntervalIntegrable (fun v : ℝ => 2*A*missingRay (A*(1-v^2))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply continuousOn_const.mul (continuousOn_missingRay.comp (by fun_prop) ?_)
    exact fun v hv => (neg_nonpos.mpr contactRadius_pos.le).trans (mul_nonneg hA.le (hx v hv).1)
  apply (intervalIntegral.integral_mono_on zero_le_one hI (firstMajorant_integrable (hA.trans_le hAM)) ?_).trans_lt hc
  intro v hv
  let y := A*(1-v^2)
  have hy : 0 ≤ y := mul_nonneg hA.le (hx v hv).1
  have hπ : 314/100 ≤ π := by linarith only [Real.pi_gt_d6]
  have hden : 0 < (314/100)*(y+6) := by positivity
  have htail := (one_div_le_one_div_of_le hden (mul_le_mul_of_nonneg_right hπ (by positivity : 0 ≤ y+6)))
  have hupper := mul_le_mul_of_nonneg_left ((firstPeriod_missingRay_le hy).trans (add_le_add_right htail _))
    (by positivity : 0 ≤ 2*A)
  have hrec : 1/((314/100)*(y+6)) = (50/157)/(y+6) := by
    rw [←div_div]
    norm_num
  rw [hrec] at hupper
  apply LE.le.trans ?_ (firstRationalMajorant_mono hA.le hAM hM (hx v hv))
  dsimp only [firstRationalMajorant]
  dsimp only [y] at hupper
  convert hupper using 1
  ring
theorem firstPeriod_scaled_missingRay_small {A : ℝ} (hA : 0 < A) (hA' : A ≤ 63/10) :
    (∫ v in (0:ℝ)..1, 2*A*missingRay (A*(1-v^2))) < 29/25 :=
  firstPeriod_scaled_missingRay hA hA' (by norm_num)
    (firstMajorant_endpoint (by norm_num) (by norm_num [firstUpper,firstQ,firstCoefficients]))
theorem firstPeriod_scaled_missingRay_large {A : ℝ} (hA : 0 < A) (hA' : A ≤ 36/5) :
    (∫ v in (0:ℝ)..1, 2*A*missingRay (A*(1-v^2))) < 121/100 :=
  firstPeriod_scaled_missingRay hA hA' (by norm_num)
    (firstMajorant_endpoint (by norm_num) (by norm_num [firstUpper,firstQ,firstCoefficients]))
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open Set
theorem firstPeriod_weight_pos {t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x) :
    0 < largePoleWeight t x := div_pos (Real.sqrt_pos.2 hx) (add_pos_of_pos_of_nonneg hx ht)
theorem firstPeriod_scaled_pole {A t v : ℝ} (hA : 0 < A) (ht : 0 ≤ t)
    (hv : v ∈ Icc 0 1) : v*largePoleWeight t (A*v^2) ≤ largePoleWeight t A := by
  by_cases hz : v = 0
  · rw [hz,zero_mul]
    exact (firstPeriod_weight_pos ht hA).le
  have hvp : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hz)
  have hsq : v^2 ≤ 1 := by simpa using pow_le_pow_left₀ hv.1 hv.2 2
  have h₁ : 0 < A*v^2+t := add_pos_of_pos_of_nonneg (mul_pos hA (sq_pos_of_pos hvp)) ht
  have h₂ : 0 < A+t := add_pos_of_pos_of_nonneg hA ht
  unfold largePoleWeight
  rw [Real.sqrt_mul hA.le,Real.sqrt_sq hv.1,←mul_div_assoc]
  apply (div_le_div_iff₀ h₁ h₂).2
  have htv : t*v^2 ≤ t := by simpa using mul_le_mul_of_nonneg_left hsq ht
  nlinarith only [mul_le_mul_of_nonneg_left htv (Real.sqrt_nonneg A)]
theorem firstPeriod_weight_on_right {x A L t : ℝ} (hx : 0 < x) (hxA : x ≤ A)
    (ht : 0 ≤ t) (htx : t ≤ x) (hL : 0 < L) :
    largePoleWeight t A*Real.sqrt (1-A/L) ≤ largeTaperedWeight L t x := by
  have hA := hx.trans_le hxA
  have hxx := Real.sq_sqrt hx.le
  have haa := Real.sq_sqrt hA.le
  have hxy := Real.sqrt_le_sqrt hxA
  have hprod : t ≤ Real.sqrt A*Real.sqrt x := by
    nlinarith only [htx,hxx,mul_le_mul_of_nonneg_right hxy (Real.sqrt_nonneg x)]
  have hp : largePoleWeight t A ≤ largePoleWeight t x := by
    unfold largePoleWeight
    apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg hA ht) (add_pos_of_pos_of_nonneg hx ht)).2
    have he : Real.sqrt x*(A+t)-Real.sqrt A*(x+t) =
        (Real.sqrt A-Real.sqrt x)*(Real.sqrt A*Real.sqrt x-t) := by
      calc
        _ = Real.sqrt x*((Real.sqrt A)^2+t)-Real.sqrt A*((Real.sqrt x)^2+t) := by rw [hxx,haa]
        _ = _ := by ring
    exact sub_nonneg.mp (he ▸ mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hprod))
  exact mul_le_mul hp (Real.sqrt_le_sqrt (sub_le_sub_left (div_le_div_of_nonneg_right hxA hL.le) 1))
    (Real.sqrt_nonneg _) (firstPeriod_weight_pos ht hx).le
theorem firstPeriod_weight_on_left_block {x A L t : ℝ} (hx : 3/20 ≤ x) (hx' : x ≤ 13/10)
    (hA : 27/5 ≤ A) (hL : 185 ≤ L) (ht : 0 ≤ t) (ht' : t ≤ 13/4) :
    (1/3)*largePoleWeight t A ≤ largeTaperedWeight L t x := by
  let r : ℝ := 13/4
  have hp : 0 < x := by linarith only [hx]
  have ha : 0 < A := by linarith only [hA]
  have hxa : x ≤ A := by linarith only [hx',hA]
  have hl : 0 < L := by linarith only [hL]
  have hr : 0 < r := by norm_num [r]
  have hw : largePoleWeight r A ≤ 5/18 := by
    apply (div_le_iff₀ (add_pos ha hr)).2
    dsimp only [r]
    nlinarith only [sq_nonneg (Real.sqrt A-9/5),Real.sq_sqrt ha.le]
  have low : 1/10 ≤ largePoleWeight r x := by
    apply (le_div_iff₀ (add_pos hp hr)).2
    dsimp only [r]
    by_cases hc : x ≤ 1/2
    · have hs : 19/50 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
      linarith only [hs,hc]
    · have hs : 7/10 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [lt_of_not_ge hc])
      linarith only [hs,hx']
  have hbase : (7/20)*largePoleWeight r A ≤ largePoleWeight r x := by linarith only [hw,low]
  have hbase' : (7/20)*Real.sqrt A ≤ Real.sqrt x*((A+r)/(x+r)) := by
    change (7/20)*(Real.sqrt A/(A+r)) ≤ Real.sqrt x/(x+r) at hbase
    rw [←mul_div_assoc] at hbase
    rw [←mul_div_assoc]
    exact (le_div_iff₀ (add_pos hp hr)).2 ((div_le_div_iff₀ (add_pos ha hr) (add_pos hp hr)).1 hbase)
  have hrat : (A+r)/(x+r) ≤ (A+t)/(x+t) := by
    apply (div_le_div_iff₀ (add_pos hp hr) (add_pos_of_pos_of_nonneg hp ht)).2
    have htr : t ≤ r := ht'
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxa) (sub_nonneg.mpr htr)]
  have hscaled : (7/20)*largePoleWeight t A ≤ largePoleWeight t x := by
    unfold largePoleWeight
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg ha ht) (add_pos_of_pos_of_nonneg hp ht)).2
    have h := hbase'.trans (mul_le_mul_of_nonneg_left hrat (Real.sqrt_nonneg x))
    rw [←mul_div_assoc] at h
    exact (le_div_iff₀ (add_pos_of_pos_of_nonneg hp ht)).1 h
  have htaper : 49/50 ≤ Real.sqrt (1-x/L) := by
    apply Real.le_sqrt_of_sq_le
    have hxl : x/L ≤ 1/100 := (div_le_iff₀ hl).2 (by linarith only [hx',hL])
    linarith only [hxl]
  have hwhole := mul_le_mul hscaled htaper (by norm_num)
    (firstPeriod_weight_pos ht hp).le
  change _ ≤ largePoleWeight t x*Real.sqrt (1-x/L)
  exact (show (1/3)*largePoleWeight t A ≤ ((7/20)*largePoleWeight t A)*(49/50) by
    linarith only [(firstPeriod_weight_pos ht ha).le]).trans hwhole
end Krzyz.HandEstimates
noncomputable section
namespace Krzyz.HandEstimates
open MeasureTheory Set ReferenceProfile ReferenceResidual ReferenceTail ReferenceNear HandChord
open scoped Real
theorem first_deficit_integral {α : ℝ} (hA : contactRadius ≤ 2*π-α) :
    (∫ z in α..2*π, gapDeficit (2*π-z)) = firstPeriodMass := by
  have hzero : (∫ q in contactRadius..2*π-α, gapDeficit q) = 0 := by
    calc
      _ = ∫ _ in contactRadius..2*π-α, (0:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hA
        intro q hq
        exact gapDeficit_eq_zero (hq.1.le.trans (le_abs_self q))
      _ = 0 := by simp
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (continuous_gapDeficit.intervalIntegrable (μ:=volume) 0 contactRadius)
    (continuous_gapDeficit.intervalIntegrable (μ:=volume) contactRadius (2*π-α))
  rw [hzero, add_zero, ←firstPeriodMass_eq_deficit] at hadd
  rw [intervalIntegral.integral_comp_sub_left, sub_self, ←hadd]
def firstBlock (α w z : ℝ) : ℝ :=
  if α ≤ 0 then (Ioc (3/20:ℝ) (2/5)).indicator (fun _ => w/5) z else 0
theorem firstBlock_integrable (α w b : ℝ) :
    IntervalIntegrable (firstBlock α w) volume α b := by
  unfold firstBlock
  by_cases h : α ≤ 0
  · simp only [if_pos h]
    exact ⟨(integrableOn_const (C:=w/5) measure_Ioc_lt_top.ne).indicator measurableSet_Ioc,
      (integrableOn_const (C:=w/5) measure_Ioc_lt_top.ne).indicator measurableSet_Ioc⟩
  · simp only [if_neg h]
    exact intervalIntegrable_const
theorem firstBlock_integral (α w : ℝ) :
    (∫ z in α..2*π, firstBlock α w z) = if α ≤ 0 then w/20 else 0 := by
  unfold firstBlock
  split_ifs with h
  · have ha : α ≤ 3/20 := by linarith only [h]
    have hb : (2/5:ℝ) ≤ 2*π := by linarith only [Real.pi_gt_three]
    have hab : α ≤ 2*π := by linarith only [h,Real.pi_pos]
    have hsub : Ioc (3/20:ℝ) (2/5) ⊆ Ioc α (2*π) := Ioc_subset_Ioc ha hb
    rw [intervalIntegral.integral_of_le hab, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub,
      ←intervalIntegral.integral_of_le (show (3/20:ℝ) ≤ 2/5 by norm_num),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  · simp
theorem firstPeriod_transformed_upper {f : ℝ → ℝ} {α A W : ℝ}
    (hA : 0 < A) (hW : 0 ≤ W)
    (hpoint : ∀ v ∈ Icc (0:ℝ) 1,
      f (α+A*v^2)*(2*A*v) ≤ W*(2*A*missingRay (A*(1-v^2)))) :
    (∫ z in α..α+A, f z) ≤ W*(∫ v in (0:ℝ)..1, 2*A*missingRay (A*(1-v^2))) := by
  let φ := fun v : ℝ => α+A*v^2
  let j := fun v : ℝ => 2*A*v
  have hd (v : ℝ) : HasDerivAt φ (j v) v := by
    apply ((((hasDerivAt_id' v).fun_pow 2).const_mul A).const_add α).congr_deriv
    dsimp [j]
    ring
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a:=(0:ℝ)) (b:=1)
    (g:=f) ((continuous_iff_continuousAt.mpr (fun v => (hd v).continuousAt)).continuousOn)
    (fun v _ => hd v) (fun v hv => by
      rw [min_eq_left zero_le_one,max_eq_right zero_le_one] at hv
      exact mul_nonneg (by positivity : 0 ≤ 2*A) hv.1.le)
  have hzero : φ 0 = α := by simp [φ]
  have hone : φ 1 = α+A := by simp [φ]
  rw [hzero,hone] at he
  have hx (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : 0 ≤ A*(1-v^2) :=
    mul_nonneg hA.le (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hv.1 hv.2 2))
  have hg : IntervalIntegrable (fun v : ℝ => W*(2*A*missingRay (A*(1-v^2)))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply continuousOn_const.mul (continuousOn_const.mul (continuousOn_missingRay.comp (by fun_prop) ?_))
    exact fun v hv => (neg_nonpos.mpr contactRadius_pos.le).trans (hx v hv)
  rw [←he, ←intervalIntegral.integral_const_mul]
  by_cases hi : IntervalIntegrable (fun v => (f ∘ φ) v*j v) volume 0 1
  · exact intervalIntegral.integral_mono_on zero_le_one hi hg hpoint
  · rw [intervalIntegral.integral_undef hi]
    apply intervalIntegral.integral_nonneg zero_le_one
    intro v _
    exact mul_nonneg hW (mul_nonneg (by positivity) (tsum_nonneg (fun _ => exterior_nonneg _)))
theorem large_first_period_bound {m : ℕ} {α β t : ℝ} (hm : 1 ≤ m)
    (hα : |α| ≤ 881/1000) (hL : 185 ≤ spanLength m α β)
    (ht : 0 ≤ t) (ht' : t ≤ 13/4) :
    largePeriodPart m α β t α (2*π) ≤ largePoleWeight t (2*π-α) *
      (29/25-firstPeriodMass*√(1-(2*π-α)/spanLength m α β)) := by
  let A := 2*π-α
  let L := spanLength m α β
  let w := largePoleWeight t A
  let C := w*√(1-A/L)
  let W := largeTaperedWeight L t
  let f := fun z => spanLoad m z*W (z-α)
  let d := fun z => C*gapDeficit (2*π-z)
  let g := fun z => f z + d z + firstBlock α w z
  have ha₁ := (abs_le.mp hα).1
  have ha₂ := (abs_le.mp hα).2
  have hA₀ : 27/5 ≤ A := by dsimp [A]; linarith only [ha₂,Real.pi_gt_d6]
  have hA₁ : A ≤ 36/5 := by dsimp [A]; linarith only [ha₁,Real.pi_lt_d6]
  have hA : 0 < A := by linarith only [hA₀]
  have hl : 0 < L := by change 0 < spanLength m α β; linarith only [hL]
  have hw : 0 < w := firstPeriod_weight_pos ht hA
  have hT : α+A = 2*π := by dsimp [A]; ring
  have hδ : contactRadius ≤ A := by unfold contactRadius; linarith only [hA₀,Real.pi_lt_d6]
  have hW (x : ℝ) (hx : 0 ≤ x) : 0 ≤ W x :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (add_nonneg hx ht)) (Real.sqrt_nonneg _)
  have hH (x : ℝ) (hx : 0 ≤ x) : √(1-x/L) ≤ 1 := by
    apply (Real.sqrt_le_left zero_le_one).2
    linarith only [div_nonneg hx hl.le]
  have hdint : IntervalIntegrable d volume α (2*π) :=
    (continuous_const.mul (continuous_gapDeficit.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hdi : (∫ z in α..2*π, d z) = C*firstPeriodMass := by
    dsimp only [d]
    rw [intervalIntegral.integral_const_mul,first_deficit_integral hδ]
  have hpoint (z : ℝ) (hz : z ∈ Icc α (2*π)) :
      g z ≤ missingRay (2*π-z)*W (z-α) := by
    let x := z-α
    let q := 2*π-z
    have hx : 0 ≤ x := sub_nonneg.mpr hz.1
    have hq : 0 ≤ q := sub_nonneg.mpr hz.2
    have hxa : x ≤ A := by dsimp only [x,A]; linarith only [hz.2]
    have hdef : d z ≤ gapDeficit q*W x := by
      by_cases hr : contactRadius ≤ q
      · have hD := gapDeficit_eq_zero (hr.trans (le_abs_self q))
        change C*gapDeficit q ≤ gapDeficit q*W x
        rw [hD,mul_zero,zero_mul]
      · have hright : t ≤ x := by
          have hsum : x+q = A := by dsimp [x,q,A]; ring
          unfold contactRadius at hr
          linarith only [lt_of_not_ge hr,hA₀,hsum,ht',Real.pi_lt_d6]
        have hpos : 0 < x := by
          have hsum : x+q = A := by dsimp [x,q,A]; ring
          unfold contactRadius at hr
          linarith only [lt_of_not_ge hr,hA₀,hsum,Real.pi_lt_d6]
        exact (mul_comm C (gapDeficit q)).le.trans
          (mul_le_mul_of_nonneg_left (firstPeriod_weight_on_right hpos hxa ht hright hl) (gapDeficit_nonneg q))
    have hb : firstBlock α w z ≤ (if z ∈ Icc (3/20:ℝ) (2/5) then 3/5 else 0)*W x := by
      by_cases ha : α ≤ 0
      · by_cases hz' : z ∈ Ioc (3/20:ℝ) (2/5)
        · rw [firstBlock,if_pos ha,indicator_of_mem hz',if_pos ⟨hz'.1.le,hz'.2⟩]
          have hxs : 3/20 ≤ x := by dsimp [x]; linarith only [hz'.1,ha]
          have hxl : x ≤ 13/10 := by dsimp [x]; linarith only [hz'.2,ha₁]
          have hw' := firstPeriod_weight_on_left_block hxs hxl hA₀ hL ht ht'
          change w/5 ≤ (3/5)*W x
          change (1/3)*w ≤ W x at hw'
          linarith only [hw']
        · rw [firstBlock,if_pos ha,indicator_of_notMem hz']
          exact mul_nonneg (by split <;> norm_num) (hW x hx)
      · rw [firstBlock,if_neg ha]
        exact mul_nonneg (by split <;> norm_num) (hW x hx)
    have hload := mul_le_mul_of_nonneg_right (firstPeriod_density_upper hm hz.2) (hW x hx)
    change spanLoad m z*W x+d z+firstBlock α w z ≤ missingRay q*W x
    change _ ≤ (missingRay q-gapDeficit q-_)*W x at hload
    linarith only [hload,hdef,hb]
  have hsub := firstPeriod_transformed_upper (f:=g) (α:=α) hA hw.le (fun v hv => by
    let x := A*v^2
    have hx : 0 ≤ x := mul_nonneg hA.le (sq_nonneg v)
    have hxa : x ≤ A := by
      simpa only [x,mul_one] using mul_le_mul_of_nonneg_left
        (show v^2 ≤ 1 by simpa using pow_le_pow_left₀ hv.1 hv.2 2) hA.le
    have hz : α+x ∈ Icc α (2*π) := ⟨by linarith only [hx],by linarith only [hxa,hT]⟩
    have h := mul_le_mul_of_nonneg_right (hpoint (α+x) hz) (mul_nonneg (by positivity : 0 ≤ 2*A) hv.1)
    have hx' : α+x-α = x := by ring
    have hq : 2*π-(α+x) = A*(1-v^2) := by dsimp [A,x]; ring
    rw [hx',hq] at h
    have hwp : v*W x ≤ w := calc
      v*W x = (v*largePoleWeight t x)*√(1-x/L) := by dsimp [W,largeTaperedWeight]; ring
      _ ≤ v*largePoleWeight t x := by
        exact (mul_le_mul_of_nonneg_left (hH x hx) (mul_nonneg hv.1
          (div_nonneg (Real.sqrt_nonneg _) (add_nonneg hx ht)))).trans_eq (mul_one _)
      _ ≤ w := firstPeriod_scaled_pole hA ht hv
    have hm₀ : 0 ≤ missingRay (A*(1-v^2)) := tsum_nonneg (fun _ => exterior_nonneg _)
    have hsc := mul_le_mul_of_nonneg_left hwp (mul_nonneg (by positivity : 0 ≤ 2*A) hm₀)
    change g (α+x)*(2*A*v) ≤ _
    nlinarith only [h,hsc])
  rw [hT] at hsub
  change (∫ z in α..2*π, f z) ≤ w*(29/25-firstPeriodMass*√(1-A/L))
  by_cases hf : IntervalIntegrable f volume α (2*π)
  · change (∫ z in α..2*π, f z+d z+firstBlock α w z) ≤ _ at hsub
    rw [intervalIntegral.integral_add (hf.add hdint) (firstBlock_integrable α w (2*π)),
      intervalIntegral.integral_add hf hdint,hdi,firstBlock_integral] at hsub
    by_cases ha : α ≤ 0
    · rw [if_pos ha] at hsub
      have h := mul_le_mul_of_nonneg_left (firstPeriod_scaled_missingRay_large hA hA₁).le hw.le
      dsimp only [C] at hsub
      nlinarith only [hsub,h]
    · rw [if_neg ha,add_zero] at hsub
      have ha' : A ≤ 63/10 := by dsimp [A]; linarith only [lt_of_not_ge ha,Real.pi_lt_d6]
      have h := mul_le_mul_of_nonneg_left (firstPeriod_scaled_missingRay_small hA ha').le hw.le
      dsimp only [C] at hsub
      nlinarith only [hsub,h]
  · rw [intervalIntegral.integral_undef hf]
    have hmH : firstPeriodMass*√(1-A/L) ≤ 1 :=
      (mul_le_mul firstPeriodMass_bounds.2 (hH A hA.le) (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact mul_nonneg hw.le (by linarith only [hmH])
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open MeasureTheory Set
noncomputable def middleCoord (L x : ℝ) := Real.sqrt ((L-x)/x)
noncomputable def middleTailPrimitive (r t : ℝ) :=
  Real.arctan (r*t)/r - (1/5)*Real.arctan t - ((4/5)*r)*Real.arctan (t/r)
theorem middleCoord_deriv {L x : ℝ} (hx : 0 < x) (hxL : x < L) :
    HasDerivAt (middleCoord L) (-(L/(2*middleCoord L x*x^2))) x := by
  have hpos := div_pos (sub_pos.2 hxL) hx
  have ht := Real.sqrt_pos.2 hpos
  have d := ((hasDerivAt_id' x).const_sub L).fun_div (hasDerivAt_id' x) hx.ne'
  apply HasDerivAt.congr_deriv (d.sqrt hpos.ne')
  change ((-1*x-(L-x)*1)/x^2)/(2*Real.sqrt ((L-x)/x)) =
    -(L/(2*Real.sqrt ((L-x)/x)*x^2))
  field_simp [hx.ne', ht.ne']
  ring
theorem middleTailPrimitive_deriv {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (middleTailPrimitive r)
      (1/(1+(r*t)^2) - (1/5)*(1/(1+t^2)) - (4/5)*(1/(1+(t/r)^2))) t := by
  have h₁ := (((hasDerivAt_id' t).const_mul r).arctan).div_const r
  have h₂ := ((hasDerivAt_id' t).div_const r).arctan
  apply HasDerivAt.congr_deriv
    ((h₁.sub ((Real.hasDerivAt_arctan t).const_mul (1/5))).sub (h₂.const_mul ((4/5)*r)))
  field_simp [hr.ne', show 1+(r*t)^2 ≠ 0 by positivity,
    show 1+t^2 ≠ 0 by positivity, show 1+(t/r)^2 ≠ 0 by positivity]
theorem middle_primitive_chain {L D x : ℝ} (hD : 0 < D) (hx : 0 < x) (hxL : x < L) :
    let r := Real.sqrt (D/(L+D))
    HasDerivAt (fun z => (-2)*middleTailPrimitive r (middleCoord L z))
      (middleCoord L x * (1/(x+D)+(4/5)/(L-x+D))) x := by
  let r := Real.sqrt (D/(L+D))
  let t := middleCoord L x
  have hL := hx.trans hxL
  have hLD := add_pos hL hD
  have hXD := add_pos hx hD
  have hYD := add_pos (sub_pos.2 hxL) hD
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hD hLD)
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos (sub_pos.2 hxL) hx)
  have hr₂ : r^2 = D/(L+D) := Real.sq_sqrt (div_pos hD hLD).le
  have ht₂ : t^2 = (L-x)/x := Real.sq_sqrt (div_pos (sub_pos.2 hxL) hx).le
  have hleft : 1+(r*t)^2 = L*(x+D)/(x*(L+D)) := by
    rw [mul_pow, hr₂, ht₂]
    field_simp [hx.ne',hLD.ne']
    ring
  have hright : 1+(t/r)^2 = L*(L-x+D)/(x*D) := by
    rw [div_pow, hr₂, ht₂]
    field_simp [hx.ne', hD.ne', hLD.ne']
    ring
  have hbase : 1+t^2 = L/x := by
    rw [ht₂]
    field_simp [hx.ne']
    ring
  have hd : 1/(1+(r*t)^2) - (1/5)*(1/(1+t^2)) - (4/5)*(1/(1+(t/r)^2)) =
      t^2*x^2/L*(1/(x+D)+(4/5)/(L-x+D)) := by
    rw [hleft, hbase, hright, ht₂]
    field_simp [hx.ne', hL.ne', hD.ne', hLD.ne', hXD.ne', hYD.ne']
    ring
  apply HasDerivAt.congr_deriv (((middleTailPrimitive_deriv hr t).comp x
    (middleCoord_deriv hx hxL)).const_mul (-2))
  change (-2)*((1/(1+(r*t)^2) - (1/5)*(1/(1+t^2)) - (4/5)*(1/(1+(t/r)^2))) *
    (-(L/(2*t*x^2)))) = t*(1/(x+D)+(4/5)/(L-x+D))
  rw [hd]
  field_simp [ht.ne', hx.ne', hL.ne', hXD.ne', hYD.ne']
theorem middle_reciprocal_integral_eq {L D a b : ℝ} (hD : 0 < D)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < L) :
    (∫ x in a..b, middleCoord L x*(1/(x+D)+(4/5)/(L-x+D))) =
      let r := Real.sqrt (D/(L+D))
      2*(middleTailPrimitive r (middleCoord L a)-middleTailPrimitive r (middleCoord L b)) := by
  let r := Real.sqrt (D/(L+D))
  let f := fun z => (-2)*middleTailPrimitive r (middleCoord L z)
  let g := fun x => middleCoord L x*(1/(x+D)+(4/5)/(L-x+D))
  have d : ∀ x ∈ uIcc a b, HasDerivAt f (g x) x := by
    rw [uIcc_of_le hab]
    exact fun x h => middle_primitive_chain hD (ha.trans_le h.1) (h.2.trans_lt hb)
  have cg : ContinuousOn g (Icc a b) := by
    intro x h
    have hx := ha.trans_le h.1
    have hxL := h.2.trans_lt hb
    have h₁ := (add_pos hx hD).ne'
    have h₂ := (add_pos (sub_pos.2 hxL) hD).ne'
    apply ContinuousAt.continuousWithinAt
    dsimp only [g, middleCoord]
    fun_prop (disch := positivity)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt d (cg.intervalIntegrable_of_Icc hab)
  change (∫ x in a..b, g x) = _
  rw [hh]
  dsimp only [f, r]
  ring
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open MeasureTheory Set
theorem middle_arc_difference_gt {q r u v : ℝ} (hq₀ : 0 < q) (hq : q ≤ 1/5)
    (hr₀ : 0 < r) (hr : r ≤ 1/9) (hu : 0 ≤ u) (hrv : r ≤ v) (hv : v ≤ 2/7)
    (hqu : 49/50 ≤ q*u) (hru : (r*u)^2 ≤ 11/27) :
    23/50 < (2*q/Real.pi)*(middleTailPrimitive r u-middleTailPrimitive r v) := by
  let c := 2*q/Real.pi
  have hc : 0 < c := div_pos (mul_pos (by norm_num) hq₀) Real.pi_pos
  have hc' : c ≤ 2/15 := (div_le_iff₀ Real.pi_pos).2 (by linarith only [hq,Real.pi_gt_three])
  have hv₀ := hr₀.le.trans hrv
  have hy : 0 ≤ r*u := mul_nonneg hr₀.le hu
  have hden : 0 < 3+(r*u)^2 := by positivity
  have hπ : Real.pi ≤ 22/7 := by linarith only [Real.pi_lt_d6]
  have hscale := mul_le_mul hπ (by linarith only [hru] : 3+(r*u)^2 ≤ 3+11/27)
    hden.le (by norm_num)
  have hlead : 6*(49/50)/((22/7)*(3+11/27)) ≤ c*Real.arctan (r*u)/r := calc
    _ ≤ 6*(49/50)/(Real.pi*(3+(r*u)^2)) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos Real.pi_pos hden) hscale
    _ ≤ 6*(q*u)/(Real.pi*(3+(r*u)^2)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqu (by norm_num)) (by positivity)
    _ = c*(3*(r*u)/(3+(r*u)^2))/r := by
      dsimp only [c]
      field_simp [Real.pi_ne_zero, hr₀.ne',hden.ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (arctan_ge_rational hy) hc.le) hr₀.le
  have hav : Real.arctan (r*v) ≤ r*v := by
    have hh := Real.le_tan (Real.arctan_nonneg.2 (mul_nonneg hr₀.le hv₀))
      (Real.arctan_lt_pi_div_two (r*v))
    rwa [Real.tan_arctan] at hh
  have hloss : c*Real.arctan (r*v)/r ≤ 4/105 := calc
    _ ≤ c*(r*v)/r := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hav hc.le) hr₀.le
    _ = c*v := by field_simp [hr₀.ne']
    _ ≤ (2/15)*(2/7) := mul_le_mul hc' hv hv₀ (by norm_num)
    _ = _ := by norm_num
  have hbase : (c*(1/5))*(Real.arctan u-Real.arctan v) ≤ 1/25 := calc
    _ ≤ (c*(1/5))*(Real.pi/2) := mul_le_mul_of_nonneg_left
      (by linarith only [Real.arctan_lt_pi_div_two u, Real.arctan_nonneg.2 hv₀]) (by positivity)
    _ = q/5 := by dsimp only [c]; field_simp [Real.pi_ne_zero]
    _ ≤ _ := by linarith only [hq]
  have hangle : Real.pi/4 ≤ Real.arctan (v/r) := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono.monotone ((le_div_iff₀ hr₀).2 (by simpa using hrv))
  have hright : (c*((4/5)*r))*(Real.arctan (u/r)-Real.arctan (v/r)) ≤ 2/225 := calc
    _ ≤ (c*((4/5)*r))*(Real.pi/4) := mul_le_mul_of_nonneg_left
      (by linarith only [Real.arctan_lt_pi_div_two (u/r),hangle]) (by positivity)
    _ = (2/5)*(q*r) := by dsimp only [c]; field_simp [Real.pi_ne_zero]
    _ ≤ (2/5)*((1/5)*(1/9)) := mul_le_mul_of_nonneg_left (mul_le_mul hq hr hr₀.le (by norm_num))
      (by norm_num)
    _ = _ := by norm_num
  have hid : c*(middleTailPrimitive r u-middleTailPrimitive r v) =
    c*Real.arctan (r*u)/r - c*Real.arctan (r*v)/r -
      (c*(1/5))*(Real.arctan u-Real.arctan v) -
      (c*((4/5)*r))*(Real.arctan (u/r)-Real.arctan (v/r)) := by
    unfold middleTailPrimitive
    ring
  change 23/50 < c*(middleTailPrimitive r u-middleTailPrimitive r v)
  rw [hid]
  linarith only [hlead,hloss,hbase,hright]
theorem large_middle_reciprocal_gt {L A B : ℝ} (hL : 185 ≤ L)
    (hA : 27/5 ≤ A) (hA' : A ≤ 36/5) (hB : 292/25 ≤ B) (hB' : B ≤ 673/50) :
    (23/50 : ℝ) < (Real.sqrt (A/L)/Real.pi) *
      (∫ x in A..L-B, middleCoord L x*(1/(x+53/25)+(4/5)/(L-x+53/25))) := by
  let D : ℝ := 53/25
  let r := Real.sqrt (D/(L+D))
  let q := Real.sqrt (A/L)
  let u := middleCoord L A
  let v := middleCoord L (L-B)
  have hD : 0 < D := by norm_num [D]
  have hL₀ : 0 < L := by linarith only [hL]
  have hA₀ : 0 < A := by linarith only [hA]
  have hB₀ : 0 < B := by linarith only [hB]
  have hab : A ≤ L-B := by linarith only [hL,hA',hB']
  have hLA : 0 < L-A := by linarith only [hL,hA']
  have hLB : 0 < L-B := by linarith only [hL,hB']
  have hLD := add_pos hL₀ hD
  have hq₀ : 0 < q := Real.sqrt_pos.2 (div_pos hA₀ hL₀)
  have hr₀ : 0 < r := Real.sqrt_pos.2 (div_pos hD hLD)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hvv : v = Real.sqrt (B/(L-B)) := by
    dsimp only [v, middleCoord]
    rw [show L-(L-B) = B by ring]
  have hq : q ≤ 1/5 := (Real.sqrt_le_left (by norm_num)).2
    ((div_le_iff₀ hL₀).2 (by linarith only [hL,hA']))
  have hr : r ≤ 1/9 := (Real.sqrt_le_left (by norm_num)).2
    ((div_le_iff₀ hLD).2 (by dsimp only [D]; linarith only [hL]))
  have hv : v ≤ 2/7 := by
    rw [hvv]
    exact (Real.sqrt_le_left (by norm_num)).2 ((div_le_iff₀ hLB).2 (by linarith only [hB',hL]))
  have hrv : r ≤ v := by
    rw [hvv]
    apply Real.sqrt_le_sqrt
    exact (div_le_div_of_nonneg_right (by dsimp [D]; linarith only [hB] : D ≤ B) hLD.le).trans
      (div_le_div_of_nonneg_left hB₀.le hLB (by linarith only [hB₀,hD]))
  have hprod : q*u = Real.sqrt (1-A/L) := by
    dsimp only [q,u,middleCoord]
    rw [← Real.sqrt_mul (div_nonneg hA₀.le hL₀.le)]
    congr 1
    field_simp [hL₀.ne',hA₀.ne']
  have hqu : 49/50 ≤ q*u := by rw [hprod]; linarith only [largeSpan_taper_loss hL hA']
  have hru : (r*u)^2 ≤ 11/27 := by
    rw [mul_pow, show r^2 = D/(L+D) from Real.sq_sqrt (div_pos hD hLD).le,
      show u^2 = (L-A)/A from Real.sq_sqrt (div_pos hLA hA₀).le]
    calc
      _ = (D/A)*((L-A)/(L+D)) := by ring
      _ ≤ (D/A)*1 := mul_le_mul_of_nonneg_left ((div_le_one hLD).2 (by linarith only [hA₀,hD]))
        (div_nonneg hD.le hA₀.le)
      _ ≤ _ := by rw [mul_one]; apply (div_le_iff₀ hA₀).2; dsimp only [D]; linarith only [hA]
  have h := middle_arc_difference_gt hq₀ hq hr₀ hr hu hrv hv hqu hru
  rw [middle_reciprocal_integral_eq hD hA₀ hab (by linarith only [hB₀])]
  change 23/50 < (q/Real.pi)*(2*(middleTailPrimitive r u - middleTailPrimitive r v))
  convert h using 1
  ring
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open MeasureTheory Set
open scoped Real
theorem large_middle_weight_domination {L A x t : ℝ} (hA : 0 < A)
    (hAx : A ≤ x) (hxL : x < L) (ht : 0 ≤ t) :
    largePoleWeight t A * (√(A/L)*middleCoord L x) ≤ largeTaperedWeight L t x := by
  have hx := hA.trans_le hAx
  have hL := hx.trans hxL
  have hAt := add_pos_of_pos_of_nonneg hA ht
  have hxt := add_pos_of_pos_of_nonneg hx ht
  have hsx := Real.sqrt_pos.2 hx
  have hsa := Real.sqrt_pos.2 hA
  have hratio : √(A/L)*middleCoord L x = √(A/x)*√(1-x/L) := by
    unfold middleCoord
    rw [← Real.sqrt_mul (div_nonneg hA.le hL.le),← Real.sqrt_mul (div_nonneg hA.le hx.le)]
    congr 1
    field_simp [hL.ne',hx.ne']
  have hfactor : largePoleWeight t A*√(A/x) ≤ largePoleWeight t x := by
    unfold largePoleWeight
    rw [Real.sqrt_div hA.le]
    calc
      √A/(A+t)*(√A/√x) = A/(√x*(A+t)) := by
        rw [div_mul_div_comm, ← sq, Real.sq_sqrt hA.le, mul_comm (A+t)]
      _ ≤ √x/(x+t) := by
        apply (div_le_div_iff₀ (mul_pos hsx hAt) hxt).2
        rw [← mul_assoc,← sq,Real.sq_sqrt hx.le]
        nlinarith only [mul_nonneg (sub_nonneg.2 hAx) ht]
  rw [hratio,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hfactor (Real.sqrt_nonneg _)
theorem large_middle_weighted_tails_gt {L A B t : ℝ} (hL : 185 ≤ L)
    (hA : 27/5 ≤ A) (hA' : A ≤ 36/5) (hB : 292/25 ≤ B) (hB' : B ≤ 673/50) (ht : 0 ≤ t) :
    23/50 * largePoleWeight t A <
      ∫ x in A..L-B, largeTaperedWeight L t x *
        (1/(π*(x+53/25))+(4/5)/(π*(L-x+53/25))) := by
  let D : ℝ := 53/25
  let q := √(A/L)
  let R := fun x : ℝ => 1/(x+D)+(4/5)/(L-x+D)
  have hD : 0 < D := by norm_num [D]
  have hA₀ : 0 < A := by linarith only [hA]
  have hL₀ : 0 < L := by linarith only [hL]
  have hB₀ : 0 < B := by linarith only [hB]
  have hab : A ≤ L-B := by linarith only [hA',hB',hL]
  have hw : 0 < largePoleWeight t A := div_pos (Real.sqrt_pos.2 hA₀) (add_pos_of_pos_of_nonneg hA₀ ht)
  have hnormalized := large_middle_reciprocal_gt hL hA hA' hB hB'
  have hc₁ : ContinuousOn (fun x => (largePoleWeight t A*(q/π))*(middleCoord L x*R x))
      (Icc A (L-B)) := by
    intro x hx
    have hp := hA₀.trans_le hx.1
    have hq' : 0 < L-x := by linarith only [hx.2,hB₀]
    apply ContinuousAt.continuousWithinAt
    dsimp only [middleCoord,R]
    fun_prop (disch := positivity)
  have hc₂ : ContinuousOn (fun x => largeTaperedWeight L t x *
        (1/(π*(x+D))+(4/5)/(π*(L-x+D)))) (Icc A (L-B)) := by
    intro x hx
    have hp := hA₀.trans_le hx.1
    have hq' : 0 < L-x := by linarith only [hx.2,hB₀]
    apply ContinuousAt.continuousWithinAt
    dsimp only [largeTaperedWeight,largePoleWeight]
    fun_prop (disch := positivity)
  calc
    _ < (largePoleWeight t A*(q/π))*(∫ x in A..L-B, middleCoord L x*R x) := by
      rw [mul_comm (23/50) (largePoleWeight t A),mul_assoc]
      exact mul_lt_mul_of_pos_left hnormalized hw
    _ = ∫ x in A..L-B, (largePoleWeight t A*(q/π))*(middleCoord L x*R x) :=
      (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hab (hc₁.intervalIntegrable_of_Icc hab)
        (hc₂.intervalIntegrable_of_Icc hab)
      intro x hx
      have hx₀ := hA₀.trans_le hx.1
      have hxl : x < L := by linarith only [hx.2,hB₀]
      have hd₁ := add_pos hx₀ hD
      have hd₂ := add_pos (sub_pos.2 hxl) hD
      have hR : 0 ≤ R x/π := by dsimp only [R]; positivity
      have hpoint := mul_le_mul_of_nonneg_right
        (large_middle_weight_domination hA₀ hx.1 hxl ht) hR
      change (largePoleWeight t A*(q/π))*(middleCoord L x*R x) ≤
        largeTaperedWeight L t x*(1/(π*(x+D))+(4/5)/(π*(L-x+D)))
      have hform : 1/(π*(x+D))+(4/5)/(π*(L-x+D)) = R x/π := by
        dsimp only [R]
        field_simp [Real.pi_ne_zero,hd₁.ne',hd₂.ne']
      rw [hform]
      calc
        _ = (largePoleWeight t A*(√(A/L)*middleCoord L x))*(R x/π) := by
          dsimp only [q]
          ring
        _ ≤ _ := hpoint
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
noncomputable def largeMiddleDrop (t x : ℝ) := (x-t)/(Real.sqrt x*(x+t)^2)
def dividedDrop (t x y : ℝ) :=
  t^6 + 4*t^5*(x+y) + t^4*(6*(x^2+y^2)-3*x*y) +
    t^3*(4*(x^3+y^3)-8*(x^2*y+x*y^2)) +
    t^2*(x^4+y^4-7*(x^3*y+x*y^3)-x^2*y^2) +
    t*(2*(x^3*y^2+x^2*y^3)-2*(x^4*y+x*y^4)) +
    x^4*y^2+x^3*y^3+x^2*y^4
theorem dividedDrop_nonneg {t x y : ℝ} (ht : 0 ≤ t) (hxy : x ≤ y)
    (hx : (83/50)*t ≤ x) (hpair : (31/6)*t ≤ x+y) : 0 ≤ dividedDrop t x y := by
  by_cases h : (13/6)*t ≤ x
  · let a := x-(13/6)*t
    let b := y-(13/6)*t
    have ha : 0 ≤ a := sub_nonneg.2 h
    have hb : 0 ≤ b := sub_nonneg.2 (h.trans hxy)
    have ex : x = (13/6)*t+a := by dsimp only [a]; ring
    have ey : y = (13/6)*t+b := by dsimp only [b]; ring
    rw [ex,ey]
    unfold dividedDrop
    ring_nf
    positivity
  · let a := x-(83/50)*t
    let b := y-3*t
    have ha : 0 ≤ a := sub_nonneg.2 hx
    have hb : 0 ≤ b := by dsimp only [b]; linarith only [hpair,lt_of_not_ge h]
    have ex : x = (83/50)*t+a := by dsimp only [a]; ring
    have ey : y = 3*t+b := by dsimp only [b]; ring
    rw [ex,ey]
    unfold dividedDrop
    ring_nf
    positivity
theorem large_middle_drop_order {t A x y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 13/4)
    (hA : 27/5 ≤ A) (hAx : A ≤ x) (hxy : x ≤ y) (hpair : 2*(A+Real.pi) ≤ x+y) :
    largeMiddleDrop t y ≤ largeMiddleDrop t x := by
  have hx₀ : 0 < x := by linarith only [hA,hAx]
  have hy₀ := hx₀.trans_le hxy
  have hx : (83/50)*t ≤ x := by linarith only [hA,hAx,ht']
  have hsum : (31/6)*t ≤ x+y := by linarith only [hA,Real.pi_gt_three,hpair,ht']
  have hxt := add_pos_of_pos_of_nonneg hx₀ ht
  have hyt := add_pos_of_pos_of_nonneg hy₀ ht
  have htx : t ≤ x := by linarith only [ht',hA,hAx]
  have hty := htx.trans hxy
  have hcert := mul_nonneg (sub_nonneg.2 hxy) (dividedDrop_nonneg ht hxy hx hsum)
  have hid : (y-x)*dividedDrop t x y =
      (x-t)^2*y*(y+t)^4 - (y-t)^2*x*(x+t)^4 := by unfold dividedDrop; ring
  rw [hid] at hcert
  unfold largeMiddleDrop
  apply (div_le_div_iff₀ (mul_pos (Real.sqrt_pos.2 hy₀) (sq_pos_of_pos hyt))
    (mul_pos (Real.sqrt_pos.2 hx₀) (sq_pos_of_pos hxt))).2
  apply (sq_le_sq₀ (mul_nonneg (sub_nonneg.2 hty) (by positivity))
    (mul_nonneg (sub_nonneg.2 htx) (by positivity))).1
  simp only [mul_pow,Real.sq_sqrt hx₀.le,Real.sq_sqrt hy₀.le,← pow_mul]
  simpa only [show (2:ℕ)*2 = 4 from rfl,mul_assoc] using (sub_nonneg.1 hcert)
theorem large_middle_drop_nonneg {t x : ℝ} (htx : t ≤ x) :
    0 ≤ largeMiddleDrop t x := div_nonneg (sub_nonneg.2 htx) (by positivity)
theorem large_middle_pole_antitone {t x y : ℝ} (ht : 0 ≤ t) (hx₀ : 0 < x)
    (htx : t ≤ x) (hxy : x ≤ y) :
    Real.sqrt y/(y+t) ≤ Real.sqrt x/(x+t) := by
  have hy₀ := hx₀.trans_le hxy
  have hxt := add_pos_of_pos_of_nonneg hx₀ ht
  have hyt := add_pos_of_pos_of_nonneg hy₀ ht
  have hprod : t*t ≤ x*y := mul_le_mul htx (htx.trans hxy) ht hx₀.le
  apply (div_le_div_iff₀ hyt hxt).2
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hxt.le)
    (mul_nonneg (Real.sqrt_nonneg _) hyt.le)).1
  rw [mul_pow,mul_pow,Real.sq_sqrt hx₀.le,Real.sq_sqrt hy₀.le]
  nlinarith only [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hprod)]
theorem large_middle_taper_charge {y : ℝ} (hy : 292/25 ≤ y) :
    (269/500)/(2*y) ≤ 1/(Real.pi*(y+53/25)) := by
  have hy₀ : 0 < y := by linarith only [hy]
  have hd : 0 < y+53/25 := by linarith only [hy]
  apply (div_le_div_iff₀ (by positivity) (mul_pos Real.pi_pos hd)).2
  have hπ : Real.pi ≤ 22/7 := by linarith only [Real.pi_lt_d6]
  have h := mul_le_mul_of_nonneg_right hπ hd.le
  linarith only [h,hy]
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open scoped Real
noncomputable def middleTaperTerm (L t x : ℝ) := largeTaperedWeight L t x/(2*(L-x))
noncomputable def middleWeightDrop (L t x : ℝ) :=
  largeMiddleDrop t x/2*√(1-x/L)+middleTaperTerm L t x
noncomputable def middleExpense (L t x : ℝ) :=
  (1/5)*largeTaperedWeight L t x*(1/(π*(L-x+53/25)))
theorem large_middle_weight_deriv {L t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x) (hxL : x < L) :
    HasDerivAt (largeTaperedWeight L t) (-(middleWeightDrop L t x)) x := by
  have hL := hx.trans hxL
  have hxt := add_pos_of_pos_of_nonneg hx ht
  have hY := sub_pos.2 hxL
  have hH : 0 < 1-x/L := sub_pos.2 ((div_lt_one hL).2 hxL)
  have hroot := Real.sqrt_pos.2 hx
  have hHroot := Real.sqrt_pos.2 hH
  have dp : HasDerivAt (largePoleWeight t) (-(largeMiddleDrop t x)/2) x := by
    apply HasDerivAt.congr_deriv ((Real.hasDerivAt_sqrt hx.ne').fun_div
      ((hasDerivAt_id' x).add_const t) hxt.ne')
    unfold largeMiddleDrop
    field_simp [hx.ne',hxt.ne',hroot.ne']
    nlinarith only [Real.sq_sqrt hx.le]
  have dr := (((hasDerivAt_id' x).div_const L).const_sub 1).sqrt hH.ne'
  apply HasDerivAt.congr_deriv (dp.mul dr)
  change -(largeMiddleDrop t x)/2*√(1-x/L)+largePoleWeight t x*((-(1/L))/(2*√(1-x/L))) =
    -(largeMiddleDrop t x/2*√(1-x/L)+largePoleWeight t x*√(1-x/L)/(2*(L-x)))
  have hh : L*(√(1-x/L))^2 = L-x := by
    rw [Real.sq_sqrt hH.le]
    field_simp [hL.ne']
  rw [← hh]
  field_simp [hL.ne',hHroot.ne']
  ring
theorem middleTaperTerm_eq {L x : ℝ} (hx : 0 < x) (hxL : x < L) (t : ℝ) :
    middleTaperTerm L t x = largePoleWeight t x/(2*√L*√(L-x)) := by
  have hL := hx.trans hxL
  have hY := sub_pos.2 hxL
  have hs := Real.sqrt_pos.2 hY
  have hl := Real.sqrt_pos.2 hL
  have h : 1-x/L = (L-x)/L := by field_simp [hL.ne']
  unfold middleTaperTerm largeTaperedWeight
  rw [h, Real.sqrt_div hY.le]
  calc
    _ = largePoleWeight t x*(√(L-x)/√L)/(2*(√(L-x))^2) := by rw [Real.sq_sqrt hY.le]
    _ = _ := by field_simp [hs.ne',hl.ne']
theorem taper_ratio {L t x y : ℝ} (ht : 0 ≤ t) (hx₀ : 0 < x) (htx : t ≤ x)
    (hxy : x ≤ y) (hB : 292/25 ≤ L-y) (hstep : y-x ≤ 2*π) :
    (4/5)*middleTaperTerm L t y ≤ middleTaperTerm L t x := by
  have hY : 0 < L-y := by linarith only [hB]
  have hyL := sub_pos.1 hY
  have hxL := hxy.trans_lt hyL
  have hX := sub_pos.2 hxL
  have hL := hx₀.trans hxL
  have sy := Real.sqrt_pos.2 hY
  have sx := Real.sqrt_pos.2 hX
  have sl := Real.sqrt_pos.2 hL
  have hratio : (4/5)*√(L-x) ≤ √(L-y) := by
    apply (sq_le_sq₀ (by positivity) sy.le).1
    rw [mul_pow,Real.sq_sqrt hX.le,Real.sq_sqrt hY.le]
    linarith only [hB,hstep,Real.pi_lt_d6]
  have hp : largePoleWeight t y ≤ largePoleWeight t x := large_middle_pole_antitone ht hx₀ htx hxy
  have hpy : 0 ≤ largePoleWeight t y :=
    div_nonneg (Real.sqrt_nonneg _) (add_nonneg (hx₀.le.trans hxy) ht)
  rw [middleTaperTerm_eq (hx₀.trans_le hxy) hyL t,middleTaperTerm_eq hx₀ hxL t,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ = (2*√L)*(largePoleWeight t y*((4/5)*√(L-x))) := by ring
    _ ≤ (2*√L)*(largePoleWeight t x*√(L-y)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hp hratio (by positivity) (hpy.trans hp)) (by positivity)
    _ = _ := by ring
theorem large_middle_paired_charge {L t A x y p : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 13/4)
    (hA : 27/5 ≤ A) (hAx : A ≤ x) (hxy : x ≤ y) (hpair : 2*(A+π) ≤ x+y)
    (hB : 292/25 ≤ L-y) (hstep : y-x ≤ 2*π)
    (hp : -(269/500) ≤ p) (hp' : p ≤ 0) :
    p*middleWeightDrop L t x + (-p)*middleWeightDrop L t y ≤
      middleExpense L t x + middleExpense L t y := by
  have hx₀ : 0 < x := by linarith only [hA,hAx]
  have hy₀ := hx₀.trans_le hxy
  have hY : 0 < L-y := by linarith only [hB]
  have hX : 0 < L-x := by linarith only [hB,hxy]
  have hL : 0 < L := by linarith only [hy₀,hY]
  have htx : t ≤ x := by linarith only [hAx,hA,ht']
  have hdrop := large_middle_drop_order ht ht' hA hAx hxy hpair
  have hH : √(1-y/L) ≤ √(1-x/L) := Real.sqrt_le_sqrt
    (sub_le_sub_left (div_le_div_of_nonneg_right hxy hL.le) 1)
  have hd := mul_le_mul (div_le_div_of_nonneg_right hdrop (by norm_num : (0:ℝ) ≤ 2)) hH
    (Real.sqrt_nonneg _) (div_nonneg (large_middle_drop_nonneg htx) (by norm_num))
  have hf := taper_ratio ht hx₀ htx hxy hB hstep
  have hty : 0 ≤ largeTaperedWeight L t y := by unfold largeTaperedWeight largePoleWeight; positivity
  have htxw : 0 ≤ largeTaperedWeight L t x := by unfold largeTaperedWeight largePoleWeight; positivity
  have hfy : 0 ≤ middleTaperTerm L t y := div_nonneg hty (by positivity)
  have hex : 0 ≤ middleExpense L t x := by unfold middleExpense; positivity
  have hpaid : ((269/500)/5)*middleTaperTerm L t y ≤ middleExpense L t y := by
    have h := mul_le_mul_of_nonneg_left (large_middle_taper_charge hB)
      (show 0 ≤ (1/5)*largeTaperedWeight L t y by positivity)
    calc
      _ = ((1/5)*largeTaperedWeight L t y)*((269/500)/(2*(L-y))) := by
        unfold middleTaperTerm
        ring
      _ ≤ _ := h
  calc
    _ ≤ ((-p)/5)*middleTaperTerm L t y := by
      unfold middleWeightDrop
      nlinarith only [mul_nonneg (neg_nonneg.2 hp') (sub_nonneg.2 hd),
        mul_nonneg (neg_nonneg.2 hp') (sub_nonneg.2 hf)]
    _ ≤ ((269/500)/5)*middleTaperTerm L t y :=
      mul_le_mul_of_nonneg_right (by linarith only [hp]) hfy
    _ ≤ _ := hpaid.trans (le_add_of_nonneg_left hex)
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open MeasureTheory Set ReferenceResidual
open scoped Real
theorem middle_fold_nonpos (C : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc C (C+2*π)))
    (hpair : ∀ z ∈ Icc 0 π, f (C+z)+f (C+2*π-z) ≤ 0) :
    (∫ z in C..C+2*π, f z) ≤ 0 := by
  have hleft : ContinuousOn (fun z => f (C+z)) (Icc 0 π) :=
    hf.comp (by fun_prop) (fun z hz => ⟨by linarith only [hz.1], by linarith only [hz.2,Real.pi_pos]⟩)
  have hright : ContinuousOn (fun z => f (C+2*π-z)) (Icc 0 π) :=
    hf.comp (by fun_prop) (fun z hz => ⟨by linarith only [hz.2,Real.pi_pos],by linarith only [hz.1]⟩)
  have hli := hleft.intervalIntegrable_of_Icc (μ := volume) Real.pi_pos.le
  have hri := hright.intervalIntegrable_of_Icc (μ := volume) Real.pi_pos.le
  have h := intervalIntegral.integral_mono_on Real.pi_pos.le (hli.add hri)
    (intervalIntegrable_const (b := π) (a := (0:ℝ)) (c := (0:ℝ))) hpair
  change (∫ z in (0:ℝ)..π, f (C+z)+f (C+2*π-z)) ≤ (∫ _ in (0:ℝ)..π, (0:ℝ)) at h
  rw [intervalIntegral.integral_add hli hri,intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_comp_sub_left, add_zero, sub_zero,
    show C+2*π-π = C+π by ring] at h
  have h₁ := (hf.mono (Icc_subset_Icc_right (by linarith only [Real.pi_pos] : C+π ≤ C+2*π))
    ).intervalIntegrable_of_Icc (μ := volume) (by linarith only [Real.pi_pos])
  have h₂ := (hf.mono (Icc_subset_Icc_left (by linarith only [Real.pi_pos] : C ≤ C+π))
    ).intervalIntegrable_of_Icc (μ := volume) (by linarith only [Real.pi_pos])
  simpa only [intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    intervalIntegral.integral_zero] using h
theorem middle_drop_cont {L t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x) (hxL : x < L) :
    ContinuousAt (middleWeightDrop L t) x := by
  have hL := hx.trans hxL
  have hY := sub_pos.2 hxL
  have hr := Real.sqrt_pos.2 hx
  unfold middleWeightDrop middleTaperTerm largeTaperedWeight largePoleWeight largeMiddleDrop
  fun_prop (disch := positivity)
theorem middle_expense_cont {L t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x) (hxL : x < L) :
    ContinuousAt (middleExpense L t) x := by
  have hL := hx.trans hxL
  have hY := sub_pos.2 hxL
  unfold middleExpense largeTaperedWeight largePoleWeight
  fun_prop (disch := positivity)
theorem large_middle_one_period {j : ℕ} (hj : 1 ≤ j) {L α t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 13/4) (hA : 27/5 ≤ 2*π-α)
    (hB : 292/25 ≤ L-(((j:ℝ)+1)*(2*π)-α)) :
    let C := (j:ℝ)*(2*π)
    (∫ z in C..C+2*π, periodicLoad z*largeTaperedWeight L t (z-α)) ≤
      ∫ z in C..C+2*π, middleExpense L t (z-α) := by
  let C := (j:ℝ)*(2*π)
  let A := 2*π-α
  let W := fun z => largeTaperedWeight L t (z-α)
  let D := fun z => middleWeightDrop L t (z-α)
  let E := fun z => middleExpense L t (z-α)
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hTC : 2*π ≤ C := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hj' Real.two_pi_pos.le
  have he : ((j:ℝ)+1)*(2*π) = C+2*π := by dsimp only [C];ring
  rw [he] at hB
  have hCm : C ≤ C+2*π := by linarith only [Real.two_pi_pos]
  have hx (z : ℝ) (hz : z ∈ Icc C (C+2*π)) : 0 < z-α ∧ z-α < L :=
    ⟨by linarith only [hTC,hz.1,hA],by linarith only [hB,hz.2]⟩
  have dw {z : ℝ} (hz : z ∈ Icc C (C+2*π)) : HasDerivAt W (-D z) z := by
    have h := (large_middle_weight_deriv ht (hx z hz).1 (hx z hz).2).comp z
      ((hasDerivAt_id' z).sub_const α)
    simpa only [W,D,Function.comp_def,mul_one] using h
  have cp : Continuous referencePrimitive := continuous_iff_continuousAt.2
    (fun z => (hasDerivAt_referencePrimitive z).continuousAt)
  have cW : ContinuousOn W (Icc C (C+2*π)) := fun z hz => (dw hz).continuousAt.continuousWithinAt
  have cD : ContinuousOn D (Icc C (C+2*π)) := by
    intro z hz
    exact ((middle_drop_cont ht (hx z hz).1 (hx z hz).2).comp (f := fun z => z-α)
      ((hasDerivAt_id' z).sub_const α).continuousAt).continuousWithinAt
  have cE : ContinuousOn E (Icc C (C+2*π)) := by
    intro z hz
    exact ((middle_expense_cont ht (hx z hz).1 (hx z hz).2).comp (f := fun z => z-α)
      ((hasDerivAt_id' z).sub_const α).continuousAt).continuousWithinAt
  have iload : IntervalIntegrable (fun z => periodicLoad z*W z) volume C (C+2*π) :=
    (continuous_periodicLoad.continuousOn.mul cW).intervalIntegrable_of_Icc hCm
  have iprim : IntervalIntegrable (fun z => referencePrimitive z*D z) volume C (C+2*π) :=
    (cp.continuousOn.mul cD).intervalIntegrable_of_Icc hCm
  have ie := cE.intervalIntegrable_of_Icc (μ := volume) hCm
  have dproduct : ∀ z ∈ uIcc C (C+2*π), HasDerivAt (fun z => referencePrimitive z*W z)
      (periodicLoad z*W z-referencePrimitive z*D z) z := by
    rw [uIcc_of_le hCm]
    intro z hz
    simpa only [mul_neg,← sub_eq_add_neg] using (hasDerivAt_referencePrimitive z).fun_mul (dw hz)
  have hzero₁ : referencePrimitive C = 0 := referencePrimitive_nat_mul_period j
  have hzero₂ : referencePrimitive (C+2*π) = 0 := (referencePrimitive_periodic C).trans hzero₁
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt dproduct (iload.sub iprim)
  rw [intervalIntegral.integral_sub iload iprim,hzero₁,hzero₂,zero_mul,zero_mul,sub_zero] at hf
  have hfold := middle_fold_nonpos C (f := fun z => referencePrimitive z*D z-E z)
    ((cp.continuousOn.mul cD).sub cE) (by
      intro z hz
      have hl : referencePrimitive (C+z) = referencePrimitive z := by
        rw [add_comm]; exact referencePrimitive_periodic.nat_mul j z
      have hr : referencePrimitive (C+2*π-z) = -referencePrimitive z := by
        rw [show C+2*π-z = -z+C+2*π by ring,referencePrimitive_periodic,
          referencePrimitive_periodic.nat_mul j,referencePrimitive_odd]
      have hbound : -(269/500) ≤ referencePrimitive z := by
        linarith only [(abs_lt.1 (ReferenceMiddle.referencePrimitive_bound z)).1]
      have hp := referencePrimitive_nonpos_of_mem_halfPeriod hz
      have q := large_middle_paired_charge (L := L) (x := C+z-α) (y := C+2*π-z-α)
        ht ht' hA (by linarith only [hTC,hz.1]) (by linarith only [hz.2])
        (by linarith only [hTC]) (by linarith only [hB,hz.1]) (by linarith only [hz.1])
        hbound hp
      dsimp only [D,E]
      rw [hl,hr]
      linarith only [q])
  rw [intervalIntegral.integral_sub iprim ie] at hfold
  change (∫ z in C..C+2*π, periodicLoad z*W z) ≤ ∫ z in C..C+2*π, E z
  linarith only [hf,hfold]
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open MeasureTheory Set ReferenceProfile ReferenceNear ReferenceResidual ReferenceTail
open scoped Real
theorem large_middle_one_period_load {m j : ℕ} {α β t : ℝ} (hj : 1 ≤ j)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000) (ht : 0 ≤ t) (ht' : t ≤ 13/4)
    (hB : 292/25 ≤ spanLength m α β-(((j:ℝ)+1)*(2*π)-α)) :
    let L := spanLength m α β
    let C := (j:ℝ)*(2*π)
    (∫ z in C..C+2*π, spanLoad m z*largeTaperedWeight L t (z-α)) ≤
      -(∫ z in C..C+2*π, largeTaperedWeight L t (z-α) *
        (1/(π*((z-α)+53/25))+(4/5)/(π*(L-(z-α)+53/25)))) := by
  let L := spanLength m α β
  let C := (j:ℝ)*(2*π)
  let W := fun z => largeTaperedWeight L t (z-α)
  let E := fun z => middleExpense L t (z-α)
  let S := fun z => W z*(1/(π*((z-α)+53/25))+(4/5)/(π*(L-(z-α)+53/25)))
  have hA : 27/5 ≤ 2*π-α := by linarith only [(abs_le.1 hα).2,Real.pi_gt_d6]
  have hperiod := large_middle_one_period hj ht ht' hA hB
  have hB' : 292/25 ≤ L-(C+2*π-α) := by
    simpa only [add_mul,one_mul,L,C] using hB
  have hTC : 2*π ≤ C := by
    have h : (1:ℝ) ≤ j := by exact_mod_cast hj
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h Real.two_pi_pos.le
  have hCm : C ≤ C+2*π := by linarith only [Real.two_pi_pos]
  have hopp (z : ℝ) : β+(L-(z-α)) = opposite m z := by dsimp only [L,spanLength,opposite]; ring
  have hdom (z : ℝ) (hz : z ∈ Icc C (C+2*π)) :
      0 < z-α ∧ 0 < L-(z-α) ∧ -contactRadius ≤ z ∧ -contactRadius ≤ opposite m z := by
    refine ⟨by linarith only [hA,hTC,hz.1],by linarith only [hB',hz.2],
      by linarith only [hTC,hz.1,Real.pi_pos,contactRadius_pos],?_⟩
    rw [← hopp z]
    linarith only [hB',hz.2,(abs_le.1 hβ).1,contactRadius_pos]
  have hL₀ : 0 < L := by
    obtain ⟨hx,hy,_⟩ := hdom C ⟨le_rfl,hCm⟩
    linarith only [hx,hy]
  have cW : ContinuousOn W (Icc C (C+2*π)) := by
    intro z hz
    have h := hdom z hz
    have dw := large_middle_weight_deriv ht h.1 (sub_pos.1 h.2.1)
    exact (dw.continuousAt.comp (f := fun z => z-α)
      ((hasDerivAt_id' z).sub_const α).continuousAt).continuousWithinAt
  have cS : ContinuousOn S (Icc C (C+2*π)) := by
    apply cW.mul
    intro z hz
    obtain ⟨hx,hy,_⟩ := hdom z hz
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have cE : ContinuousOn E (Icc C (C+2*π)) := by
    change ContinuousOn (fun z => (1/5)*W z*(1/(π*(L-(z-α)+53/25)))) _
    apply (continuousOn_const.mul cW).mul
    intro z hz
    obtain ⟨_,hy,_⟩ := hdom z hz
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have cLoad := (continuousOn_spanLoad_active m).mono
    (fun z (hz : z ∈ Icc C (C+2*π)) => (hdom z hz).2.2)
  have ia : IntervalIntegrable (fun z => spanLoad m z*W z) volume C (C+2*π) :=
    (cLoad.mul cW).intervalIntegrable_of_Icc hCm
  have isaved := cS.intervalIntegrable_of_Icc (μ := volume) hCm
  have ip : IntervalIntegrable (fun z => periodicLoad z*W z) volume C (C+2*π) :=
    (continuous_periodicLoad.continuousOn.mul cW).intervalIntegrable_of_Icc hCm
  have ie := cE.intervalIntegrable_of_Icc (μ := volume) hCm
  have htotal := intervalIntegral.integral_mono_on hCm (ia.add isaved) (ip.sub ie) (by
    intro z hz
    obtain ⟨hx,hy,hz₀,hopp₀⟩ := hdom z hz
    have hpoint : α+(z-α) = z := by ring
    have hleft := missing_ray_lower_at_offset (a := α) (x := z-α) (abs_le.1 hα).2 hx.le
      (by rwa [hpoint])
    have hright := missing_ray_lower_at_offset (a := β) (x := L-(z-α))
      (abs_le.1 hβ).2 hy.le (by rwa [hopp z])
    rw [hpoint] at hleft
    rw [hopp z] at hright
    have hw : 0 ≤ W z := by dsimp only [W,largeTaperedWeight,largePoleWeight]; positivity
    have h₁ := mul_le_mul_of_nonneg_right hleft hw
    have h₂ := mul_le_mul_of_nonneg_right hright hw
    change spanLoad m z*W z+S z ≤ periodicLoad z*W z-E z
    rw [spanLoad_eq_periodic_sub_tails hz₀ hopp₀]
    change (periodicLoad z-missingRay z-missingRay (opposite m z))*W z+
      W z*(1/(π*((z-α)+53/25))+(4/5)/(π*(L-(z-α)+53/25))) ≤
      periodicLoad z*W z-(1/5)*W z*(1/(π*(L-(z-α)+53/25)))
    apply sub_nonneg.1
    calc
      0 ≤ (missingRay z*W z - (1/(π*((z-α)+53/25)))*W z) +
          (missingRay (opposite m z)*W z - (1/(π*(L-(z-α)+53/25)))*W z) :=
        add_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂)
      _ = _ := by ring)
  change (∫ z in C..C+2*π, spanLoad m z*W z+S z) ≤
    (∫ z in C..C+2*π, periodicLoad z*W z-E z) at htotal
  rw [intervalIntegral.integral_add ia isaved, intervalIntegral.integral_sub ip ie] at htotal
  change (∫ z in C..C+2*π, periodicLoad z*W z) ≤ ∫ z in C..C+2*π, E z at hperiod
  change (∫ z in C..C+2*π, spanLoad m z*W z) ≤ -(∫ z in C..C+2*π, S z)
  linarith only [htotal,hperiod]
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open MeasureTheory Set ReferenceProfile ReferenceNear ReferenceResidual
open scoped Real
theorem large_middle_period_part_lt {m : ℕ} {α β t : ℝ} (hm : 30 ≤ m)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000) (ht : 0 ≤ t) (ht' : t ≤ 13/4) :
    largePeriodPart m α β t (2*π) (opposite m (4*π)) <
      largePoleWeight t (2*π-α)*(-(23/50)) := by
  let L := spanLength m α β
  let A := 2*π-α
  let B := 4*π-β
  let C := fun j : ℕ => (j:ℝ)*(2*π)
  let f := fun z => spanLoad m z*largeTaperedWeight L t (z-α)
  let R := fun x : ℝ => largeTaperedWeight L t x *
    (1/(π*(x+53/25))+(4/5)/(π*(L-x+53/25)))
  let g := fun z : ℝ => R (z-α)
  have hmπ : (30:ℝ)*π ≤ (m:ℝ)*π :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) Real.pi_pos.le
  have hL : 185 ≤ L := by
    dsimp only [L,spanLength]
    linarith only [hmπ,(abs_le.1 hα).2,(abs_le.1 hβ).2,Real.pi_gt_d6]
  have hA : 27/5 ≤ A := by dsimp only [A]; linarith only [(abs_le.1 hα).2,Real.pi_gt_d6]
  have hA' : A ≤ 36/5 := by dsimp only [A]; linarith only [(abs_le.1 hα).1,Real.pi_lt_d6]
  have hB : 292/25 ≤ B := by dsimp only [B]; linarith only [(abs_le.1 hβ).2,Real.pi_gt_d6]
  have hB' : B ≤ 673/50 := by dsimp only [B]; linarith only [(abs_le.1 hβ).1,Real.pi_lt_d6]
  have hL₀ : L ≠ 0 := ne_of_gt (by linarith only [hL])
  have hmono : Monotone C := fun j k hjk =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) Real.two_pi_pos.le
  have hstep (j : ℕ) : C (j+1) = C j+2*π := by dsimp only [C]; push_cast; ring
  have hstart : C 1 = 2*π := by simp [C]
  have hlast : C (m-2) = opposite m (4*π) := by
    dsimp only [C,opposite]
    rw [Nat.cast_sub (by omega : 2 ≤ m)]
    push_cast
    ring
  have hend : C (m-2)-α = L-B := by rw [hlast]; dsimp only [opposite,L,spanLength,B]; ring
  have hpos {z : ℝ} (hz : z ∈ Icc (C 1) (C (m-2))) :
      0 < z-α ∧ 0 < L-(z-α) := by
    have hz₀ := hz.1
    have hz₁ := hz.2
    rw [hstart] at hz₀
    constructor
    · dsimp only [A] at hA
      linarith only [hA,hz₀]
    · linarith only [hB,hend,hz₁]
  have hw {z : ℝ} (hz : z ∈ Icc (C 1) (C (m-2))) :
      ContinuousAt (fun v : ℝ => largeTaperedWeight L t (v-α)) z := by
    have hn : z-α+t ≠ 0 := (add_pos_of_pos_of_nonneg (hpos hz).1 ht).ne'
    unfold largeTaperedWeight largePoleWeight
    fun_prop (disch := assumption)
  have hf : ContinuousOn f (Icc (C 1) (C (m-2))) := by
    apply ContinuousOn.mul
    · apply (continuousOn_spanLoad_active m).mono
      intro z hz
      have hz₀ := hz.1
      have hz₁ := hz.2
      rw [hstart] at hz₀
      rw [hlast] at hz₁
      unfold opposite at hz₁ ⊢
      exact ⟨by linarith only [hz₀,Real.pi_pos,contactRadius_pos],
        by linarith only [hz₁,Real.pi_pos,contactRadius_pos]⟩
    · exact fun z hz => (hw hz).continuousWithinAt
  have hg : ContinuousOn g (Icc (C 1) (C (m-2))) := by
    intro z hz
    have hx := (hpos hz).1
    have hy := (hpos hz).2
    have hd₁ : π*((z-α)+53/25) ≠ 0 := (mul_pos Real.pi_pos (by linarith only [hx])).ne'
    have hd₂ : π*(L-(z-α)+53/25) ≠ 0 := (mul_pos Real.pi_pos (by linarith only [hy])).ne'
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun v : ℝ => largeTaperedWeight L t (v-α) * _) z
    apply (hw hz).mul
    fun_prop (disch := assumption)
  have localInt {v : ℝ → ℝ} (hv : ContinuousOn v (Icc (C 1) (C (m-2)))) (j : ℕ)
      (hj : j ∈ Ico 1 (m-2)) : IntervalIntegrable v volume (C j) (C (j+1)) :=
    (hv.mono (Icc_subset_Icc (hmono hj.1) (hmono (Nat.succ_le_of_lt hj.2)))).intervalIntegrable_of_Icc
      (hmono (Nat.le_succ j))
  have hperiod (j : ℕ) (hj : j ∈ Finset.Ico 1 (m-2)) :
      (∫ z in C j..C (j+1), f z) ≤ -(∫ z in C j..C (j+1), g z) := by
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.1 hj
    have hl := hmono (Nat.succ_le_of_lt hj₂)
    have hleft : 292/25 ≤ L-(((j:ℝ)+1)*(2*π)-α) := by
      have he : ((j:ℝ)+1)*(2*π) = C (j+1) := by simp [C]
      rw [he]
      linarith only [hB,hend,hl]
    rw [hstep]
    exact large_middle_one_period_load hj₁ hα hβ ht ht' hleft
  have hindex : 1 ≤ m-2 := by omega
  have hfs := intervalIntegral.sum_integral_adjacent_intervals_Ico hindex (localInt hf)
  have hgs := intervalIntegral.sum_integral_adjacent_intervals_Ico hindex (localInt hg)
  have hsum := Finset.sum_le_sum hperiod
  rw [hfs, Finset.sum_neg_distrib, hgs, hstart, hlast] at hsum
  have hgShift : (∫ z in 2*π..opposite m (4*π), g z) = ∫ x in A..L-B, R x := by
    change (∫ z in 2*π..opposite m (4*π), R (z-α)) = _
    rw [intervalIntegral.integral_comp_sub_right]
    rw [hlast] at hend
    rw [hend]
  rw [hgShift] at hsum
  have hstrict := large_middle_weighted_tails_gt hL hA hA' hB hB' ht
  change (∫ z in 2*π..opposite m (4*π), f z) < largePoleWeight t A * (-(23/50))
  change 23/50 * largePoleWeight t A < ∫ x in A..L-B, R x at hstrict
  linarith only [hsum,hstrict]
end Krzyz.HandEstimates
namespace Krzyz.HandEstimates
open HandAddendum ReferenceNear
theorem large_span_handMoment_negative {m : ℕ} {α β s : ℝ} (hm : 30 ≤ m)
    (hα : |α| ≤ 881/1000) (hβ : |β| ≤ 881/1000) (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    handMoment m α β (-s) < 0 := by
  let L := spanLength m α β
  let t := poleFromSlope L s
  by_cases hcase : s = 0 ∨ 13/4 ≤ t
  · exact large_direct_handMoment_neg hm hα hβ hs hcase
  have hs' : 0 < s := lt_of_le_of_ne hs (fun he => hcase (Or.inl he.symm))
  have ht' : t ≤ 13/4 := (lt_of_not_ge (fun h => hcase (Or.inr h))).le
  have hlen : L = Krzyz.OuterPair.gapSpan (2*Real.pi) α β m := by
    dsimp only [L,spanLength,Krzyz.OuterPair.gapSpan]
    ring
  have hL : 185 ≤ L := by rw [hlen]; exact span_ge_185 hm hα hβ
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (by linarith only [hL]) (sub_nonneg.2 hs₁))
    (mul_nonneg (by norm_num) hs)
  have hpole : 2*s*t = L*(1-s) := by
    dsimp only [t,poleFromSlope]
    field_simp [hs'.ne']
  exact handMoment_neg_of_first_middle_bounds hm hα hβ hs' hs₁ ht hpole firstPeriodMass_bounds.1.le
    (large_first_period_bound (by omega) hα hL ht ht')
    (large_middle_period_part_lt hm hα hβ ht ht').le
end Krzyz.HandEstimates

end
end
end
end
end Source_KrzyzLargeSpanEstimates
