import StripCutWordBandCommutator
/-! A one-step derivative at the second physical reading is squeezed between two observed unit drops at every degree. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}

lemma middle_ratio {q : ℝ} (p : 0 ≤ q) (s : ℕ) :
    q^s*(1-q^s) ≤ s*q^s*(1-q) ∧ s*q^s*(1-q) ≤ 1-q^s := by
  constructor
  · have h := one_add_mul_le_pow (show -2 ≤ q-1 by linarith) s
    rw [add_sub_cancel] at h
    linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg p s)]
  rcases p.eq_or_lt with e|e
  · cases s <;> simp [← e]
  have y : 1-q ≤ q⁻¹-1 := by
    rw [le_sub_iff_add_le,← one_div,le_div_iff₀ e]
    nlinarith only [sq_nonneg (1-q)]
  have h := one_add_mul_le_pow (show -2 ≤ q⁻¹-1 by
    linarith only [inv_pos.mpr e]) s
  rw [add_sub_cancel,inv_pow,← one_div (q^s),le_div_iff₀ (pow_pos e _)] at h
  linarith only [h,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg s)) (pow_nonneg p s)]

lemma middle_point (p : 0 ≤ a) (y : 0 ≤ b) (r : 0 < s) :
    oneEdge s (2*s-1) a b - oneEdge s (3*s-1) a b ≤
      s*(oneEdge s (2*s-1) a b - oneEdge s (2*s) a b) ∧
    s*(oneEdge s (2*s-1) a b - oneEdge s (2*s) a b) ≤
      oneEdge s (s-1) a b - oneEdge s (2*s-1) a b := by
  rcases p.eq_or_lt with j|z
  · simp [← j,oneEdge,show 4*s-1-(s-1) ≠ 0 by omega,show 4*s-1-2*s ≠ 0 by omega,
      show 4*s-1-(2*s-1) ≠ 0 by omega,show 4*s-1-(3*s-1) ≠ 0 by omega]
  simp only [edge_ratio z (t:=s-1) (s:=s) (by omega),edge_ratio z (t:=2*s) (s:=s) (by omega),
    edge_ratio z (t:=2*s-1) (s:=s) (by omega),edge_ratio z (t:=3*s-1) (s:=s) (by omega)]
  let q := b/a
  have h := middle_ratio (div_nonneg y p) s
  have w : 0 ≤ a^(4*s-1)*q^(s-1) := by unfold q; positivity
  rw [show 3*s-1=s-1+s+s by omega,show 2*s-1=s-1+s by omega,
    show (b/a)^(2*s) = (b/a)^(s-1+s)*(b/a) by rw [← pow_succ]; congr 1; omega]
  simp only [pow_add]
  unfold q at w
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.1 w]
  · linarith only [mul_le_mul_of_nonneg_left h.2 w]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
