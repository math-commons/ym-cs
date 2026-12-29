import StripCutWordBandDiagnosis
/-! The signed logarithmic first moment at positive separation lies between two adjacent differences. Both zero eigenvalue endpoints are included. -/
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

def slope (a b : ℝ) := a^2 * b * log (a/b)

lemma slope_upper (x : 0 ≤ a) (y : 0 ≤ b) : slope a b ≤ a^3 - a^2*b := by
  rcases x.eq_or_lt with h|p
  · simp [← h,slope]
  rcases y.eq_or_lt with h|q
  · simp only [← h,slope,mul_zero,zero_mul,sub_zero]
    positivity
  have u := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos p q))
    (mul_nonneg (sq_nonneg a) y)
  refine u.trans_eq ?_
  field_simp

lemma slope_lower (x : 0 ≤ a) (y : 0 ≤ b) : a^2*b - a*b^2 ≤ slope a b := by
  rcases x.eq_or_lt with h|p
  · simp [← h,slope]
  rcases y.eq_or_lt with h|q
  · simp [← h,slope]
  have u := Real.log_le_sub_one_of_pos (div_pos q p)
  rw [Real.log_div q.ne' p.ne'] at u
  have d : 1-b/a ≤ log (a/b) := by
    rw [Real.log_div p.ne' q.ne']
    linarith only [u]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left d (mul_nonneg (sq_nonneg a) y))
  apply le_of_eq
  field_simp

def drift (H : Panel) (P : Mat H.J) (d m n s : ℕ) :=
  total H P m n s slope / den H d m n s

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
