import StripCutWordBandSum
/-! The band comparisons hold before division, for a general complex word matrix. The forward estimate uses the first and second moments as error controls. -/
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

def mixPower (a b : ℕ) (x y : ℝ) := x^a * y^b

lemma upper (P : Mat H.J) (m n s : ℕ) (p : 0 ≤ η) (q : η ≤ 1) :
    total H P m n s (mixPower 2 1) - total H P m n s (mixPower 0 3) ≤
      total H P m n s (inside η) + η*total H P m n s (mixPower 3 0) +
      2*η*total H P m n s (mixPower 2 1) := by
  simp only [total,mixPower,pow_zero,pow_one,one_mul,mul_one,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := capture (power_nn (s := s) i) (power_nn (s := s) j) p q
  linarith only [mul_le_mul_of_nonneg_left h (weight_nonneg (m := m) (n := n) P i j)]

lemma lower (P : Mat H.J) (m n s : ℕ) (p : 0 ≤ η) :
    η^2 * total H P m n s (inside η) ≤
      total H P m n s (mixPower 2 1) + total H P m n s (mixPower 0 3) -
      2*total H P m n s (mixPower 1 2) := by
  simp only [total,mixPower,pow_zero,pow_one,one_mul,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := force (power_nn (s := s) i) (power_nn (s := s) j) p
  linarith only [mul_le_mul_of_nonneg_left h (weight_nonneg (m := m) (n := n) P i j)]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
