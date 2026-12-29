import StripCutWordBandSquare
/-! Three finite differences with identical transfer spectrum and normalization. -/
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

def speed (s : ℕ) (F : ℕ → ℝ) := s*(F (2*s-1)-F (2*s))
def energy (s : ℕ) (F : ℕ → ℝ) :=
  (s:ℝ)^2*(F (2*s-2)+F (2*s)-2*F (2*s-1))

structure Comparison (s : ℕ) (F : ℕ → ℝ) : Prop where
  ahead : F (2*s-1)-F (3*s-1) ≤ speed s F
  behind : speed s F ≤ F (s-1)-F (2*s-1)
  smooth : energy s F ≤ F (s-1)+F (3*s-1)-2*F (2*s-1)

theorem edge_compare (P : Mat H.J) (m : ℕ) (r : 0 < s) :
    Comparison s (edgeSum H P m s) := by
  constructor
  · simp only [speed,edgeSum,total,← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [← mul_sub,← mul_sub,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (middle_point (power_nn _) (power_nn _) r).1 (weight_nonneg _ _ _)
  · simp only [speed,edgeSum,total,← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [← mul_sub,← mul_sub,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (middle_point (power_nn _) (power_nn _) r).2 (weight_nonneg _ _ _)
  · simp only [energy,edgeSum,total,← sum_sub_distrib,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have v := square_point (power_nn (s:=1) i) (power_nn (s:=1) j) r
    linarith only [mul_le_mul_of_nonneg_left v (weight_nonneg (m:=m) (n:=0) P i j)]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
