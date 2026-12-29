import StripCutWordBandFirstIff
/-! The total reverse part of the signed logarithmic moment is at most the reciprocal of the number of available unit intervals. The bound includes all degrees and matrix dimensions. -/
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
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u : Word A B d} {P : WilsonSlice.Mat H.J}

def backward (a b : ℝ) := max 0 (-slope a b)

lemma reverse_point (x : 0 ≤ a) (y : 0 ≤ b) (r : ℕ) :
    (r:ℝ) * (a^r * backward a b) ≤ b^r * (a^2*b) := by
  rcases x.eq_or_lt with h|p
  · simp [← h,backward,slope]
  rcases y.eq_or_lt with h|q
  · simp [← h,backward,slope]
  by_cases h : 0 ≤ slope a b
  · rw [backward,max_eq_left (neg_nonpos.mpr h),mul_zero,mul_zero]
    positivity
  have e := Real.log_le_sub_one_of_pos (pow_pos (div_pos q p) r)
  rw [Real.log_pow,div_pow,Real.log_div q.ne' p.ne'] at e
  have u : r * (log b - log a) ≤ b^r / a^r := by linarith only [e]
  rw [le_div_iff₀ (pow_pos p r)] at u
  rw [backward,max_eq_right (neg_nonneg.mpr (le_of_not_ge h)),slope,Real.log_div p.ne' q.ne']
  linarith only [mul_le_mul_of_nonneg_right u (mul_nonneg (sq_nonneg a) y)]

def reverseMass (H : Panel) (P : WilsonSlice.Mat H.J) (d m n s : ℕ) :=
  total H P m n s backward / den H d m n s

theorem Frame.reverse (e : Frame β k j u H P) (p : 0 ≤ β) (m n s r : ℕ) :
    (r:ℝ) * reverseMass H P d (m+r*s) n s ≤ 1 := by
  have y : poly β k j u m (n+r*s) s 2 1 ≤ 1 := approx_le p k j u _ _
  refine le_trans ?_ y
  rw [reverseMass,shift_left,e.shift _ _ _ _ 2 1 rfl,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (e.pos p _ _ _).le
  simp only [total,mixPower,pow_one,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (reverse_point (power_nn _) (power_nn _) _) (weight_nonneg _ _ _)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
