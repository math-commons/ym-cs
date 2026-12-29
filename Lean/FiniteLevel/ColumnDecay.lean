import ColumnSeries
/-!
# Uniform exponential localization of the triangular free basis
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

lemma mask_power (j : State N) (n : ℕ) :
    FiniteRange (mask j ^ n) (n * 2) := by
  induction n with
  | zero =>
    intro i a h
    rw [pow_zero,one_apply_ne (by rintro rfl; norm_num at h)]
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact range_mul ih (mask_range j)

def rate : ℝ := 1/400

lemma rate_pos : 0 < rate := by norm_num [rate]

lemma rate_ok : exp (2*rate) * (49/50) ≤ 99/100 := by
  have h := Five.exp_estimate (x:=2*rate) (by norm_num [rate]) (by norm_num [rate])
  unfold rate at *
  linarith

lemma exp_major (i j : State N) (n : ℕ) :
    ‖(mask j ^ n) i j‖ ≤ exp (-rate * dist (site i) (site j)) * (99/100)^n := by
  by_cases h : (n:ℝ)*2 < dist (site i) (site j)
  · rw [mask_power _ n i j h,norm_zero]
    positivity
  refine (major i j n).trans ?_
  rw [neg_mul,Real.exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) rate_ok n)
  rw [mul_pow,← Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [not_lt.mp h,rate_pos]))
    (by positivity)

theorem localized (i j : State N) :
    ‖basis N i j‖ ≤ 100 * exp (-rate * dist (site i) (site j)) := by
  have g := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (99:ℝ)/100 < 1)).mul_left
    (exp (-rate * dist (site i) (site j)))
  have s := (basis_sum i j).summable.norm
  refine (norm_tsum_le_tsum_norm s).trans ((s.tsum_le_tsum (exp_major i j) g.summable).trans ?_)
  rw [g.tsum_eq]
  linarith

end LocalDet

#print axioms LocalDet.mask_power
#print axioms LocalDet.rate_pos
#print axioms LocalDet.rate_ok
#print axioms LocalDet.exp_major
#print axioms LocalDet.localized

end FiveBox
end YMCS.Marked.FiniteLevel
