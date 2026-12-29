import LoopTimeAuxCCTangent
/-!
# Every thermal table obeys the endpoint tangent bound
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Beam
open scoped Polynomial BoundedContinuousFunction

variable {μ ν : FiniteMeasure Band}

lemma table_entry {u v r : ℝ} (a : 0 ≤ u) (b : 0 ≤ v) (c : 0 ≤ r) {j : ℕ} (h : j ≤ n) :
    j * r^(j-1) * (u * v^(n-1) - r * v^n) ≤ u^j * v^(n-j) - r^j * v^n := by
  cases j with
  | zero => simp
  | succ j =>
    have t := mul_le_mul_of_nonneg_right (pow_tangent a (mul_nonneg c b) (j+1))
      (pow_nonneg b (n-(j+1)))
    rw [Nat.add_sub_cancel,mul_pow,mul_pow] at t
    have u₁ : v^n = v^(j+1) * v^(n-(j+1)) := by rw [← pow_add,Nat.add_sub_of_le h]
    have u₂ : v^(n-1) = v^j * v^(n-(j+1)) := by
      rw [← pow_add,show j+(n-(j+1))=n-1 by omega]
    rw [Nat.add_sub_cancel,u₁,u₂,pow_succ v]
    rw [pow_succ v] at t
    linarith only [t]

theorem table_tangent (D : Table n) {r : ℝ} (c : 0 ≤ r) {j : ℕ} (h : j ≤ n) :
    j * r^(j-1) * (D.sum 1 - r * D.sum 0) ≤ D.sum j - r^j * D.sum 0 := by
  simp only [Table.sum,mul_sum,← sum_sub_distrib,Nat.sub_zero,pow_zero,pow_one,mul_one]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_left
    (table_entry (D.left i) (D.right i) c h) (D.pos i)]

end Aux
end Charge

#print axioms Charge.Aux.table_entry
#print axioms Charge.Aux.table_tangent

end YMCS.Torus.WilsonLoop.Time
