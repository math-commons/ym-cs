import BulkSpectrum
/-!
# Convert the eigenvalue log sum into the finite free Wilson log determinant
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

open LatticePaths

namespace BulkFree

def freeLog (N : Shape) := Real.log ‖(dirac (1:Field N)).det‖

lemma free_det (N : Shape) :
    ‖(free N).det‖ = (1/5:ℝ) ^ Fintype.card (State N) * ‖(dirac (1:Field N)).det‖ := by
  rw [free,← Complex.coe_smul,det_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by norm_num)]

lemma free_log (N : Shape) :
    Real.log ‖(free N).det‖ = freeLog N - size N * Real.log 5 := by
  rw [free_det,Real.log_mul (by positivity) (norm_pos_iff.mpr (det_ne N)).ne',
    Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one]
  unfold freeLog size
  ring

lemma eig_positive (j : State N) : 0 < 1 - evs N j := by
  linarith [(abs_le.mp (eig_bound j)).2]

theorem log_det (N : Shape) :
    2 * (freeLog N - size N * Real.log 5) = ∑ j, Real.log (1 - evs N j) := by
  have p := comp_det N
  rw [remainder,sub_sub_cancel,det_mul,det_conjTranspose,norm_mul,norm_star,← sq] at p
  rw [← free_log,← Real.log_prod (fun j _ => (eig_positive j).ne'),← p,Real.log_pow]
  norm_num

def partialSum (N : Shape) (n : ℕ) :=
  ∑ k ∈ range n, average (remainder N ^ (k+1)) / ((k:ℝ)+1)

lemma partial_formula (N : Shape) (n : ℕ) :
    size N * partialSum N n =
      ∑ j, ∑ k ∈ range n, (evs N j) ^ (k+1) / ((k:ℝ)+1) := by
  rw [partialSum,mul_sum,sum_comm (s:=univ)]
  apply sum_congr rfl
  intro k _
  rw [average,pow_trace,← sum_div,← mul_div_assoc,mul_div_cancel₀ _ (size_positive N).ne']

end BulkFree

end LocalDet

#print axioms LocalDet.BulkFree.free_det
#print axioms LocalDet.BulkFree.free_log
#print axioms LocalDet.BulkFree.eig_positive
#print axioms LocalDet.BulkFree.log_det
#print axioms LocalDet.BulkFree.partial_formula

end FiveBox
end YMCS.Marked.FiniteLevel
