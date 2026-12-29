import RoughDensity
/-!
# Exact integration of the product majorant for the high links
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

open Decimation
open Vacuum (defect)

open Vacuum.Slice (factor normal normal_pos cont_factor)



abbrev Edge (N : Shape) := Site N × Fin 2

def factors (s : Edge N → ℝ) (V : High N) := ∏ e, factor (s e) (V e)

lemma factors_nn (s : Edge N → ℝ) (V : High N) : 0 ≤ factors s V :=
  prod_nonneg fun _ _ => (exp_pos _).le

lemma factors_int (s : Edge N → ℝ) : Integrable (factors s) (law N) := by
  have h : Continuous (factors s) :=
    continuous_finsetProd _ (fun e _ => (cont_factor (s e)).comp (continuous_apply e))
  exact h.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma factors_eval (s : Edge N → ℝ) :
    (∫ V, factors s V ∂law N) = ∏ e, normal (s e) := by
  unfold factors law Vacuum.Slice.law
  rw [integral_fintype_prod_eq_prod (fun e => factor (s e))]
  rfl

lemma high_sum (V : High N) : high (Decimation.pad V) = ∑ e, defect (V e) := by
  rw [Fintype.sum_prod_type]
  unfold high charge
  simp_rw [Fin.sum_univ_two]
  rfl

lemma penalty_eq (s : ℝ) :
    (fun V : High N => penalty V s) = factors (fun _ => s) := by
  funext V
  rw [penalty,high_sum,mul_sum,← sum_neg_distrib,Real.exp_sum]
  rfl

def normalization (N : Shape) (s : ℝ) := (normal s) ^ Fintype.card (Edge N)

theorem penalty_int (s : ℝ) : Integrable (fun V : High N => penalty V s) (law N) := by
  rw [penalty_eq]
  exact factors_int _

theorem penalty_eval (s : ℝ) :
    (∫ V : High N, penalty V s ∂law N) = normalization N s := by
  rw [penalty_eq,factors_eval,prod_const,card_univ]
  rfl

end LocalDet

#print axioms LocalDet.factors_nn
#print axioms LocalDet.factors_int
#print axioms LocalDet.factors_eval
#print axioms LocalDet.high_sum
#print axioms LocalDet.penalty_eq
#print axioms LocalDet.penalty_int
#print axioms LocalDet.penalty_eval

end FiveBox
end YMCS.Marked.FiniteLevel
