import WeaveFee
import LoopTimeAuxSingleAdd
/-!
# Pay for each gate once, including when the two marked dates coincide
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

namespace Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I] {A B C V : Mat I} {i j m n : ℕ}


open Charge.Aux
variable (p : Bool) (s t : Aux.T n) (V H : Mat I)

def before (r : Aux.T n) : Mat I := if p then 1 else hit s V r
def after (r : Aux.T n) : Mat I :=
  (if p then hit s V r else 1) * hit t H ((finRotate _).symm r)

lemma once : (∏ i, ‖hit s V i‖) ≤ ‖V‖ := by
  have a : ‖(1:Mat I)‖ ≤ 1 := norm_of_square (by simp)
  calc
    _ ≤ ∏ i, if i = s then ‖V‖ else 1 := by
      apply prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      unfold hit
      split
      · exact le_rfl
      exact a
    _ = ‖V‖ := by simp

theorem gate_cost :
    cost (before p s V) (after p s t V H) ≤ ‖V‖ * ‖H‖ := by
  have a : ‖(1:Mat I)‖ ≤ 1 := norm_of_square (by simp)
  calc
    _ ≤ ∏ i, ‖hit s V i‖ * ‖hit t H ((finRotate _).symm i)‖ := by
      refine prod_le_prod (fun _ _ => by positivity) (fun i _ => ?_)
      cases p
      · simp only [before,after,if_false,Bool.false_eq_true,Matrix.one_mul]
        exact le_rfl
      · simp only [before,after,if_true]
        exact (mul_le_of_le_one_left (norm_nonneg _) a).trans (norm_mul_le _ _)
    _ ≤ _ := by
      rw [prod_mul_distrib,(finRotate _).symm.prod_comp (fun i => ‖hit t H i‖)]
      exact mul_le_mul (once _ _) (once _ _) (by positivity) (norm_nonneg _)

#print axioms once
#print axioms gate_cost

end Interlace
end YMCS.Torus.WilsonLoop.Time
