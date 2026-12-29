import DualLocal
/-!
# A uniform column estimate for the adjoint perturbation on the free outputs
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

open Vacuum (defect)
open Ward.Path RootCount

def dualCost : ℝ := 24 * outputCost * exp rate * exp 1

lemma dualCost_pos : 0 < dualCost := by
  have p := outputCost_pos
  unfold dualCost
  positivity

lemma cost_merge (j i : State N) :
    cost j i * exp (-rate * dist (site i) (site j)) =
      exp (-tailRate * dist (site j) (site i)) := by
  rw [cost,← Real.exp_add,dist_comm (site j)]
  unfold tailRate
  congr 1
  ring

lemma adjoint_term {U : Field N} {j : State N} {D : ℝ} (h : Envelope U j D)
    (p : Fin 4) (i b : State N) :
    ‖(delta U p)ᴴ i b * base N b j‖ ≤
      (dualCost * √D * exp (-tailRate * dist (site j) (site i))) *
        exp (-1 * dist (site i) (site b)) := by
  rw [conjTranspose_apply,norm_mul,norm_star]
  by_cases e : dist (site i) (site b) ≤ 1
  · have u := ((entry_control h b i).rebase (by norm_num) (cost_ge j i)).each p
    have q := (base_decay b j).trans (mul_le_mul_of_nonneg_left
      (shift_decay (j:=j) e) outputCost_pos.le)
    refine (mul_le_mul u q (norm_nonneg _) ((norm_nonneg _).trans u)).trans ?_
    rw [dualCost,← cost_merge]
    have z := le_mul_of_one_le_right (show 0 ≤ 24 * cost j i * √D *
      (outputCost * (exp (-rate * dist (site i) (site j)) * exp rate)) from
        mul_nonneg ((norm_nonneg _).trans u) ((norm_nonneg _).trans q))
      (Real.one_le_exp_iff.mpr (by linarith only [e] : 0 ≤ 1 + -1 * dist (site i) (site b)))
    rw [Real.exp_add] at z
    exact z.trans_eq (by ring)
  · have v : 1 < dist (site b) (site i) := by rw [dist_comm]; exact not_le.mp e
    rw [delta,Matrix.sub_apply,range_dirac _ b i v,range_dirac _ b i v,sub_zero,norm_zero,zero_mul]
    have := dualCost_pos
    positivity

end LocalDet

#print axioms LocalDet.dualCost_pos
#print axioms LocalDet.cost_merge
#print axioms LocalDet.adjoint_term

end FiveBox
end YMCS.Marked.FiniteLevel
