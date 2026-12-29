import LoopStepSeamColor
/-!
# The crossed Wilson word as a contraction of two double strands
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

namespace Step
open Reference Vacuum.Forest

namespace Bundle
open scoped Kronecker Matrix.Norms.L2Operator

def opposite (i : Color) : Color := 1-i
def parity (i k : Color) : ℂ := if i=k then 1 else -1

def crossed (A B : Mat) := (∑ i, ∑ j, ∑ k, ∑ l,
  parity i k * A (i,opposite l) (j,opposite k) * B (j,opposite i) (k,opposite l)) / 2

lemma adj_entry (U : Block) (i j : Color) :
    U.adjugate i j = parity i j * U (opposite j) (opposite i) := by
  fin_cases i <;> fin_cases j <;> norm_num [adjugate_fin_two,parity,opposite,Color]

lemma parity_pair (i j k : Color) : parity i j * parity j k = parity i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [parity]

theorem as_crossed (U V S T : Block) :
    crossed (U ⊗ₖ S) (V ⊗ₖ T) = trace (U * V * S.adjugate * T.adjugate)/2 := by
  rw [crossed,trace]
  simp only [diag_apply,mul_apply,Finset.sum_mul,kronecker_apply,adj_entry]
  apply congrArg (fun z : ℂ => z/2)
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl (fun k _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun l _ => sum_congr rfl (fun j _ => ?_))
  rw [← parity_pair i l k]
  simp only [parity,eq_comm]
  ring

end Bundle

end Step

#print axioms Step.Bundle.adj_entry
#print axioms Step.Bundle.parity_pair
#print axioms Step.Bundle.as_crossed

end YMCS.Torus.WilsonLoop.Time
