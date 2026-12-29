import LoopStepCornerTrace
/-!
# Exact crossover coefficient for a Wilson rectangle near any of the four torus corners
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

lemma prop_entry (x : ℂ) (i j : Index) :
    prop x i j = if i = j then (if i.swap=j then x else (1+x)/2)
                  else if i.swap=j then (x-1)/2 else 0 := by
  simp only [prop,sym,alt,Matrix.sub_apply,Matrix.add_apply,Matrix.one_apply,
    Matrix.smul_apply,exchange,smul_eq_mul]
  split_ifs <;> ring

theorem two_parameters (x y : ℂ) :
    crossed (prop x) (prop y) = 1 - 3/4 * (1-x)*(1-y) := by
  simp only [crossed,Fin.sum_univ_two,prop_entry]
  norm_num [opposite,parity,Color]
  ring

lemma side_open (x : ℂ) : crossed (prop x) alt = (1+3*x)/4 := by
  have e : prop 0 = alt := by simp [prop]
  rw [← e,two_parameters]
  ring

lemma opposite_edge (U V : Block) :
    crossed alt (U ⊗ₖ V) = (trace U/2) * (trace V/2) := by
  rw [← show prop 0 = alt by simp [prop]]
  simp only [crossed,Fin.sum_univ_two,prop_entry,kronecker_apply,trace,diag_apply]
  norm_num [opposite,parity,Color]
  ring

end Bundle

end Step

#print axioms Step.Bundle.prop_entry
#print axioms Step.Bundle.two_parameters
#print axioms Step.Bundle.side_open
#print axioms Step.Bundle.opposite_edge

end YMCS.Torus.WilsonLoop.Time
