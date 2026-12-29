import LoopTimeAuxTrace
/-!
# A one-entry perturbation reads a Wilson cofactor without invertibility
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

lemma det_insert (A : Mat I) (i j : I) (z : ℂ) :
    (A+Matrix.single i j z).det = A.det + z*A.adjugate j i := by
  have e : A + Matrix.single i j z = A.updateRow i (A i + z • Pi.single j 1) := by
    ext a b
    by_cases h : a = i
    · subst a
      simp [Matrix.single,Pi.single_apply,eq_comm]
    simp [Matrix.single,Ne.symm h,updateRow_ne h]
  rw [e,det_updateRow_add,det_updateRow_smul,adjugate_apply]
  simp

end Aux
end Charge

#print axioms Charge.Aux.det_insert

end YMCS.Torus.WilsonLoop.Time
