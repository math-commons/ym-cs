import LoopTimeAuxCCPhase
/-!
# The two endpoint sign conventions agree after temporal reflection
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

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

lemma reflected_phase (p : Bool) (t : T n) :
    physicalFactor p p 0 t * seamPair n (extent p t) =
      physicalFactor (!p) (!p) 0 t.rev := by
  cases p
  · simp only [physicalFactor,sign_first,spinSign,rowPhase,Bool.not_false,
      Bool.false_eq_true,if_false,if_true,mul_one,one_mul,neg_mul,edgeSign,seamPair,extent]
    have y : t.val+1=n+1 ↔ t=Fin.last n := by simp [Fin.ext_iff]
    simp only [y]
    by_cases h : t=Fin.last n <;> simp [h]
  simp only [physicalFactor,sign_first,spinSign,rowPhase,Bool.not_true,
    Bool.false_eq_true,if_false,if_true,mul_one,one_mul,neg_mul,edgeSign,seamPair,extent]
  have y : t.rev = Fin.last n ↔ t.val=0 := by
    rw [Fin.ext_iff,Fin.val_rev,Fin.val_last]
    have h := t.isLt
    omega
  simp only [y]
  by_cases h : t.val=0 <;> simp [h,t.isLt.ne]

end Aux
end Charge

#print axioms Charge.Aux.reflected_phase

end YMCS.Torus.WilsonLoop.Time
