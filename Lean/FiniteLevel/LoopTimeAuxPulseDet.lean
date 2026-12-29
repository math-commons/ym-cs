import LoopTimeAuxEdge
/-!
# Exact arbitrary-entry response in reordered coordinates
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

variable (P Q : T n → Mat I) (s t : T n)
    (v w : Matrix I Unit ℂ) (u : Matrix Unit I ℂ)

lemma pulse_single {x y : I} (a : P s*v-Q s*w = Matrix.single x () 1)
    (b : u = Matrix.single () y 1) :
    markedCycle P Q (pulseAt s v) (pulseAt s w) (pulseAt t u) =
      cycleMatrix P Q + Matrix.single (x,s) (y,t) (sign s t) := by
  rw [markedCycle]
  congr 1
  ext ⟨i,p⟩ ⟨j,q⟩
  rw [pulse_entry,a,b]
  by_cases h : p = s <;> by_cases h' : q = t <;>
    simp [Matrix.single,h,h',ite_and] <;> grind

theorem pulse_det {x y : I} (a : P s*v-Q s*w = Matrix.single x () 1)
    (b : u = Matrix.single () y 1) :
    (markedCycle P Q (pulseAt s v) (pulseAt s w) (pulseAt t u)).det =
      (cycleMatrix P Q).det + sign s t * (cycleMatrix P Q).adjugate (y,t) (x,s) := by
  rw [pulse_single _ _ _ _ _ _ _ a b,det_insert]

end Aux
end Charge

#print axioms Charge.Aux.pulse_single
#print axioms Charge.Aux.pulse_det

end YMCS.Torus.WilsonLoop.Time
