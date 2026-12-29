import LoopTimeAuxReadDual
/-!
# Expanding both invariant colors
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

variable (W M : T n → Mat I) (p : Bool) (s t : T n) (V H : Mat I)

variable (Z D : T n → Mat J)

lemma read_pairs (F G : Color → Mat I) (P Q : Color → Mat J) :
    readOp (fun r => W r ⊗ₖ Z r) (fun r => M r ⊗ₖ D r) p s t
      (∑ i, F i ⊗ₖ P i) (∑ j, G j ⊗ₖ Q j) =
    ∑ i, ∑ j, readOp W M p s t (F i) (G j) * readOp Z D p s t (P i) (Q j) := by
  simp only [Fin.sum_univ_two,read_source,read_sink,read_tensor]
  ac_rfl

lemma spin_component (x : Base N) (i : Color) : upper (component p x i) = p := by
  cases p <;> rfl

lemma phase_norm : ‖spinSign p * (2*sign s t)‖ = 1 := by
  rw [norm_mul,sign_unit,mul_one]
  cases p <;> simp [spinSign]

end Aux
end Charge

#print axioms Charge.Aux.read_pairs
#print axioms Charge.Aux.spin_component
#print axioms Charge.Aux.phase_norm

end YMCS.Torus.WilsonLoop.Time
