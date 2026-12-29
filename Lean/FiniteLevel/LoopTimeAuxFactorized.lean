import LoopTimeAuxPhysicalEntry
/-!
# Cofactors on arbitrary auxiliary transport sectors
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

variable (e : (N 2).val = n+1)

variable (x y : Base N) (p q : Bool) (s t : T n)

lemma factorized (U : Field N) (Z D : T n → Mat J) (A H : Color → Mat J) :
    readOp (fun r => spinLink (colour (line e U r)) ⊗ₖ Z r)
      (fun r => planeWeight (Plane.links e U r) ⊗ₖ D r) p s t
      (∑ i, create p x i ⊗ₖ A i) (∑ j, (create q y j)ᴴ ⊗ₖ H j) =
    (spinSign p * (2*sign s t)) * ∑ i, ∑ j, rawCofactor e x y p q s t U i j *
      readOp Z D p s t (A i) (H j) := by
  rw [read_pairs]
  simp only [physical_entry,Finset.mul_sum,mul_assoc]

end Aux
end Charge

#print axioms Charge.Aux.factorized

end YMCS.Torus.WilsonLoop.Time
