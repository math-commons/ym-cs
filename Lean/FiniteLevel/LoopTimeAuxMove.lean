import LoopTimeAuxUncut
/-!
# Covariance of the signed spatial shifts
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

def Covariant (ρ : Line N → Mat I) (W : Links N → Mat I) : Prop :=
  ∀ g X, W (Bridge.rotate src dst g X) * ρ g = ρ g * W X

lemma colour_unit (g : Line N) : (colour g)ᴴ * colour g = 1 ∧ colour g * (colour g)ᴴ = 1 :=
  (LatticeTrace.temporal (fun x => (g x).val) (fun x => colour_data (g x))).2

lemma move_covariant (i : Fin 2) : Covariant (N:=N) colour (fun X => Plane.A X i) := by
  intro g X
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [mul_apply,mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [colour,blockDiagonal_apply,ite_mul,mul_ite,
    mul_zero,zero_mul,sum_ite_eq,sum_ite_eq',mem_univ,if_true]
  by_cases h : δ i x = y
  · subst y
    have eq : (Bridge.rotate src dst g X (x,i)).val * (g (δ i x)).val =
        (g x).val * (X (x,i)).val := by
      change (Bridge.rotate src dst g X (x,i) * g (δ i x)).val = (g x * X (x,i)).val
      simp [Bridge.rotate,src,dst]
    have p := congrArg (fun M => M a b) eq
    simp [Matrix.mul_apply] at p
    simp [Plane.A,Bridge.move]
    linear_combination χ i x * p
  simp [Plane.A,Bridge.move,h]

end Aux
end Charge

#print axioms Charge.Aux.colour_unit
#print axioms Charge.Aux.move_covariant

end YMCS.Torus.WilsonLoop.Time
