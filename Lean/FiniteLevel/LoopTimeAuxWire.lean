import LoopTimeAuxPortIdentity
/-!
# A conserved singlet plus fundamental color at a chosen transverse site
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

abbrev Hub := Color ⊕ Unit
def idle : Hub := .inr ()
def active (c : Color) : Hub := .inl c

def wire (x : Base N) (g : Line N) : Mat Hub := pad (g x).val

lemma wire_rotation (x : Base N) : Rotation _ _ (wire x) where
  smooth i j := (pad_cont.comp ((continuous_apply x).subtype_val :
    Continuous (fun g : Line N => (g x).val))).matrix_elem i j
  cancel a b := by
    rw [wire,wire,wire,pad_adj,pad_mul]
    change pad ((a x).valᴴ * ((a x).val * (b x).val)) = _
    rw [← Matrix.mul_assoc,(colour_data _).2.1,Matrix.one_mul]

lemma wire_one (x : Base N) : wire x 1 = 1 := pad_id

omit [DecidableEq I] [DecidableEq J] in
lemma rotation_tensor {G : Type} [Group G] [TopologicalSpace G]
    {ρ : G → Mat I} {σ : G → Mat J} (a : Rotation _ _ ρ) (b : Rotation _ _ σ) :
    Rotation _ _ (fun g => ρ g ⊗ₖ σ g) where
  smooth i j := (a.smooth _ _).mul (b.smooth _ _)
  cancel u v := by rw [conjTranspose_kronecker,← mul_kronecker_mul,a.cancel,b.cancel]

def carrier (x : Base N) (g : Line N) :=
  spinLink (colour g⁻¹) ⊗ₖ wire x g

lemma carrier_rotation (x : Base N) : Rotation _ _ (carrier x) :=
  rotation_tensor spin_rotation (wire_rotation x)

end Aux
end Charge

#print axioms Charge.Aux.wire_rotation
#print axioms Charge.Aux.wire_one
#print axioms Charge.Aux.rotation_tensor
#print axioms Charge.Aux.carrier_rotation

end YMCS.Torus.WilsonLoop.Time
