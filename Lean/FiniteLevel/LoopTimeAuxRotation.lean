import LoopTimeAuxDifference
/-!
# The enlarged rotation is a unitary gauge representation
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

open WilsonSlice

omit [DecidableEq I] in
lemma spin_cancel {V W Z : Mat I} (e : V*Wᴴ = Zᴴ) :
    (spinLink V)ᴴ * spinLink W = spinLink Z := by
  have q : (rotation V)ᴴ * rotation W = rotation Z := by
    simp [rotation,fromBlocks_conjTranspose,fromBlocks_multiply,e]
  rw [spinLink,spinLink,spinLink,← ext_adj,← ext_mul,pad_adj,pad_mul,q]

lemma spin_id : spinLink (1:Mat I) = 1 := by
  have z : rotation (1:Mat I) = 1 := by simp [rotation]
  rw [spinLink,z,pad_id,ext_unit]

variable {D : Type} [Fintype D] [DecidableEq D]

theorem spin_rotation : Rotation _ _ (fun g : D → SU => spinLink (colour g⁻¹)) where
  smooth i j := (link_cont.comp (colour_continuous.comp continuous_inv)).matrix_elem i j
  cancel a b := by
    apply spin_cancel
    have h := (LatticeTrace.temporal (fun i => (a i).val) (fun i => colour_data (a i))).2.1
    change (colour a)ᴴ * colour a = 1 at h
    rw [colour_inv,colour_inv,colour_inv,conjTranspose_conjTranspose,conjTranspose_conjTranspose,
      colour_mul,← Matrix.mul_assoc,h,Matrix.one_mul]

end Aux
end Charge

#print axioms Charge.Aux.spin_cancel
#print axioms Charge.Aux.spin_id
#print axioms Charge.Aux.spin_rotation

end YMCS.Torus.WilsonLoop.Time
