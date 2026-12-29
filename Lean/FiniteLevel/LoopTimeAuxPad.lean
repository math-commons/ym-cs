import LoopTimeAuxRecovery
/-!
# A direct extra coordinate preserves determinants and signs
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

lemma pad_det (A : Mat I) : det (pad A) = det A := by
  classical
  simp [pad]

omit [Fintype I] [DecidableEq I] in
lemma pad_adj (A : Mat I) : (pad A)ᴴ = pad Aᴴ := by simp [pad,fromBlocks_conjTranspose]

omit [Fintype I] in
lemma pad_id : pad (1:Mat I) = 1 := by simp [pad]

lemma pad_unit {A : Mat I} (h : IsUnit A) : IsUnit (pad A) := by
  rw [Matrix.isUnit_iff_isUnit_det,pad_det]
  exact h.map Matrix.detMonoidHom

lemma pad_inv {A : Mat I} (h : IsUnit A) : (pad A)⁻¹ = pad A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [pad_mul,Matrix.mul_nonsing_inv A (h.map Matrix.detMonoidHom),pad_id]

omit [DecidableEq I] in
lemma pad_positive {A : Mat I} (h : A.PosSemidef) : (pad A).PosSemidef := by
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [Matrix.star_eq_conjTranspose,← pad_mul,← pad_adj]
  exact posSemidef_conjTranspose_mul_self _

end Aux
end Charge

#print axioms Charge.Aux.pad_det
#print axioms Charge.Aux.pad_adj
#print axioms Charge.Aux.pad_id
#print axioms Charge.Aux.pad_unit
#print axioms Charge.Aux.pad_inv
#print axioms Charge.Aux.pad_positive

end YMCS.Torus.WilsonLoop.Time
