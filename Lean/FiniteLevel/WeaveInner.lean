import WeaveTensor
/-!
# A pointwise contraction at the spin level dominates every rectangular compression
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

namespace Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I] {A B C V : Mat I} {i j m n : ℕ}


def Inside (A B : Mat I) : Prop :=
  ∃ P W : Mat I, ‖W‖ ≤ 1 ∧ A = Pᴴ * P ∧ B = Pᴴ * W * P

lemma block (a : ‖A‖ ≤ 1) (U V : Matrix I J ℂ) :
    Uᴴ * A * V + (Uᴴ * A * V)ᴴ ≤ Uᴴ * U + Vᴴ * V := by
  rw [← sub_nonneg,nonneg_iff_posSemidef]
  have h := (posSemidef_conjTranspose_mul_self (U - A*V)).add
    ((defect a).conjTranspose_mul_mul_same V)
  simp only [conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_assoc,Matrix.one_mul] at h
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  convert h using 1
  all_goals try rfl
  abel

lemma Inside.covers (h : Inside A B) (Q : Matrix J I ℂ) :
    Covers (Q * A * Qᴴ) (Q * B * Qᴴ) := by
  obtain ⟨P,W,w,rfl,rfl⟩ := h
  intro U V
  have y := block w (P*Qᴴ*U) (P*Qᴴ*V)
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using y

#print axioms block
#print axioms Inside.covers

end Interlace
end YMCS.Torus.WilsonLoop.Time
