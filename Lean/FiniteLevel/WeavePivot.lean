import WeavePinch
/-!
# Regularization by a positive scalar leaves the block estimate in force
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


variable {T S : Mat I}

omit [DecidableEq I] in
lemma Covers.add (h : Covers T A) (b : Covers S B) : Covers (T+S) (A+B) := by
  intro U V
  simp only [Matrix.mul_add,Matrix.add_mul,conjTranspose_add]
  rw [add_add_add_comm,add_add_add_comm (Uᴴ * T * U)]
  exact add_le_add (h U V) (b U V)

omit [DecidableEq I] in
lemma Covers.raise (h : Covers T A) (s : S.PosSemidef) : Covers (S+T) A := by
  have b : Covers S 0 := by
    intro U V
    simp only [Matrix.mul_zero,Matrix.zero_mul,conjTranspose_zero,add_zero]
    exact nonneg_iff_posSemidef.mpr
      ((s.conjTranspose_mul_mul_same U).add (s.conjTranspose_mul_mul_same V))
  simpa only [zero_add] using b.add h

lemma copies {n : ℕ} (h : Run (fun X => X = S) n 0 A) : A = S^n := by
  generalize e : 0 = k at h
  induction h with
  | empty => simp
  | step a _ ih =>
    subst_vars
    rw [ih rfl,pow_succ']
  | mark => omega

#print axioms Covers.add
#print axioms Covers.raise
#print axioms copies

end Interlace
end YMCS.Torus.WilsonLoop.Time
