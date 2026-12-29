import LoopTimeAuxMinor
/-!
# A shear differs from the identity by the same exterior increment as a partial permutation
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

def erasePair (x y : I) : Mat I := 1 - Matrix.single x x 1 - Matrix.single y y 1

omit [Fintype I] [Fintype J] in
lemma split_update {p q : J → I} (a : Function.Injective p) (b : Function.Injective q)
    (i j : J) (A : Mat I) (c : ℂ) :
    (A+Matrix.single (p i) (q j) c).submatrix p q =
      A.submatrix p q + Matrix.single i j c := by
  ext k l
  simp [Matrix.single,a.eq_iff,b.eq_iff]

omit [Fintype I] in
theorem minor_shift {p q : J → I} (a : Function.Injective p) (b : Function.Injective q)
    (x y : I) (c : ℂ) :
    ((1+Matrix.single x y c : Mat I).submatrix p q).det - ((1:Mat I).submatrix p q).det =
    ((erasePair x y+Matrix.single x y c).submatrix p q).det - ((erasePair x y).submatrix p q).det := by
  have z (h : ∀ i j, x ≠ p i ∨ y ≠ q j) (A : Mat I) :
      (A+Matrix.single x y c).submatrix p q = A.submatrix p q := by
    ext i j
    rcases h i j with l|l <;> simp [Matrix.single,l]
  by_cases h : ∀ i j, x ≠ p i ∨ y ≠ q j
  · rw [z h,z h,sub_self,sub_self]
  push Not at h
  obtain ⟨i,j,rfl,rfl⟩ := h
  rw [split_update a b,split_update a b,det_insert,det_insert,add_sub_cancel_left,
    add_sub_cancel_left]
  congr 1
  apply off_minor
  intro k u l v
  simp [erasePair,Matrix.single,a.eq_iff,b.eq_iff,Ne.symm u,Ne.symm v]

end Aux
end Charge

#print axioms Charge.Aux.split_update
#print axioms Charge.Aux.minor_shift

end YMCS.Torus.WilsonLoop.Time
