import LoopTimeAuxBare
/-!
# A cofactor ignores both its source row and its target column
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

lemma same_rows (A B : Mat I) (i j : I) (h : ∀ k, k ≠ i → ∀ l, A k l = B k l) :
    A.adjugate j i = B.adjugate j i := by
  rw [adjugate_apply,adjugate_apply]
  congr 1
  ext k l
  by_cases p : k = i
  · subst k; simp
  rw [updateRow_ne p,updateRow_ne p,h _ p]

lemma same_columns (A B : Mat I) (i j : I) (h : ∀ l, l ≠ j → ∀ k, A k l = B k l) :
    A.adjugate j i = B.adjugate j i := by
  have z := same_rows Aᵀ Bᵀ j i h
  rwa [← adjugate_transpose,← adjugate_transpose] at z

lemma off_minor (A B : Mat I) (i j : I)
    (h : ∀ k, k ≠ i → ∀ l, l ≠ j → A k l = B k l) :
    A.adjugate j i = B.adjugate j i := by
  refine (same_rows A (A.updateRow i (B i)) i j ?_).trans (same_columns _ B i j ?_)
  · intro k q l
    rw [updateRow_ne q]
  intro l r k
  by_cases q : k = i
  · subst k; rw [updateRow_self]
  rw [updateRow_ne q,h k q l r]

end Aux
end Charge

#print axioms Charge.Aux.same_rows
#print axioms Charge.Aux.same_columns
#print axioms Charge.Aux.off_minor

end YMCS.Torus.WilsonLoop.Time
