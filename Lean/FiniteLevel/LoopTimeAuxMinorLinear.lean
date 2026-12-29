import LoopTimeAuxDual
/-!
# Exterior minors with a single varying source column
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

omit [Fintype I] in
lemma col_minor (p q : J → I ⊕ Unit) (iq : Function.Injective q)
    (v w : Matrix I Unit ℂ) (a b : ℂ) :
    det ((upShear (a • v + b • w)).submatrix p q) - det ((1:Mat (I ⊕ Unit)).submatrix p q) =
    a * (det ((upShear v).submatrix p q) - det ((1:Mat (I ⊕ Unit)).submatrix p q)) +
    b * (det ((upShear w).submatrix p q) - det ((1:Mat (I ⊕ Unit)).submatrix p q)) := by
  let D := (1:Mat (I ⊕ Unit)).submatrix p q
  let f (u : Matrix I Unit ℂ) (i : J) := Sum.elim (fun x => u x ()) (fun _ => (0:ℂ)) (p i)
  by_cases h : ∃ j, q j = .inr ()
  · obtain ⟨j,h⟩ := h
    have e (u : Matrix I Unit ℂ) : (upShear u).submatrix p q =
        D.updateCol j ((fun i => D i j) + f u) := by
      ext i k
      by_cases l : k = j
      · subst k
        simp only [updateCol_self,Pi.add_apply,D,f,submatrix_apply,h]
        cases p i <;> simp [upShear,Matrix.one_apply,h]
      rw [updateCol_ne l]
      have u : q k ≠ .inr () := h ▸ iq.ne l
      simp only [D,submatrix_apply]
      cases e : q k <;> cases p i <;> simp_all [upShear,Matrix.one_apply]
    have r : f (a • v + b • w) = a • f v + b • f w := by
      funext i
      simp only [Pi.add_apply,Pi.smul_apply,f]
      cases p i <;> simp
    rw [e,e,e,r,det_updateCol_add,det_updateCol_add,det_updateCol_add,det_updateCol_add,
      det_updateCol_smul,det_updateCol_smul]
    rw [show D.updateCol j (fun i => D i j) = D from updateCol_eq_self D j]
    dsimp only [D]
    ring
  have e (u : Matrix I Unit ℂ) : (upShear u).submatrix p q = D := by
    ext i j
    have m : q j ≠ .inr () := fun r => h ⟨j,r⟩
    simp only [D,submatrix_apply]
    cases e : q j <;> cases p i <;> simp_all [upShear,Matrix.one_apply]
  simp [e,D]

end Aux
end Charge

#print axioms Charge.Aux.col_minor

end YMCS.Torus.WilsonLoop.Time
