import WeaveMenu
/-!
# The seam-first order is a cyclic rotation of the reversed product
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


variable {L : Type} {T : L → Mat I} {s : ℕ}

def wheel (X : Fin (n+1) → Mat I) := X 0 * rprod (fun i : Fin n => X i.succ)

lemma rotate_order (X : Fin (n+1) → Mat I) :
    wheel X = rprod (fun i => X (finRotate _ i)) := by
  have h (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  rw [rprod_snoc]
  simp only [wheel,finRotate_last,h]

lemma from_order (f : Fin n → L) :
    Run (fun X => ∃ i, T i = X) n 0 (rprod (fun i => T (f i))) := by
  induction n with
  | zero => exact .empty
  | succ n ih =>
    rw [rprod_snoc]
    exact .step ⟨_,rfl⟩ (ih (fun i => f i.castSucc))

theorem watch [Fintype L] [Nonempty L] {K : ℝ} (e : n+1 = m+m)
    (r : ∀ i, ∃ j, T j = (T i)ᴴ)
    (base : ∀ f : Fin (n+1) → L, ‖trace (wheel (fun i => T (f i)))‖ ≤ K)
    (a : Run (fun X => ∃ i, T i = X) (n+1) s A) : ‖trace A‖ ≤ K := by
  have u (f : Fin (n+1) → L) : ‖trace (rprod (fun i => T (f i)))‖ ≤ K := by
    have h := base (fun i => f ((finRotate _).symm i))
    simpa only [rotate_order,Equiv.symm_apply_apply] using h
  have y (q : ℕ) (v : q = m+m)
      (b : ∀ f : Fin q → L, ‖trace (rprod (fun i => T (f i)))‖ ≤ K)
      (d : Run (fun X => ∃ i, T i = X) q s A) : ‖trace A‖ ≤ K := by
    subst q
    exact from_menu r b d
  exact y _ e u a

#print axioms rotate_order
#print axioms from_order
#print axioms watch

end Interlace
end YMCS.Torus.WilsonLoop.Time
