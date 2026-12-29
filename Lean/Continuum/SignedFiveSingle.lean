import SignedFiveAlter
/-! Price of an arbitrary local alteration supported by a large defect. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}
variable {A : Fin n → Field N → ℂ}

variable {D : Fin n → Field N → ℂ}

/-- The elementary estimate has no volume factor beyond the constant at fixed order n. -/
def jointPrice (n : ℕ) (B β v : ℝ) :=
  4^n * Real.exp (n*B - β*(v/n)/16)

lemma Products.alter (q : Products β k N n B) (x : Fin n → Site N) (p : Fin n)
    (h : ∀ j, Box 7 (A j)) (l : ∀ j, Box 7 (D j)) (b : ∀ j, j ≠ p → D j = A j)
    (d : Box 7 (A p - D p)) (g : Rare 6 v (A p - D p)) (z : 0 ≤ v) :
    ‖expectation β k (scatter x A) - expectation β k (scatter x D)‖ ≤
      jointPrice n B β v := by
  let T := fun j => if j = p then A j - D j else A j
  let c := fun j : Fin n => if j = p then v else 0
  have t (j : Fin n) : Box 7 (T j) := by
    by_cases e : j = p
    · simpa [T,e] using d
    simpa [T,e] using h j
  have r (j : Fin n) : Rare 6 (c j) (T j) := by
    by_cases e : j = p
    · simpa [T,c,e] using g
    intro U _
    simpa [c,e] using cost_pos 6 U
  rw [scatter_diff β k x p h l b]
  refine (q x T t c (fun j => by unfold c; split <;> simp [z]) r).trans_eq ?_
  simp [c,jointPrice]

end YMCS.Marked.Shell.LocalPhase
end
