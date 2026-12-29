import SignedFiveReanchor
/-! Two independent groups of marks may share links and include coincident locations. -/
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
variable {b : ℕ}

variable {D : Fin m → Field N → ℂ} {y : Fin m → Site N}

lemma append_product (A : Fin n → Field N → ℂ) (D : Fin m → Field N → ℂ) :
    productAt (Fin.append A D) = fun U => productAt A U * productAt D U := by
  funext U
  simp only [productAt,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

lemma append_box (a : ∀ j, Box r (shiftedTo (x j) (A j)))
    (d : ∀ j, Box r (shiftedTo (y j) (D j))) (j : Fin (n+m)) :
    Box r (shiftedTo (Fin.append x y j) (Fin.append A D j)) := by
  induction j using Fin.addCases
  · simp only [Fin.append_left]
    exact a _
  simp only [Fin.append_right]
  exact d _

lemma WideProducts.two (q : WideProducts r β k N (n+m) B)
    (a : ∀ j, Box r (shiftedTo (x j) (A j))) (d : ∀ j, Box r (shiftedTo (y j) (D j))) :
    ‖expectation β k (fun U => productAt A U * productAt D U)‖ ≤ baseBound (n+m) B := by
  rw [← append_product]
  exact q.all (append_box a d)

lemma WideProducts.second (q : WideProducts r β k N (n+m) B)
    (a : ∀ j, Box r (shiftedTo (x j) (A j))) (d : ∀ j, Box r (shiftedTo (y j) (D j)))
    (p : Fin m) (g : 0 ≤ v) (e : Rare r v (shiftedTo (y p) (D p))) :
    ‖expectation β k (fun U => productAt A U * productAt D U)‖ ≤ jointPrice (n+m) B β v := by
  rw [← append_product]
  apply q.hot (append_box a d) (Fin.natAdd n p) g
  simpa only [Fin.append_right] using e

end YMCS.Marked.Shell.LocalPhase
end
