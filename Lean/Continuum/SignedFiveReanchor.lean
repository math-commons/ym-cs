import SignedFiveWide
/-! Formulate the general estimate for local functions in their original coordinates. -/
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

def shiftedTo (z : Site N) (F : Field N → ℂ) := fun U => F (slide z U)
def productAt (A : Fin n → Field N → ℂ) (U : Field N) := ∏ j, A j U

lemma shift_back (z : Site N) (F : Field N → ℂ) (U : Field N) :
    shiftedTo z F (slide ((pivot N-z)-pivot N) U) = F U := by
  unfold shiftedTo
  refine congrArg F ?_
  funext a
  have e : addr ((pivot N-z)-pivot N) (addr z a.1) = a.1 := by
    change a.1 + z + (pivot N-z-pivot N) = a.1
    abel
  simp only [slide,e]

lemma productAt_eq (A : Fin n → Field N → ℂ) (x : Fin n → Site N) :
    productAt A = scatter (fun j => pivot N-x j) (fun j => shiftedTo (x j) (A j)) := by
  funext U
  simp only [productAt,scatter,shift_back]

lemma WideProducts.all (q : WideProducts r β k N n B)
    (a : ∀ j, Box r (shiftedTo (x j) (A j))) :
    ‖expectation β k (productAt A)‖ ≤ baseBound n B := by
  rw [productAt_eq A x]
  simpa [baseBound] using q (fun j => pivot N-x j) _ a (fun _ => 0)
    (fun _ => le_rfl) (fun _ U _ => cost_pos _ U)

lemma WideProducts.hot (q : WideProducts r β k N n B)
    (a : ∀ j, Box r (shiftedTo (x j) (A j))) (p : Fin n) (g : 0 ≤ v)
    (d : Rare r v (shiftedTo (x p) (A p))) :
    ‖expectation β k (productAt A)‖ ≤ jointPrice n B β v := by
  let c := fun j => if j = p then v else 0
  have z (j) : Rare r (c j) (shiftedTo (x j) (A j)) := by
    by_cases e : j = p
    · simpa [e,c] using d
    intro U _
    simpa [c,e] using cost_pos r U
  rw [productAt_eq A x]
  simpa [c,jointPrice] using q (fun j => pivot N-x j) _ a c
    (fun j => by unfold c; split <;> simp [g]) z

end YMCS.Marked.Shell.LocalPhase
end
