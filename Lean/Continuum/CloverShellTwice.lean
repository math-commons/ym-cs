import CloverShellSaving
/-! Control the pure squared norm of any shifted product by the logarithm-free moment at twice the degree. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}

lemma duplicate (β : ℝ) (p : Fin n → Label) (x : Fin n → Site N) (d : Fin n → ℂ) :
    power β (shifted β p x d) =
      variationOf β 0 (fun U =>
        ‖shifted β (Fin.append p p) (Fin.append x x) (Fin.append d d) U‖) := by
  simp only [power,Replicas.square,variationOf,pure_weight,shifted,Fin.prod_univ_add,
    Fin.append_left,Fin.append_right,norm_mul,sq]

theorem double_cost (g : 0 < β) (t : FaceControl N β 0 C) (v : 0 ≤ B) (hn : 1 ≤ n)
    (p : Fin n → Label) (x : Fin n → Site N) (d : Fin n → ℂ) (b : ∀ i, ‖d i‖ ≤ B) :
    power β (shifted β p x d) ≤ momentBound 1 B C (n+n) := by
  have e (i : Fin (n+n)) : ‖Fin.append d d i‖ ≤ B := by
    refine Fin.addCases ?_ ?_ i
    · intro j; rw [Fin.append_left]; exact b j
    intro j; rw [Fin.append_right]; exact b j
  rw [duplicate]
  simpa only [ratio_zero _ g.le] using moment_bound g t v (show 1 ≤ n+n by omega)
    (Fin.append p p) (Fin.append x x) (Fin.append d d) e

lemma cost_Y (g : 0 < β) (t : FaceControl N β 0 C) (x : Site N) (p : Label) :
    power β (fun U => Y β U x p) ≤ momentBound 1 0 C 2 := by
  have l := double_cost (n:=1) g t (le_refl 0) le_rfl (fun _ => p)
    (fun _ => x) (fun _ => 0) (fun _ => (norm_zero : ‖(0:ℂ)‖ = 0).le)
  unfold shifted at l
  simp only [Fintype.prod_unique,sub_zero] at l
  exact l

end YMCS.Marked.Shell
end
