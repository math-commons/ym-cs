import CloverShellInteriorProtect
/-! Apply the uniform estimate to the signed integral with any continuous insertion. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}
open Real
variable {P : ℝ}
variable {rule : Protection}
theorem Route.core_total (z : Protection) (a : Route p n F W I J A) (hl : 2 ≤ l.val) (d : 1 ≤ P)
    (x : Tube p m₀ P F M) (h : Integrable T (prior N)) (v : 0 < C)
    (u : ∀ U, ‖T U‖ ≤ ‖W.a U‖ * C) :
    layerCost (A.protectedBy z F) (radius F) T ≤ 3 * (exp (-(P*log F)) * W.reference * C) := by
  obtain ⟨g,w,_⟩ := a.forward.original
  have t := marked_cost w g (a.protected_fits z) h v u (smaller_event (x.1.end_test a.forward) (show P*log F ≤ (P+1)*log F by
    linarith only [log_nonneg x.1.start.le]))
  refine (add_le_add (a.local_loss hl d x h v u z) t).trans_eq ?_
  ring

def coreRead (z₀ : Protection) (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) (T : Field q.sides → ℂ) :=
  if h : ∃ A, Available p m₀ ρ θ q A then
    let F := beta 1 (parentAt l θ q).a
    capture (h.choose.protectedBy z₀ F) (radius F) (fun U => density (beta 1 q.a) k U * T U) / num q k
  else 0

lemma core_bound (z₀ : Protection) (y : ∃ A, Available p m₀ ρ θ q A) (hl : 2 ≤ l.val) (d : 1 ≤ P)
    (b : Tube p m₀ P (beta 1 (parentAt l θ q).a) (parentAt l θ q).sides)
    (v : 0 < C) (h : Continuous T₁) (u : ∀ U, ‖T₁ U‖ ≤ C) :
    ‖weightedErr k q (coreRead z₀ p m₀ ρ θ) T₁‖ ≤
      3 * (exp (-(P*log (beta 1 (parentAt l θ q).a))) * C) := by
  obtain ⟨J,t⟩ := y.choose_spec.2
  obtain ⟨I,z⟩ := t.linked
  have o := inserted_int (beta 1 q.a) k h
  have a := z.core_total z₀ hl d b o v (fun U => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (u U) (norm_nonneg _))
  have e := Laws.reference_pos z.forward.original.2.1
  simp only [weightedErr,coreRead,dif_pos y,expectation, num, ← sub_div,
    div_mul_cancel₀ _ (show Z q.sides (beta 1 q.a) k ≠ 0 from grid_nz k q),
    norm_div,Complex.norm_real,Real.norm_of_nonneg e.le]
  rw [div_le_iff₀ e]
  exact ((layer_bound _ _ o).trans a).trans_eq (by ring)
end MarkFlow

end YMCS.Marked.Shell
end
