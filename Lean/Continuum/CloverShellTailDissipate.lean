import CloverShellTailBalance
/-! The transport error pays for its own future rejections. Each new loss on the old law enters at most twice. -/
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
variable {Y : Field N → ℂ} {f : Comparison.Test N}
variable {X₀ Y₀ : Field (Torus.Cells.fine l M) → ℂ} {s₀ : ℝ}

lemma event_diff (f : Comparison.Test N) (x : Integrable T (prior N))
    (y : Integrable Y (prior N)) :
    eventCost f T ≤ eventCost f (Y - T) + eventCost f Y := by
  have h := event_triangle f x y
  have e : eventCost f (T - Y) = eventCost f (Y - T) := by
    apply integral_congr_ae
    refine Eventually.of_forall fun U => ?_
    simp only [Pi.sub_apply,norm_sub_rev (T U) (Y U)]
  rwa [e] at h

lemma mask_balance (c : Cut l M) (t : ℝ) (hs : 0 ≤ s₀)
    (x : Integrable X₀ (prior _)) (y : Integrable Y₀ (prior _)) :
    total (c.applyK s₀ Y₀ - (maskCut c t).applyK s₀ X₀) +
      eventCost ((maskCut c t).fail hs) X₀ ≤
    total (Y₀ - X₀) + 2 * eventCost ((maskCut c t).fail hs) Y₀ := by
  let a := maskCut c t
  have h := integral_mono ((c.int_apply hs y).sub (a.int_apply hs x)).norm
    ((a.int_apply hs (y.sub x).norm).add (a.reject.int_apply hs y.norm))
    (mask_fiber c t hs x y)
  change total (c.applyK s₀ Y₀ - a.applyK s₀ X₀) ≤
    ∫ V, a.applyK s₀ (fun U => ‖(Y₀-X₀) U‖) V +
      a.reject.applyK s₀ (fun U => ‖Y₀ U‖) V ∂prior M at h
  rw [integral_add (a.int_apply hs (y.sub x).norm) (a.reject.int_apply hs y.norm),
    step_total a hs (y.sub x),step_total a.reject hs y] at h
  refine (add_le_add h (event_diff (a.fail hs) x y)).trans ?_
  rw [← back_total a hs (y.sub x),Cut.fail]
  exact le_of_eq (by unfold a; ring)

end MarkFlow

end YMCS.Marked.Shell
end
