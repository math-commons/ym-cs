import CloverShellTailCompare
/-! Integrate the three tests against a propagated complex insertion. Use the absolute value after all earlier flat restrictions. -/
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

lemma cost_mono {x y z : Comparison.Test N} (h : Integrable T (prior N))
    (v : ∀ U, f.w U ≤ x.w U + (y.w U + z.w U)) :
    eventCost f T ≤ eventCost x T + (eventCost y T + eventCost z T) := by
  have k : Integrable (fun U => ‖T U‖ * y.w U + ‖T U‖ * z.w U) (prior N) :=
    (y.weight h.norm).add (z.weight h.norm)
  unfold eventCost
  rw [← integral_add (y.weight h.norm) (z.weight h.norm),
    ← integral_add (x.weight h.norm) k]
  refine integral_mono (f.weight h.norm)
    ((x.weight h.norm).add k) fun U => ?_
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (v U) (norm_nonneg (T U))

lemma mask_cost {s : ℝ} (c : Cut l M) (hs : 0 ≤ s) (t : ℝ)
    {X : Field (Torus.Cells.fine l M) → ℂ} (h : Integrable X (prior _)) :
    eventCost ((maskCut c t).fail hs) X ≤
      eventCost (Gate.before.test t c hs) X +
      (eventCost (Gate.reject.test t c hs) X + eventCost (Gate.after.test t c hs) X) :=
  cost_mono h (mask_le c hs t)

end MarkFlow

end YMCS.Marked.Shell
end
