import CloverShellTailFiber
/-! The discrepancy sent on to the next grid and the discrepancy charged at rejection use complementary weights. -/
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

def total (Y : Field N → ℂ) := ∫ U, ‖Y U‖ ∂prior N

lemma event_pos (f : Comparison.Test N) (Y : Field N → ℂ) : 0 ≤ eventCost f Y :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (f.lo _)

lemma total_pos (Y : Field N → ℂ) : 0 ≤ total Y :=
  integral_nonneg fun _ => norm_nonneg _

lemma step_total (a : Cut l M) (hs : 0 ≤ s₀) (h : Integrable Y₀ (prior _)) :
    (∫ V, a.applyK s₀ (fun U => ‖Y₀ U‖) V ∂prior M) =
      eventCost (Comparison.Test.back a hs (Comparison.Test.sure M)) Y₀ := by
  have e := Comparison.Test.adjoint a (Comparison.Test.sure M) hs h.norm
  simp only [Comparison.Test.sure,one_mul,smul_eq_mul] at e
  rw [e]
  simp only [eventCost,Comparison.Test.sure,mul_comm]

lemma back_total (a : Cut l M) (hs : 0 ≤ s₀) (h : Integrable Y₀ (prior _)) :
    eventCost (Comparison.Test.back a hs (Comparison.Test.sure M)) Y₀ +
      eventCost (a.fail hs) Y₀ = total Y₀ := by
  unfold eventCost total
  rw [← integral_add ((Comparison.Test.back a hs _).weight h.norm) ((a.fail hs).weight h.norm)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [a.complement hs]
  ring

end MarkFlow

end YMCS.Marked.Shell
end
