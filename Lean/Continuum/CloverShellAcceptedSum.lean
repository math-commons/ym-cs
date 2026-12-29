import CloverShellAcceptedIdentity
/-! Track cancellation of the signed excess through the full history. -/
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

lemma Channel.correction_gap (A : Channel N M) (W : Laws N) (d F : ℝ)
    (y : Measurable W.a) (h : Integrable T (prior N)) (v : Measurable T) :
    ‖A.signedLoss T - A.corrections d W T F‖ ≤ A.charged d W F := by
  induction A generalizing F with
  | stay => simp [Channel.signedLoss,Channel.corrections,Channel.charged]
  | @step l M s before c hs ih =>
    rw [Channel.signedLoss,Channel.corrections,Channel.charged,add_sub_add_comm]
    exact (norm_add_le ..).trans (add_le_add (ih _) (signedEvent_gap _ (Real.exp_pos _).le
      (before.send_int W.ia) (before.meas y) (before.send_int h) (before.meas v)))

lemma Channel.norm_corrections (A : Channel N M) (W : Laws N) (d F : ℝ)
    (T : Field N → ℂ) : ‖A.corrections d W T F‖ ≤ A.over d W T F := by
  induction A generalizing F with
  | stay => simp [Channel.corrections,Channel.over]
  | @step l M s before c hs ih =>
    rw [Channel.corrections,Channel.over]
    exact (norm_add_le ..).trans (add_le_add (ih _) (signedExcess_bound _ (Real.exp_pos _).le _ _))

end MarkFlow

end YMCS.Marked.Shell
end
