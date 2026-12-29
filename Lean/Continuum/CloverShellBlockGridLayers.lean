import CloverShellBlockGridEvent
/-! Telescope over the disjoint first failures and include the outside of the final chart only at the end. -/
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

def Channel.failures (T : Field N → ℂ) : {M : Shape} → Channel N M → ℝ
  | _, .stay => 0
  | _, .step before c hs =>
      Channel.failures T before + eventCost (c.fail hs) (before.send T)

lemma Channel.failure_bound (A : Channel N M) (h : Integrable T (prior N)) :
    ‖(∫ U, T U ∂prior N) - ∫ V, A.send T V ∂prior M‖ ≤ A.failures T := by
  induction A with
  | stay =>
    change ‖(∫ U, T U ∂prior N) - ∫ U, T U ∂prior N‖ ≤ 0
    rw [sub_self,norm_zero]
  | @step l M s before c hs ih =>
    exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ U, before.send T U ∂prior _) _).trans
      (add_le_add ih (step_loss c hs (before.send_int h)))

def layerCost (A : Channel N M) (t : ℝ) (T : Field N → ℂ) :=
  A.failures T + eventCost (Forest.exterior M t) (A.send T)

theorem layer_bound (A : Channel N M) (t : ℝ) (h : Integrable T (prior N)) :
    ‖(∫ U, T U ∂prior N) - capture A t T‖ ≤ layerCost A t T :=
  (norm_sub_le_norm_sub_add_norm_sub _ (∫ V, A.send T V ∂prior M) _).trans
    (add_le_add (A.failure_bound h) (terminal_loss t (A.send_int h)))
end MarkFlow

end YMCS.Marked.Shell
end
