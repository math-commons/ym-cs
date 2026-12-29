import CloverShellBlockGridSelect
/-! Measure each rejected signed density after the preceding integrations. No absolute value is taken inside those integrations. -/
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

def eventCost (f : Comparison.Test N) (T : Field N → ℂ) :=
  ∫ U, ‖T U‖ * f.w U ∂prior N

lemma event_bound (f : Comparison.Test N) (T : Field N → ℂ) :
    ‖∫ U, f.w U • T U ∂prior N‖ ≤ eventCost f T := by
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  exact Eventually.of_forall fun U => by
    simp only [norm_smul,Real.norm_of_nonneg (f.lo U),mul_comm]

lemma step_loss {s : ℝ} (c : Cut l M) (hs : 0 ≤ s)
    {S : Field (Torus.Cells.fine l M) → ℂ} (h : Integrable S (prior _)) :
    ‖(∫ U, S U ∂prior _) - ∫ V, c.applyK s S V ∂prior M‖ ≤ eventCost (c.fail hs) S := by
  let Y : Laws (Torus.Cells.fine l M) :=
    ⟨S,fun _ => 0,fun _ => 0,h,integrable_zero _ _ _,integrable_zero _ _ _⟩
  change ‖Y.trace - (Y.out c hs).trace‖ ≤ _
  rw [Cut.rejection]
  exact event_bound _ S

lemma terminal_loss (t : ℝ) (h : Integrable T (prior N)) :
    ‖(∫ U, T U ∂prior N) - ∫ U in Laws.flatSet N t, T U ∂prior N‖ ≤
      eventCost (Forest.exterior N t) T := by
  refine le_trans (le_of_eq (congrArg norm ?_)) (event_bound _ T)
  rw [← integral_indicator (Laws.visible N t),← integral_sub h (h.indicator (Laws.visible N t))]
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  by_cases b : Forest.flat t U <;>
    simp [Laws.flatSet,Forest.exterior,Comparison.Test.restrict,Comparison.Test.sure,b]
end MarkFlow

end YMCS.Marked.Shell
end
