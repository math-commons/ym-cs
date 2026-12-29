import CloverShellTailRows
/-! Every scale is covered on the same exact signed trajectory. -/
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
open YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ}

theorem Regime.all_events (r : Regime p m₀ ρ) (tr : Tracing p γ D P H₀) :
    ∃ V, 0 < V ∧ ∀ a, 0 < a → ∀ᶠ F : ℝ in atTop, ∀ M, WindowSize a V F M →
      ∀ n, ∃ J X, Produced p γ D P H₀ n M F J X ∧
        Proportional p J (Z (inputGrid l n M) (F*l.val^n) k) (terminalFactor l (slower l ρ) F) ∧
        FundPath p (slower l ρ) n F (Combined.Axial.source l k M F n) J := by
  obtain ⟨_,_,b⟩ := tr.budget
  obtain ⟨_,_,_,_,_,ready⟩ := (trial_equips tr.ready).ready_along r.base r.heat b
  obtain ⟨_,_,s,_,w⟩ := actual_window (by have := r.base; omega) r.heat b
  exact return_flexible_rows tr.ready w s ready r.base r.heat r.saving r.range
end MarkFlow

end YMCS.Marked.Shell
end

