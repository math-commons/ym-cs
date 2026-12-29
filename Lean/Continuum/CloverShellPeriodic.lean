import CloverShellChess
/-! Pass the full array inequality to the exact pure and paired regulated probabilities. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open YMCS.StripPrice YMCS.StripPrice.Cut
open Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open Torus.Bridge.Chart
variable {i r j : ℕ} {f : Probe}
open Torus.Vacuum Torus.Vacuum.Forest
variable {w : Field N → ℝ} {s T : ℝ} {d : Axis}

def onBoard (w : Field N → ℝ) (f : Probe) := avg w (fun U => f.f (input U))

lemma fraction_limit (p : 0 ≤ β) (k : ℤ) (r i : ℕ) (f : Probe) :
    Tendsto (fun j => fraction β k j r i f) atTop
      (𝓝 (onBoard (N:=board r i) (paired β k) f)) := by
  rw [onBoard,avg_eq]
  exact (raw_limit p k (query (board r i) f)).div (partition_limit p k _)
    (Laws.actual_positive _ β k).2.ne'

theorem periodic_pair (p : 0 ≤ β) (k : ℤ) (h : 0 < i) (z : ∀ d, block r d f) :
    onBoard (N:=board r i) (paired β k) f ^ ((2*i)^3) ≤
      onBoard (N:=board r i) (paired β k) (fill r i f) :=
  le_of_tendsto_of_tendsto ((fraction_limit p k r i f).pow _)
    (fraction_limit p k r i _) (.of_forall fun j => chess p k j h z)

theorem periodic_pure (p : 0 ≤ β) (h : 0 < i) (z : ∀ d, block r d f) :
    onBoard (N:=board r i) (Torus.gauge β) f ^ ((2*i)^3) ≤
      onBoard (N:=board r i) (Torus.gauge β) (fill r i f) := by
  have e : paired (N:=board r i) β 0 = Torus.gauge β := by
    funext U
    simp [paired,determinant]
  rw [← e]
  exact periodic_pair p 0 h z

end YMCS.Marked.Shell
end
