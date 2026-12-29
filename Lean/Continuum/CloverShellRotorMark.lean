import CloverShellRotorFreeze
/-! Every true clover mark has weighted price at an anchor within its physical stencil. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Marked.Patch YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
open Slice.Continuation
variable {m H B : ℝ} {k : ℤ} {s : Scale l m H} {P : Parameters}
    {D₀ : RootIndex l M → HighSeries l M} {C : ℝ}
    {Z₀ : Form (Slice.bare l M τ Torus.energy V U)}

open scoped Matrix.Norms.L2Operator
variable {ρ d : ℝ} {hρ : 0 ≤ ρ} {a : Layer t}
    {B₀ E₀ : Branch l M β τ A} {J : Schur.Cov (fine l M)}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open YMCS.Marked.Shell.MarkFlow
variable {α : ℝ}

variable {I : Type*} {D₁ c : ℝ}


open Forest (Tall flat pay_log)
variable {δ : ℝ} {n : ℕ}

open YMCS.Ward.Path
variable {K : ℝ} {v : Site (fine l M) → ℝ} {y : Site (fine l M)} {b : ℝ}

variable [LinearOrder (Free l M)]

theorem marked_weight (h : SourceControl W k B ε c K r) (z : 0 < K)
    (u : Lip r v) (p : Real.exp (r*3) * v y ≤ b) (a : Torus.Label) :
    LocPrice (balls l M (B^ε)) univ (atFree v) b (observable W B y a)
      (factor l K 1 * (B^ε)^2) := by
  have t := weighted_mark_full (frozen_link W h z u p)
    h.center.law.2.2.1 (l.val*B) y a (h.center.small y)
  simp only [freeze_mark,mark_one l h.center.pos] at t
  exact t

end
end YMCS.Torus.Vacuum.Comparison
