import CloverShellCascadeDistance
/-! Uniform macroscopic separation in lattice units for all lifts and moving grids. -/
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

open YMCS.Marked YMCS.Marked.Stencil YMCS.Marked.Shell
variable {N : Shape}

open YMCS.Marked.Replicas

theorem path_floor {X : Samples n} (h : X ∈ separated n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ o : Observation 1 n in approach fieldNode X,
      ∀ i j : Fin n, i ≠ j → δ * beta 1 o.grid.a ≤
        dist (locate (o.node i)) (locate (o.node j)) := by
  obtain ⟨η,d,u⟩ := positive_spacing h
  obtain ⟨v,g,b⟩ := floor_limit h.1 (grid_tends X)
  refine ⟨8*η*v,by positivity,?_⟩
  filter_upwards [spaced_far u d,b] with o a f i j e
  by_contra! t
  refine a i j e (path_near _ _ fun w => t.le.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (f w) (by positivity)

end
end YMCS.Torus.Vacuum.Comparison
