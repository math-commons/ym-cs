import CloverShellCascadeFee
/-! The full signed error for an observation with the torus's own centering. -/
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

open YMCS.Marked.Replicas YMCS.Marked.Shell.Unpaired
open Slice.Continuation.Combined.Axial.RegularCover
variable {q : Mesh 1} {X : Samples n} {L θ : ℝ}

variable {o : Observation 1 n}

theorem FirstStep.estimate (d : FirstStep l τ k K r ε c o.grid) (a : Fin n → Torus.Label)
    (p : 0 ≤ cooling l o.grid/τ) (g : 0 < K) (e : 0 ≤ ε) (u : 1 ≤ cooling l o.grid)
    (b : 0 ≤ H) (w : Prepared l k H δ o) :
    ‖localRead k a o - d.signal (o := o) a p‖ ≤
      outRatio d.win τ (cooling l o.grid) k * stepFee l n K H ε r δ o.grid := by
  rw [read_transport d.shape]
  have t := global_bound univ (transferNodes d.shape o.node) a
    (fun i => target (beta 1 o.grid.a) k (a i) (o.node i)) d.located g p e u b
    (fun i _ => w.1 _ _) (L := δ*cooling l o.grid)
    (fun i _ j _ h => by rw [transfer_distance]; exact w.2 i j h) o.grid.a o.grid.pos
  rw [card_univ,Fintype.card_fin] at t
  exact t

end
end YMCS.Torus.Vacuum.Comparison
