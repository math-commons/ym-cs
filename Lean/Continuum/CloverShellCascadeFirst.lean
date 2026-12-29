import CloverShellCascadeReturn
import CloverShellCascadeChoice
/-! The real diagonal observable on each admissible mesh including the original reference subtraction. -/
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

open YMCS.Marked.Cyclic

lemma route_one (h : Located D τ B ε k c K r) (p : 0 ≤ B/τ)
    (y : Site (fine l M)) (a : Torus.Label) (m : ℕ+) (t : ℝ) :
    expectation (l.val*B) k (Q t (l.val*B) k m a y) =
      routed D τ B p k (Q t (l.val*B) k m a y)
        (fun V => (muAt D τ B k V y a - Torus.center (l.val*B) k m a)/(t:ℂ)^3) := by
  rw [split_window (F := Q t (l.val*B) k m a y) h p (((Y_continuous _ _ _).sub continuous_const).div_const _)]
  unfold routed
  congr 3
  funext V
  by_cases e : V ∈ Laws.flatSet M (radius B)
  · obtain ⟨g,U,Z,b,_⟩ := h V e
    simp only [kept,Set.indicator_of_mem e,rescaled_one p b.1]
  simp only [kept,Set.indicator_of_notMem e]

lemma FirstStep.first (d : FirstStep l τ k K r ε c q) (p : 0 ≤ cooling l q / τ) :
    (firstReal k q : ℂ) =
      routed d.win τ (cooling l q) p k
        (Q q.a (beta 1 q.a) k q.ref (diag 0) 0)
        (fun V => (muAt d.win τ (cooling l q) k V 0 (diag 0) -
          Torus.center (beta 1 q.a) k q.ref (diag 0))/(q.a:ℂ)^3) := by
  have t := route_one d.located p 0 (diag 0) q.ref q.a
  rw [cooling_eq] at t
  rw [← diagonal_read,diagonalMark,d.shape]
  exact t

end
end YMCS.Torus.Vacuum.Comparison
