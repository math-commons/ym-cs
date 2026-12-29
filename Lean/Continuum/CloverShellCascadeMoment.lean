import CloverShellCascadeMixed
/-! A spatial bound for every nonempty set of conditionally centered clovers. -/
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

theorem moment_cluster (h : Located D τ B ε k c K r) (z : 0 < K)
    (f : flat (radius B) V) (S : Finset I) (x : I → Site (fine l M)) (a : I → Torus.Label)
    (o : S.Nonempty) {L : ℝ}
    (s : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → L ≤ dist (locate (x i)) (locate (x j))) :
    ‖momentAt D τ B k V S x a‖ ≤
      (2*(factor l K 1*(B^ε)^2))^S.card * Real.exp (r*6) * Real.exp (-(r*L)) := by
  obtain ⟨i,u⟩ := o
  have e := mixed_cluster h z f (x i) (a i) (S.erase i) x a
    (L := L) (fun j w => s j (mem_erase.mp w).2 i u (mem_erase.mp w).1)
  rw [card_erase_add_one u] at e
  unfold momentAt
  simp_rw [← mul_prod_erase S _ u]
  exact e

end
end YMCS.Torus.Vacuum.Comparison
