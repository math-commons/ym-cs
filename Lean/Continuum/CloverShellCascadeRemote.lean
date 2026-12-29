import CloverShellCascadeCentered
/-! All other clovers share the small decreasing weight on a separated configuration. -/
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

variable [LinearOrder (Free l M)] {L : ℝ}

theorem remote_weight (h : SourceControl W k B ε c K r) (z : 0 < K)
    (S : Finset I) (x : I → Site (fine l M)) (a : I → Torus.Label)
    (j : ∀ i ∈ S, L ≤ dist (locate (x i)) (locate y)) :
    LocPrice (balls l M (B^ε)) univ (atFree (toward r y))
      (Real.exp (r*3)*Real.exp (-(r*L))) (centeredAt W k B ε S x a)
      ((2*(factor l K 1 * (B^ε)^2))^S.card) := by
  have m (i) (o : i ∈ S) : Real.exp (r*3) * toward r y (x i) ≤
      Real.exp (r*3)*Real.exp (-(r*L)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left (j i o) h.rate.le))) (Real.exp_pos _).le
  have u := LocPrice.product (u := fun i => remainderAt W k B ε (x i) (a i))
    (c := fun _ => 2*(factor l K 1*(B^ε)^2)) S (fun i e =>
      centered_weight W h z (toward_lip h.rate y) (m i e) (a i))
  rw [prod_const] at u
  exact u

end
end YMCS.Torus.Vacuum.Comparison
