import CloverShellCascadeChange
/-! Comparison with the product of signed conditional means on the full original integral. -/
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

variable (S : Finset I) (x : I → Site (fine l M)) (a : I → Torus.Label) (z : I → ℂ)

def shiftSignal (D : Window l M) (τ B : ℝ) (p : 0 ≤ B/τ) (k : ℤ) (t : ℝ) :=
  routed D τ B p k (resWord S x a z (l.val*B) t)
    (fun V => ∏ i ∈ S, shifts x a z D τ B k V i / (t:ℂ)^3)

theorem global_bound (h : Located D τ B ε k c K r) (g : 0 < K)
    (p : 0 ≤ B/τ) (e : 0 ≤ ε) (u : 1 ≤ B) (b : 0 ≤ H) (w : ∀ i ∈ S, ‖z i‖ ≤ H)
    {L : ℝ} (s : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → L ≤ dist (locate (x i)) (locate (x j)))
    (t : ℝ) (v : 0 < t) :
    ‖expectation (l.val*B) k (resWord S x a z (l.val*B) t) -
      shiftSignal S x a z D τ B p k t‖ ≤
      outRatio D τ B k * (highFee l S.card K H ε r L B / (t^3)^S.card) := by
  apply routed_change h p
  · exact continuous_finsetProd _ fun _ _ =>
      ((Y_continuous _ _ _).sub continuous_const).div_const _
  · exact Finset.measurable_prod _ fun i _ =>
      ((mu_meas D τ B k (x i) (a i)).sub measurable_const).div_const _
  intro V f
  rw [rescaled_word,norm_div,norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg v.le]
  exact div_le_div_of_nonneg_right (high_bound S x a z h g f p e u b w s) (by positivity)

end
end YMCS.Torus.Vacuum.Comparison
