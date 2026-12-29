import LoopMarkedExitDecay
/-!
# All rejected prefixes at once, with an exponentially small final remainder
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace PairSum
open Panel
open Ink (slot)
variable {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val)

variable {C₀ c step : ℝ}
    (p : 0 ≤ C₀) (u : 0 ≤ c) (lrg : 2 ≤ l.val)
    (time : 0 < β) (ok : 1+step ≤ c*β)
    (small : FailsAt C₀ c π₁)

lemma doubled (h : 0 < β/l.val) (lrg : 2 ≤ l.val) : 2*(β/l.val) ≤ β := by
  have a : (2:ℝ) ≤ l.val := by exact_mod_cast lrg
  have y := mul_le_mul_of_nonneg_right a h.le
  rwa [mul_div_cancel₀ _ (by positivity : (l.val:ℝ) ≠ 0)] at y

include p u lrg time ok small in
theorem cost_decay : accrued step π₁ ≤ C₀ * Real.exp (-(c*β)) := by
  induction π₁ with
  | start =>
    rw [accrued]
    positivity
  | @next j M β ε A G B E J U W old he sq h move read ih =>
    obtain ⟨v,y⟩ := small
    have g := doubled time lrg
    have k : β/l.val ≤ β := by linarith
    have z := ih (time.trans_le k) (ok.trans (mul_le_mul_of_nonneg_left k u)) v
    rw [accrued]
    exact (mul_le_mul_of_nonneg_left (add_le_add z y) (Real.exp_pos _).le).trans
      (outage_step p u g ok)

#print axioms doubled
#print axioms cost_decay
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

