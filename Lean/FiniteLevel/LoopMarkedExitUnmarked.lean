import LoopMarkedExitSquare
/-!
# Price of restricting the normalizing integral on the same plan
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

open Combined.Axial

theorem unmarked_error :
    ‖YMCS.Torus.Z N β₀ k - totalIntegral (clip t b i J)‖ ≤ accrued 0 π₁ := by
  induction π₁ with
  | start =>
    change ‖YMCS.Torus.Z N β₀ k - YMCS.Torus.Z N β₀ k‖ ≤ 0
    simp
  | @next j M β ε A G B E J U W old he sq h move read ih =>
    have adm := invariant old
    have r := pass_clip adm move.returns h j
    have f := clip_admitted adm t b j
    have y := first_failure (restrictTo W t b).cut h f f (K:=1)
      (fun V => by rw [one_mul])
    rw [accrued,Real.exp_zero,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (totalIntegral (clip t b j J)) _).trans
      (add_le_add ih ?_)
    change ‖totalIntegral (clip t b j J) -
        totalIntegral (clip t b (j+1) (W.cut.applyK (heat τ ε) J))‖ ≤ _
    rw [r]
    rwa [one_mul] at y

#print axioms unmarked_error
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

