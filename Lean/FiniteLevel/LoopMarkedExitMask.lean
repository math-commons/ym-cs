import LoopMarkedExitInside
/-!
# The exact marked trajectory uses the output-restricted window at every step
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
variable {ε : ℝ} {W : Comparison.Window l M} {F : Field (fine l M) → ℂ}
    (adm : Slice.Admitted F) (ret : Continuation.Returns E W t b ε δ) {u : ℝ} (hu : 0 ≤ u)

theorem no_output (W : Comparison.Window l M) (u : ℝ)
    (F : Field (fine l M) → ℂ) {V : Field M} (m : ¬ Reenters t b V) :
    (restrictTo W t b).cut.applyK u F V = 0 := by
  have n (X) : (restrictTo W t b).cut.accept X V = 0 := by
    simp only [Comparison.Window.cut,restrictTo,Set.indicator]
    split
    next w => exact (m w.2).elim
    rfl
  simp [Comparison.Cut.applyK,Comparison.Cut.K,n]

include adm ret hu in
theorem pass_clip (i : ℕ) :
    clip t b (i+1) (W.cut.applyK u F) =
      (restrictTo W t b).cut.applyK u (clip t b i F) := by
  funext V
  by_cases h : Reenters t b V
  · rw [clip_inside h,kept_orbit adm ret hu i h]
  rw [clip_outside h,no_output _ _ _ h]

#print axioms no_output
#print axioms pass_clip
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

