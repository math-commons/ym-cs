import LoopMarkedCoverBoxFlat
/-!
# A square based at positive links is a bounded-distortion cyclic trace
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


def turnX (a k : ℕ) :=
  if k < a then k else if k < 2*a then a else if k < 3*a then 3*a-1-k else 0

def turnY (a k : ℕ) :=
  if k < a then 0 else if k < 2*a then k-a else if k < 3*a then a else 4*a-1-k

def travel (a j k : ℕ) :=
  width1 (turnX a j) (turnX a k) + width1 (turnY a j) (turnY a k)

lemma turn_small (a k : ℕ) : turnX a k ≤ a ∧ turnY a k ≤ a := by
  unfold turnX turnY
  split_ifs <;> omega

set_option maxHeartbeats 900000 in
lemma chord (a j k : ℕ) (x : j < 4*a) (y : k < 4*a) :
    travel a j k ≤ span (4*a) j k + 2 ∧
    span (4*a) j k ≤ 2 * travel a j k + 2 := by
  unfold span travel width1 turnX turnY
  split_ifs <;> omega

#print axioms travel
#print axioms turn_small
#print axioms chord
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

