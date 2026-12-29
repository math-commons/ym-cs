import LoopMarkedCoverCircleArc
/-!
# Exact cyclic distance per torus coordinate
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

lemma span_eq {k : ℕ} [NeZero k] {x y : ℕ} (a : x < k) (b : y < k) :
    ((x - (y : ZMod k)).valMinAbs.natAbs) = span k x y := by
  have c := ZMod.val_natCast_of_lt a
  have d := ZMod.val_natCast_of_lt b
  rcases le_total x y with h|h
  · rw [← neg_sub,ZMod.natAbs_valMinAbs_neg,ZMod.valMinAbs_natAbs_eq_min,
      ZMod.val_sub (by rwa [c,d]),c,d,span]
    omega
  rw [ZMod.valMinAbs_natAbs_eq_min,ZMod.val_sub (by rwa [c,d]),c,d,span]
  omega

lemma gap_eq (x y : Site N) :
    gap x y = ∑ j : Axis, ((y j - x j).valMinAbs.natAbs:ℝ) := by
  change |(1:ℝ)| * Ward.Path.length x y = _
  rw [abs_one,one_mul]
  simp only [Ward.Path.length,Ward.Path.offset]
  apply sum_congr rfl
  intro j _
  rw [← neg_sub,ZMod.natAbs_valMinAbs_neg]

lemma gap_axis (x y : Site N) (j : Axis) :
    ((y j - x j).valMinAbs.natAbs:ℝ) ≤ gap x y := by
  rw [gap_eq]
  exact single_le_sum (f:=fun i => ((y i - x i).valMinAbs.natAbs:ℝ))
    (fun _ _ => by positivity) (mem_univ j)

#print axioms span_eq
#print axioms gap_eq
#print axioms gap_axis
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

