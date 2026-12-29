import LoopMarkedBaseJoint
/-!
# Uniform connected estimate around two arbitrary stationary unit contractions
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

variable {x y z X Y : ℂ} {P Q : ℝ}
    (u : ‖X‖ ≤ 1) (r₀ : ‖Y‖ ≤ 1)
    (a : ‖x-X‖ ≤ Real.exp P - 1)
    (f : ‖y-Y‖ ≤ Real.exp Q - 1)
    (h : ‖z-X*Y‖ ≤ Real.exp (P+Q) - 1)

include u a in
lemma adjust_norm : ‖x‖ ≤ Real.exp P := by
  linarith only [u,a,norm_sub_norm_le x X]

include u r₀ a f in
lemma multiply_errors : ‖x*y - X*Y‖ ≤ Real.exp (P+Q)-1 := by
  rw [show x*y-X*Y = (x-X)*y+X*(y-Y) by ring,Real.exp_add]
  have b := norm_add_le ((x-X)*y) (X*(y-Y))
  rw [norm_mul,norm_mul] at b
  have k := mul_le_mul a (adjust_norm r₀ f) (norm_nonneg _) ((norm_nonneg _).trans a)
  have w := (mul_le_of_le_one_left (norm_nonneg _) u).trans f
  linarith only [b,k,w]

include u r₀ a f h in
theorem subtract_errors : ‖z-x*y‖ ≤ 2 * (Real.exp (P+Q)-1) := by
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (X*Y) _).trans
    (add_le_add h ((norm_sub_rev _ _).le.trans (multiply_errors u r₀ a f)))

#print axioms adjust_norm
#print axioms multiply_errors
#print axioms subtract_errors
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

