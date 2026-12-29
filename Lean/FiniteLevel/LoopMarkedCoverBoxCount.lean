import LoopMarkedCoverBoxInjective
/-!
# A single square consumes only two projected slots per coordinate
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

variable (x y : Site N) (j q z : Axis) (a : ℕ)
    (diff : j ≠ q) (p : 0 < a) (hj : 2*a ≤ (N j).val) (hq : 2*a ≤ (N q).val)
variable (r s : Fin (squareLoop x j q a).word.length)

include diff hj hq in
lemma square_multi :
    Multiplicity (Panel.single (squareLoop x j q a)).origin
      (fun k => directionAt j q a k.val) 2 := by
  intro t u
  let f := fun r : Fin (squareLoop x j q a).word.length => halfCode a r.val
  norm_cast
  apply le_trans _ (show (univ : Finset (Fin 2)).card ≤ 2 by simp)
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro r hr s hs h
  simp only [mem_coe,hitsAxis,mem_filter,mem_univ,true_and] at hr hs
  apply recover_edge x j q a diff hj hq r s (hr.1.trans hs.1.symm) h
  rw [hr.1]
  exact hr.2.trans hs.2.symm

#print axioms square_multi
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

