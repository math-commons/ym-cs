import WSignalLag
/-!
# Separated uncut inputs at any lattice spacing and registered level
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
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace Signal
open YMCS.Curvature.Block
open scoped RealInnerProductSpace

open PairSum
open Panel
variable (x y : Site N) (j q : Axis) (a : ℕ)
    (diff : j ≠ q) (p : 0 < a) (hj : 2*a ≤ (N j).val) (hq : 2*a ≤ (N q).val)
    (t₀ : 0 < σ) {S r₀ : ℕ}
    (big : (l.val:ℝ)^i ≤ S) (inside : r₀ < S)
    (sep : Lag (Panel.single (squareLoop x j q a)) (Panel.single (squareLoop y j q a)) l i σ r₀)
    (ready : Ready s δ β) (g : 0 ≤ w₁) (po : 0 < b) (hb : b ≤ 1)
    (lrg : 2 ≤ l.val) {d : ℕ+}
    (rp : PairSum.Room s δ w₁ β d (σ/2) (PairSum.offset (2*σ) (σ/2) σ) 4 i)
    (out : PairSum.Available π₁ d 4 w₁)

include diff p hj hq t₀ big inside sep ready g po hb lrg rp out in

theorem square_gram : |gramAt π₁ x y j q a| ≤ cap a s δ β₀ w₁ σ S r₀ / 2 :=
  (square_judgement π₁ x y j q a diff p hj hq t₀ big inside sep ready g po hb lrg rp out).1

include diff p hj hq t₀ big inside sep ready g po hb lrg rp out in
theorem square_expansion {H₀ : ℝ}
    (p₀ : cap a s δ β₀ w₁ σ S r₀ ≤ H₀) (p₁ : PairSum.coefficient d * H₀ ≤ 1)
    (v : AngleSlot M → ℝ) (tv : ‖v‖ ≤ b) :
    J (expPoint t v) ≠ 0 ∧
    ‖jointRatio (Panel.single (squareLoop x j q a)) π₁ (Panel.single (squareLoop y j q a)) v -
        main (gramAt π₁ x y j q a)‖ ≤ fee a i d s δ w₁ β₀ β b σ H₀ := by
  have g₀ := (square_judgement π₁ x y j q a diff p hj hq t₀ big inside sep ready g po hb lrg rp out).2
    H₀ p₀ p₁ v tv
  simpa only [side_length,fee,gramAt] using! g₀

#print axioms square_gram
#print axioms square_expansion
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
