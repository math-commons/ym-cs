import WSignalDelivery
/-!
# The joint Gram signal for any separation certificate and both reflected orders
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

theorem square_judgement :
    Judgement π₁ (Panel.single (squareLoop x j q a)) (Panel.single (squareLoop y j q a)) d w₁
      (σ/2) (PairSum.offset (2*σ) (σ/2) σ) 4 (cap a s δ β₀ w₁ σ S r₀) := by
  haveI nz (x : Site N) : NeZero (squareLoop x j q a).word.length := ⟨by
    rw [side_length]
    omega⟩
  let C := Panel.single (squareLoop x j q a)
  let D := Panel.single (squareLoop y j q a)
  have cx := square_multi x j q a diff hj hq
  have cy := square_multi y j q a diff hj hq
  have c₁ := combine_count C D cx cy
  rw [show (2:ℝ)+2=4 by norm_num] at c₁
  have input (x : Site N) : ∃ P, Realized (Panel.single (squareLoop x j q a)) π₁ P := by
    have f := square_multi x j q a diff hj hq
    exact PairSum.observed _ π₁ g ready _ (out _ _ (single_valid _) _ (fun j n =>
      (f j n).trans (by norm_num)))
  obtain ⟨u,y₀,w₀,geo,t₁⟩ := lag_geometry C π₁ D circle circle
    (square_reach x j q a diff hj hq σ t₀.le)
    (square_reach y j q a diff hj hq σ t₀.le) (fun _ _ => trivial) (fun _ _ => trivial)
    (by linarith) lrg (by positivity) big inside sep
  refine delivery C π₁ D u w₀ rfl (input x) (input y) ready g po hb
    (by positivity) lrg c₁ (by norm_num) geo rp ?_
    (out _ _ (combine_valid _ _ (single_valid _) (single_valid _)) _ c₁)
  have t := lt_of_lt_of_le (gain_pos _ _) ready.active
  have v := row_nn s ready.cut (β₀:=β₀) (by rw [← π₁.scales]; positivity) g
  rw [cap,side_length]
  gcongr

#print axioms square_judgement
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
