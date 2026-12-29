import WilsonLagCost
/-!
# Uniform price through contact on a physical square pair at every positive depth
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
    (sj : z ≠ j) (sq : z ≠ q) (t₀ : 0 < σ) {u I : ℕ} {θ : ℝ}
    (inside : u < (N z).val) (sep : u ≤ (y z-x z).valMinAbs.natAbs)
    (ready : Ready s δ β) (g : 0 ≤ w₁) (po : 0 < b) (hb : b ≤ 1)
    (lrg : 2 ≤ l.val)
    (rp : I ≤ i → Room s δ w₁ β d (σ/2) (offset (2*σ) (σ/2) σ) 4 i)
    (out : Available π₁ d 4 w₁)
    (price : Ceiling (4*a+4*a) s δ w₁ β₀ d σ I θ) (pos : 0 ≤ θ) (he : 1 ≤ β)

set_option maxHeartbeats 700000 in
include diff p hj hq sj sq t₀ inside sep ready g po hb lrg rp out price pos he in
theorem every_square (live : 0 < i) (v : AngleSlot M → ℝ) (tv : ‖v‖ ≤ b) :
    J (expPoint t v) ≠ 0 ∧
    ‖jointRatio (Panel.single (squareLoop x j q a)) π₁ (Panel.single (squareLoop y j q a)) v‖ ≤
      Real.exp (lagLog θ (N z).val u) := by
  have live₀ : 0 < β₀ := by
    have f := zero_lt_one.trans_le he
    rw [← π₁.scales]
    positivity
  by_cases late : I ≤ i
  · obtain ⟨a,z⟩ := square_lag π₁ x y j q z a diff p hj hq sj sq t₀ (large_side π₁ z)
      inside sep ready g po hb lrg (rp late) out v tv
    exact ⟨a,z.trans (price.bound inside g ready.cut live₀ he (tv.trans hb))⟩
  haveI nz (x : Site N) : NeZero (squareLoop x j q a).word.length := ⟨by
    rw [side_length]
    omega⟩
  have one (x : Site N) :=
    out _ (Panel.single (squareLoop x j q a)) (single_valid _)
      (fun k => directionAt j q a k.val)
      (fun b v => (square_multi x j q a diff hj hq b v).trans (by norm_num))
  have m := combine_count _ _ (square_multi x j q a diff hj hq) (square_multi y j q a diff hj hq)
  rw [show (2:ℝ)+2 = 4 by norm_num] at m
  have a₀ := out _ _ (combine_valid _ _ (single_valid _) (single_valid _)) _ m
  obtain ⟨a₁,w⟩ := short_pair _ π₁ _ ready g live hb (not_le.mp late).le he
    (one x) (one y) a₀ v tv
  simp only [side_length] at w
  exact ⟨a₁,w.trans (Real.exp_le_exp.mpr ((price.early live₀).trans (lag_le pos inside)))⟩

#print axioms every_square
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
