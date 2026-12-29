import LoopMarkedBaseConnected
/-!
# The conditional prediction for an actual translated square pair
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
    (sj : z ≠ j) (sq : z ≠ q) (t₀ : 0 < σ) {α : ℝ}
    (p₁ : 0 < α) (sep : α ≤ σ * ((y z-x z).valMinAbs.natAbs:ℝ) / (l.val:ℝ)^i)
    (ready : Ready s δ β) (g : 0 ≤ w₁) (po : 0 < b) (hb : b ≤ 1)
    (lrg : 2 ≤ l.val) (rp : Room s δ w₁ β d (σ/2) (offset (2*σ) (σ/2) σ) 4 i)
    (out : Available π₁ d 4 w₁)

set_option maxHeartbeats 600000 in
include diff p hj hq sj sq t₀ p₁ sep ready g po hb lrg rp out in
theorem square_prediction :
    Prediction (Panel.single (squareLoop x j q a)) π₁ (Panel.single (squareLoop y j q a))
      (excess s δ w₁ d (σ/2) (offset (2*σ) (σ/2) σ) 4 (creditAt σ α)) := by
  haveI nz (x : Site N) : NeZero (squareLoop x j q a).word.length := ⟨by
    rw [side_length]
    omega⟩
  rw [show (4:ℝ) = 2+2 by norm_num] at rp out ⊢
  exact compare (Panel.single (squareLoop x j q a)) π₁ (Panel.single (squareLoop y j q a)) circle circle (square_reach x j q a diff hj hq σ t₀.le)
    (square_reach y j q a diff hj hq σ t₀.le)
    (fun _ _ => trivial) (fun _ _ => trivial) (by linarith) g ready po hb lrg (by positivity)
    zero_le_two zero_le_two (square_multi x j q a diff hj hq) (square_multi y j q a diff hj hq)
    (single_valid _) (single_valid _) (square_across x y j q z a sj sq t₀ p₁ sep) rp out

#print axioms square_prediction
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

