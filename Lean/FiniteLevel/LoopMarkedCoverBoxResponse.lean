import LoopMarkedCoverBoxTriplet
/-!
# Actual signed quotient bound for two translated contractible squares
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

set_option maxHeartbeats 500000 in
include diff p hj hq sj sq t₀ p₁ sep ready g po hb lrg rp out in
theorem square_response (v : AngleSlot M → ℝ) (z₀ : ‖v‖ ≤ b)
    (r : ceiling (4*a) i d s δ w₁ β₀ (creditAt σ α) ‖v‖ < Real.log 2) :
    let A := Panel.single (squareLoop x j q a)
    let B := Panel.single (squareLoop y j q a)
    U (A.mark (Laws.start N β₀ k).a) (expPoint t v) ≠ 0 ∧
    U (B.mark (Laws.start N β₀ k).a) (expPoint t v) ≠ 0 ∧
    J (expPoint t v) ≠ 0 ∧
    ‖relative A π₁ B v - 1‖ ≤ spreadCost (ceiling (4*a) i d s δ w₁ β₀ (creditAt σ α) ‖v‖)
      (ceiling (4*a) i d s δ w₁ β₀ (creditAt σ α) ‖v‖) := by
  obtain ⟨w,t⟩ := square_triple π₁ x y j q z a diff p hj hq sj sq t₀ p₁ sep
    ready g po hb lrg rp out
  have c := Triplet.relative_close (Panel.single (squareLoop x j q a)) π₁ (Panel.single (squareLoop y j q a)) v z₀ ready.cut circle circle w
    (identity_single _) (identity_single _) t
    (by rw [side_length]; exact r) (by rw [side_length]; exact r)
  obtain ⟨_,_,_,A,B,_⟩ := t
  have u := Control.nonzero (Panel.single (squareLoop x j q a)) π₁ (Panel.repeatCode d _) circle A v z₀ (identity_single _) (by rw [side_length]; exact r)
  have u' := Control.nonzero (Panel.single (squareLoop y j q a)) π₁ (Panel.repeatCode d _) circle B v z₀ (identity_single _) (by rw [side_length]; exact r)
  obtain ⟨_,_,_,_,_,_,_,y⟩ := A
  exact ⟨u,u',(y v z₀).1,by simpa only [side_length] using c⟩

#print axioms square_response
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

