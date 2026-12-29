import WilsonPairAll
/-!
# Addition of the two within-trace charge increments on one history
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
variable {Y : Field (fine l M) → ℂ} {V : (Field N → ℂ) → Field (fine l M) → ℂ}
    {W : Comparison.Window l M}
    (old : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i (fine l M) β Y V)
    (he : 0 < ε) (sq : β*ε^2 = l.val) (h : 0 ≤ heat τ ε)
    (move : Move s₀ s R K t b ε δ B E W)
    (read : Channel s B E Y b ε δ ξ Z μ₁ H₁ hσ)


variable (x y : Site N) (j q : Axis) (a : ℕ)
    (diff : j ≠ q) (p : 0 < a) (hj : 2*a ≤ (N j).val) (hq : 2*a ≤ (N q).val)
    (ready : Ready s δ (β/l.val)) (g : 0 ≤ w₁)
    (out : Available (Plan.next old he sq h move read) d 4 w₁)

include diff p hj hq ready g out in
theorem increase :
    let C := Panel.single (squareLoop x j q a)
    let D := Panel.single (squareLoop y j q a)
    jointRate C (Plan.next old he sq h move read) D ≤ jointRate C old D +
      feePerLayer s δ β₀ w₁ (4*a+4*a) := by
  haveI nz (x : Site N) : NeZero (squareLoop x j q a).word.length := ⟨by
    rw [side_length]
    omega⟩
  have one (x : Site N) :=
    out _ (Panel.single (squareLoop x j q a)) (single_valid _)
      (fun k => directionAt j q a k.val)
      (fun b v => (square_multi x j q a diff hj hq b v).trans (by norm_num))
  have rise (x : Site N) :
      selfRate (Panel.single (squareLoop x j q a)) (Plan.next old he sq h move read) ≤
      selfRate (Panel.single (squareLoop x j q a)) old + feePerLayer s δ β₀ w₁ (4*a) := by
    obtain ⟨_,_,_,_,f,_⟩ := one x
    obtain ⟨_,z⟩ := extract _ (Plan.next old he sq h move read) _ ready g f.2.1
    simpa only [side_length] using add_rate _ old he sq h move read z.1 ready.cut
  dsimp only [jointRate]
  rw [fee_add,add_add_add_comm]
  exact add_le_add (rise x) (rise y)

#print axioms increase
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
