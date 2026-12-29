import LoopMarkedExitTotal
/-!
# Signed square criterion on every sufficiently late selected schedule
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
open YMCS.Marked.XJ.Match.Compatible
open Selection (budget_pos)
variable {p : Setup l τ k}
    {H₂ : ℝ} (room : Funds p Z μ₁ H₂)
    (P : Plan p.s₁ p.s₂ p.R p.K p.t p.c τ p.ε ξ Z μ₁ H₁ hσ N β₀ k i M β J U)
    (same : σ = rateOut p.s₂)
    (env : Envelope p.s₂ σ (tagCost d 4) (budget p H₁ H₂)) {I : ℕ}
    (pool : ∀ γ : ℝ, β ≤ γ → ∀ u : ℕ, I ≤ u →
      Range p.s₂ p.ε (budget p H₁ H₂) γ σ d u)
    (lrg : 2 ≤ l.val) (tb : 1 ≤ β)
    (x : Site N) (j q : Axis) (a : ℕ)
    (diff : j ≠ q) (live : 0 < a) (hj : 2*a ≤ (N j).val) (hq : 2*a ≤ (N q).val)

variable {bad : Set (Field M)} {η Z₀ : ℝ}
    (he : I ≤ i) (base : YMCS.Torus.Z N β₀ k = (Z₀:ℂ)) (pos : 0 < Z₀)
    (mass : (∫ Y, ‖J Y‖ ∂prior M) / Z₀ ≤ 4)
    (price : Calm (Panel.single (squareLoop x j q a)) P
      (noise (squareLoop x j q a).word.length p.s₂ p.ε (budget p H₁ H₂) β₀ β d
        (σ/2) (2*σ) 4 σ) bad η)
    (t₁ : 0 ≤ η) (meas₀ : MeasurableSet bad)

set_option maxHeartbeats 760000 in
include room same env pool lrg tb diff live hj hq he base pos mass price t₁ meas₀ in
theorem uncut_square_response :
    let F := Panel.single (squareLoop x j q a)
    let w := budget p H₁ H₂
    let step := feePerLayer p.s₂ p.ε β₀ w (squareLoop x j q a).word.length
    let D := uniformBill (squareLoop x j q a).word.length p.s₂ p.ε w β₀ d (σ/2) (2*σ) 4 σ I
    ‖(Real.exp (selfRate F P) : ℂ) * YMCS.Torus.expectation β₀ k F.fn - 1‖ ≤
      Real.exp D * (accrued step P / Z₀) + 4*η +
        (Real.exp D + 1) * (badMass bad J / Z₀) + accrued 0 P / Z₀ := by
  haveI nz : NeZero (squareLoop x j q a).word.length := ⟨by rw [side_length]; omega⟩
  have h : 0 < σ := same.symm ▸ Slice.rate_pos p.s₂
  have mm : Multiplicity (Panel.single (squareLoop x j q a)).origin
      (fun u => directionAt j q a u.val) 4 :=
    fun i z => (square_multi x j q a diff hj hq i z).trans (by norm_num)
  have y := pool β le_rfl i he
  have z := y.2.1.live
  have supply := Panel.all room P same _ (single_valid _) d env mm z y.1
  have cover := (square_matched room P same env pool lrg tb x j q a diff live hj hq).1
  apply actual_response _ P (single_valid _) z base pos mass cover _ price t₁ meas₀
  exact all_angles _ P _ y.1 (budget_pos _ _ _).le p.room.live (chart_small p).le circle
    (by positivity) lrg mm (by norm_num) (square_reach x j q a diff hj hq σ h.le)
    (fun _ _ => trivial) y.2.1 supply

#print axioms uncut_square_response
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

