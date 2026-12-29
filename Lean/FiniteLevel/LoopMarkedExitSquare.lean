import LoopMarkedExitSchedule
/-!
# All-prefix comparison for one physical square on the common selected schedules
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

set_option maxHeartbeats 620000 in
include room same env pool lrg tb diff live hj hq in
theorem square_matched :
    let F := Panel.single (squareLoop x j q a)
    let w := budget p H₁ H₂
    let step := feePerLayer p.s₂ p.ε β₀ w (squareLoop x j q a).word.length
    let D := uniformBill (squareLoop x j q a).word.length p.s₂ p.ε w β₀ d (σ/2) (2*σ) 4 σ I
    matched F step D P ∧ CoversRatio F P (Real.exp (D - selfRate F P)) := by
  haveI nz : NeZero (squareLoop x j q a).word.length := ⟨by rw [side_length]; omega⟩
  have h : 0 < σ := same.symm ▸ Slice.rate_pos p.s₂
  have m : Multiplicity (Panel.single (squareLoop x j q a)).origin
      (fun u => directionAt j q a u.val) 4 :=
    fun i z => (square_multi x j q a diff hj hq i z).trans (by norm_num)
  have y := (pool β le_rfl I le_rfl).1
  have v := supply _ room P same (single_valid _) env m y
  exact matching _ P _ y (budget_pos _ _ _).le p.room.live (chart_small p).le circle
    (by positivity) lrg m (by norm_num) (square_reach x j q a diff hj hq σ h.le)
    (fun _ _ => trivial) (single_valid _) (fun γ t u z => (pool γ t u z).2.1) tb v

#print axioms square_matched
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

