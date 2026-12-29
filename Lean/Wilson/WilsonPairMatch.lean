import WilsonPairCover
/-!
# Match all prefixes of a physical pair, keeping both original words at contact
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
open Selection (budget_pos Active)
variable {p : Setup l τ k} {H₂ : ℝ}
    (room : Funds p Z μ₁ H₂)
    (P : Plan p.s₁ p.s₂ p.R p.K p.t p.c τ p.ε ξ Z μ₁ H₁ hσ N β₀ k i M β J U)
    (same : σ = rateOut p.s₂)
    (env : Envelope p.s₂ σ (tagCost d 4) (budget p H₁ H₂))
    {I : ℕ} (pool : Active p H₁ H₂ β I d)
    (lrg : 2 ≤ l.val) (tb : 1 ≤ β)
    (x y : Site N) (j q z : Axis) (a : ℕ)
    (diff : j ≠ q) (size : 0 < a) (hj : 2*a ≤ (N j).val) (hq : 2*a ≤ (N q).val)
    (sj : z ≠ j) (sq : z ≠ q) {u : ℕ} {θ : ℝ}
    (inside : u < (N z).val) (sep : u ≤ (y z-x z).valMinAbs.natAbs)
    (price : Ceiling (4*a+4*a) p.s₂ p.ε (budget p H₁ H₂) β₀ d σ I θ) (pos : 0 ≤ θ)

set_option maxHeartbeats 780000 in
include room same env pool lrg tb diff size hj hq sj sq inside sep price pos in
theorem matched_squares :
    let C := Panel.single (squareLoop x j q a)
    let D := Panel.single (squareLoop y j q a)
    let step := feePerLayer p.s₂ p.ε β₀ (budget p H₁ H₂) (4*a+4*a)
    let L := lagLog θ (N z).val u
    BothMatched C D step L P ∧ CoversRatio (C.combine D) P (Real.exp (L - jointRate C P D)) := by
  subst σ
  dsimp only
  induction P with
  | start adm =>
    refine ⟨True.intro,covers_bare _ adm ?_⟩
    rw [jointRate,zero_rate,zero_rate,zero_add,sub_zero]
    exact Real.one_le_exp (pos.trans (lag_le pos inside))
  | @next i M β ε A G B E J U W old he sq₀ h move read ih =>
    have k := next_paid tb
    have oldpool : Active p H₁ H₂ β I d := fun γ t => pool γ (k.trans t)
    obtain ⟨v,cover⟩ := ih oldpool (tb.trans k)
    have a₀ := (pool _ le_rfl I le_rfl).1
    have g := (budget_pos p H₁ H₂).le
    have out : Available (Plan.next old he sq₀ h move read) d 4 (budget p H₁ H₂) :=
      fun _ _ C c _ m => Panel.all room _ rfl C c d env m (Nat.succ_pos _) a₀
    exact ⟨⟨v,cover,increase old he sq₀ h move read x y j q a diff size hj hq a₀ g out⟩,
      cover_squares _ x y j q z a diff size hj hq sj sq (Slice.rate_pos _)
        inside sep a₀ g p.room.live (chart_small p).le lrg
        (fun n => (pool _ le_rfl _ n).2.1) out price pos tb (Nat.succ_pos _)⟩

#print axioms matched_squares
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
