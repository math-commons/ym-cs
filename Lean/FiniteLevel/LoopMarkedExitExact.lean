import LoopMarkedExitCosts
/-!
# Comparison of the unrestricted Wilson numerator with the retained chart integral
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
variable (a : ℕ → ℝ)

theorem first_rejection (ok : C.valid) (served : FundedPrefixes C a π₁) :
    ‖markedInput C β₀ k - reached C π₁‖ ≤ firstCost a π₁ := by
  induction π₁ with
  | start =>
    change ‖markedInput C β₀ k - markedInput C β₀ k‖ ≤ 0
    simp
  | @next j M β ε A G B E J U W old he sq h move read ih =>
    obtain ⟨v,cover⟩ := served
    have adm := marked_invariant C old ok
    have r := pass_clip adm move.returns h j
    have y := first_failure (restrictTo W t b).cut h (clip_admitted adm t b j)
      (clip_admitted (invariant old) t b j) cover
    rw [firstCost]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (reached C old) _).trans
      (add_le_add (ih v) ?_)
    change ‖totalIntegral (clip t b j (U (C.mark (Laws.start N β₀ k).a))) -
        totalIntegral (clip t b (j+1) (W.cut.applyK (heat τ ε)
          (U (C.mark (Laws.start N β₀ k).a))))‖ ≤ _
    rw [r]
    exact y

lemma chart_total (p : 0 < i) (z : ℂ) : restricted C π₁ z = z * reached C π₁ := by
  rw [restricted,reached,clip,if_neg p.ne',totalIntegral,integral_indicator (tube_visible _ _ _)]
  exact integral_const_mul _ _

#print axioms first_rejection
#print axioms chart_total
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

