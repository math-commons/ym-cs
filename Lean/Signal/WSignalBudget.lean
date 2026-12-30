import WSignalRead
/-!
# Auxiliary chain witnesses allow arbitrary finite row budgets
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

open PairSum (MatrixAt Chain)
variable (w : Fin n → ℝ) (f : Fields N →ₗ[ℝ] ℝ) (A : List (MatrixAt n))


open PairSum

lemma row_price (s : Scale l m H) (p : 0 < δ) (q : 0 < β₀) :
    0 < PairSum.rowFee s δ β₀ 1 := by
  have y : 0 < quota s := zero_lt_one.trans_le quota_one
  have x : 0 < tariff s := div_pos (by positivity) y
  have z : 0 < price2 s δ := by unfold price2; positivity
  have v : 0 ≤ price4 s δ (gain s δ) := by
    have u := fourthScale_nn p (gain_pos s δ).le
    have b := fee_nonneg s p
    unfold price4
    positivity
  unfold PairSum.rowFee
  positivity

lemma enlarge {u : ℝ} (p : Chain C w₁ π₁ A)
    (r : PairSum.rowFee s δ β₀ w₁ ≤ PairSum.rowFee s δ β₀ u) :
    Chain C u π₁ A := by
  induction π₁ generalizing A with
  | start => exact p
  | next _ _ _ _ _ _ ih =>
    obtain ⟨V,Z,L,B,a,g,y,b,f⟩ := p
    exact ⟨V,Z,L,B,a,g,y,fun j => (b j).trans r,ih _ f⟩

lemma enlarge_to (s : Scale l m H) (p : 0 < δ) (z : 0 < β₀)
    (g : Fin n → ℝ) (w : ℝ) :
    ∃ u, PairSum.rowFee s δ β₀ w ≤ PairSum.rowFee s δ β₀ u ∧ ∀ j, g j ≤ PairSum.rowFee s δ β₀ u := by
  obtain ⟨B,b⟩ := Set.finite_range g |>.bddAbove
  let D := max B (PairSum.rowFee s δ β₀ w)
  refine ⟨D / PairSum.rowFee s δ β₀ 1,?_⟩
  have h : PairSum.rowFee s δ β₀ (D / PairSum.rowFee s δ β₀ 1) = D := by
    rw [show PairSum.rowFee s δ β₀ (D / PairSum.rowFee s δ β₀ 1) =
      PairSum.rowFee s δ β₀ 1 * (D / PairSum.rowFee s δ β₀ 1) by unfold PairSum.rowFee; ring,
      mul_div_cancel₀ _ (row_price s p z).ne']
  rw [h]
  exact ⟨le_max_right _ _,fun j => (b (Set.mem_range_self j)).trans (le_max_left _ _)⟩

#print axioms row_price
#print axioms enlarge
#print axioms enlarge_to
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
