import WSignalFamily
import WSignalSquare
/-!
# Finite-rank test directly on the realized correlation kernel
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


open PairSum (MatrixAt Realized)
variable {ι : Type} [Fintype ι] {κ : Type} [Fintype κ] [DecidableEq κ]
    (c : ι → ℝ) (B : κ → ι → Panel.Family N n)
    (x : κ → Fields N)

theorem assess {S Q : ℝ} (d : 9 * Fintype.card (Site M) < Fintype.card κ)
    (p : 0 < δ) (u : 0 < β₀) (ht : 0 < τ) (hb : 0 ≤ b) (o : Supply π₁)
    (ker : ∀ j k y z, Same (q l τ 0 N β₀) y z → current (B j k) y = current (B j k) z)
    (e : ∀ j k, source (B j) c (x k) = if j=k then S else 0)
    (r : ∀ j, q l τ 0 N β₀ (x j) (x j) ≤ Q) :
    ∃ j, S^2 ≤ (Fintype.card κ:ℝ)^2 *
      (Q * ∑ x, ∑ y, c x * c y * corr (B j x) π₁ (B j y)) := by
  choose G h using (fun j x y => all_realized ((B j x).combine (B j y)) π₁ p u hb o)
  obtain ⟨j,z⟩ := demonstrate π₁ c B G x d p u ht hb o h ker e r
  refine ⟨j,?_⟩
  simp only [fun x y => corr_eq (B j x) π₁ (B j y) p (h j x y)]
  exact z

#print axioms assess
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
