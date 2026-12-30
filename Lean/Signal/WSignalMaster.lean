import WSignalCurrent
/-!
# A sharp trial inequality for the genuine two-contour Gram matrices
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

open PairSum (MatrixAt Realized volumePair mixed)
variable {ι : Type} [Fintype ι] {r : ℕ}
    (V : ι → Panel.Family N n) (e : Fin r ≃ ι × Fin n)
    (a : ι → ℝ)
    (P : Fin i → MatrixAt r)
    (D : ι → ι → Fin i → MatrixAt (n+n))

theorem ensemble_test (p : 0 < δ) (u : 0 < β₀) (ht : 0 < τ) (hb : 0 ≤ b)
    (o : Supply π₁)
    (g : ∀ x y, Realized ((V x).combine (V y)) π₁ (D x y))
    (ker : ∀ x y, Same (q l τ 0 N β₀) x y → source V a x = source V a y) :
    0 ≤ average a D ∧ Trial π₁ (source V a) (average a D) := by
  let e := (Fintype.equivFin (ι × Fin n)).symm
  obtain ⟨P,h⟩ := all_realized (joined V e) π₁ p u hb o
  rw [← coherent π₁ V e a P D p h g]
  obtain ⟨_,k⟩ := h
  exact ⟨charge_positive _ π₁ _ _ k,test _ π₁ _ _ _ ht hb p ker (source_reads _ _ _ _ _) k⟩

#print axioms ensemble_test
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
