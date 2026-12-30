import WSignalTariff
/-!
# Covariance independent of the path witness and uniform terminal angle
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

open PairSum
variable (D : Panel.Family N n)
    {P : Fin i → MatrixAt (n+n)}
    {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*(n+n)) × Fin d.val)

lemma corr_eq (p : 0 < δ) (h : Realized (C.combine D) π₁ P) :
    corr C π₁ D = volumePair (PairSum.mixed (n:=n) (o:=n) P) := by
  have y : ∃ Q, Realized (C.combine D) π₁ Q := ⟨P,h⟩
  rw [corr,dif_pos y,PairSum.unique _ _ y.choose_spec p h]

lemma enlarge_angle {r μ κ B₀ H₀ : ℝ}
    (g : 0 ≤ w₁) (e : r ≤ b) (n i R : ℕ) (d : ℕ+) :
    exchangeError n R i d s δ w₁ β₀ β μ κ B₀ r H₀ ≤
    exchangeError n R i d s δ w₁ β₀ β μ κ B₀ b H₀ := by
  have h : 0 ≤ PairSum.last d l w₁ i := by unfold PairSum.last copies reduced; positivity
  unfold exchangeError Rod.externalPrice
  dsimp only
  gcongr

#print axioms corr_eq
#print axioms enlarge_angle
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
