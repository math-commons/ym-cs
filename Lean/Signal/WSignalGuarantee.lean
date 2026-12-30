import WSignalSample
import WSignalAssess
/-!
# Constructive Wilson mean lower bound from the terminal rank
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
variable {l : ℕ+} {M : Shape} {L : ℕ+} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {W : Field M → ℂ} {U : (Field (Torus.cube L) → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ (Torus.cube L) β₀ k i M β W U)


namespace Signal
open YMCS.Curvature.Block
open scoped RealInnerProductSpace

open YMCS.Marked.FiniteLevel.MixedUV.Axial
variable {ι : Type} [Fintype ι] {a w J p : ℕ}

lemma recover {D : ℝ} (hp : 0 < p) (u : 0 < β₀) (ha : 0 < a) (hJ : 0 < J)
    (h : ((a:ℝ)*J)^2 ≤ (Fintype.card (Fin p):ℝ)^2 * (β₀ * (100*a*J) * D)) :
    (a:ℝ)*J/(100*β₀*p^2) ≤ D := by
  rw [Fintype.card_fin] at h
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (a:ℝ)*J by positivity)
  linarith only [h]

theorem guarantee (d : 9 * Fintype.card (Site M) < p)
    (v : 0 < δ) (u : 0 < β₀) (ht : 0 < τ) (hb : 0 ≤ b) (o : Supply π₁)
    (ha : 0 < a) (hJ : 0 < J) (h : 4*a < L.val) (pos : 0 < w) (m : width w J ≤ a)
    (room : 3*a*p < L.val)
    (X : ι → Fourier.Point L) (c : ι → ℝ)
    (norm : ∑ j, c j = 1)
    (small : ∀ j, c j ≠ 0 → ∀ k, (X j k).val < w) :
    ∃ o : Site (Torus.cube L), (a:ℝ)*J/(100*β₀*p^2) ≤
      ∑ x, ∑ y, c x * c y * gramAt π₁ (o+X x) (o+X y) 0 1 a := by
  have raw := assess π₁ c (fun r : Fin p => sample X a r.val)
    (fun r => horizontal (profile (L:=L) a w J r.val))
    (Q:=β₀ * (100*a*J)) (by rwa [Fintype.card_fin]) v u ht hb o
    (fun r j _ _ g => rectangle_neutral (origin L a r.val + X j) 0 1 a a u g)
    (sample_response h pos m room X c norm small)
    (fun r => by
      rw [horizontal_energy _ _ _ u.le]
      exact mul_le_mul_of_nonneg_left (budget h pos m r.val) u.le)
  obtain ⟨r,g⟩ := raw
  exact ⟨origin L a r.val, recover (by omega : 0 < p) u ha hJ g⟩

#print axioms recover
#print axioms guarantee
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
