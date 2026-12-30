import WSignalDisparity
/-!
# A lower bound at finite terminal rank with arbitrary test fields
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

def Trial (f : Fields N →ₗ[ℝ] ℝ) (V : ℝ) :=
  ∀ x y, Traceback π₁ x y →
    (f x - f (ladder π₁ y))^2 ≤ (q l τ 0 N β₀ x x - q l τ i M β y y)*V

theorem forced {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : Module.finrank ℝ (Fields M) < Fintype.card ι)
    (x : ι → Fields N) (f : ι → Fields N →ₗ[ℝ] ℝ)
    {S Q : ℝ} (V : ι → ℝ) (u : 0 < β₀) (ht : 0 < τ) (hb : 0 ≤ b)
    (e : ∀ j k, f j (x k) = if j=k then S else 0)
    (r : ∀ j, q l τ 0 N β₀ (x j) (x j) ≤ Q)
    (v : ∀ j, 0 ≤ V j) (w : ∀ j, Trial π₁ (f j) (V j)) :
    ∃ j, S^2 ≤ (Fintype.card ι:ℝ)^2 * (Q * V j) := by
  choose y hy using fun j => exists_trace π₁ ht hb (x j)
  obtain ⟨j,k,a⟩ := disparity y d (fun j => (f j).comp (ladder π₁)) S
  rw [← e j k,LinearMap.comp_apply] at a
  have t := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs,mul_pow,sq_abs] at t
  refine ⟨j,t.trans (mul_le_mul_of_nonneg_left ((w j _ _ (hy k)).trans
    (mul_le_mul_of_nonneg_right ?_ (v j))) (sq_nonneg _))⟩
  exact (sub_le_self _ (q_nn π₁ ht u _)).trans (r k)

#print axioms Trial
#print axioms forced
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
