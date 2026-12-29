import LoopMarkedColdScheme
/-!
# Integrated contact windows of vanishing fractional width have vanishing absolute mass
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

variable {I : Type*} {f : Filter I}
    {S u : I → ℕ} {θ : ℝ} (small : θ < 1)
    (thin : Tendsto (fun i => (u i:ℝ) / S i) f (𝓝 0))

include thin small in
lemma tail_limit : Tendsto (fun i => tailMass θ (S i) (u i)) f (𝓝 0) := by
  have y := (thin.rpow_const (Or.inr (sub_nonneg.mpr small.le))).div_const (1-θ)
  simpa only [Real.zero_rpow (sub_ne_zero.mpr small.ne'),zero_div,tailMass] using y

include thin small in
theorem small_integrals (c : I → ℕ → ℂ)
    (bound : ∀ᶠ i in f, (∑ j ∈ range (u i), ‖c i j‖) / S i ≤
      4 * Real.exp θ * tailMass θ (S i) (u i)) :
    Tendsto (fun i => (∑ j ∈ range (u i), ‖c i j‖) / S i) f (𝓝 0) := by
  have k := (tail_limit small thin).const_mul (4 * Real.exp θ)
  rw [mul_zero] at k
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k
    (Eventually.of_forall fun i => div_nonneg (sum_nonneg fun j _ => norm_nonneg _)
      (Nat.cast_nonneg _)) bound

#print axioms tail_limit
#print axioms small_integrals
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

