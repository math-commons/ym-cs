import WilsonDual
/-!
# Denominator and increment estimates for separate contour charges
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


variable {o : ℕ} (D : Panel.Family N o)

lemma pair_unrestricted {Y₀ step Z₀ : ℝ} (ok : (C.combine D).valid)
    (paid : BothMatched C D step Y₀ π₁) (p : 0 < i)
    (same : YMCS.Torus.Z N β₀ k = (Z₀:ℂ)) (pos : 0 < Z₀) :
    ‖(Real.exp (jointRate C π₁ D) : ℂ) * YMCS.Torus.expectation β₀ k (C.combine D).fn -
      rescaled (C.combine D) π₁ (Real.exp (jointRate C π₁ D)) Z₀‖ ≤
    Real.exp Y₀ * accrued step π₁ / Z₀ := by
  have t : YMCS.Torus.expectation β₀ k (C.combine D).fn =
      markedInput (C.combine D) β₀ k / YMCS.Torus.Z N β₀ k := rfl
  rw [t,same,rescaled,chart_total (C.combine D) π₁ p,← mul_div_assoc,← sub_div,← mul_sub,norm_div,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  exact div_le_div_of_nonneg_right (discount_pair C π₁ D ok paid) pos.le


lemma fee_add (n o : ℕ) :
    feePerLayer s δ β₀ w₁ (n+o) = feePerLayer s δ β₀ w₁ n + feePerLayer s δ β₀ w₁ o := by
  rw [feePerLayer,feePerLayer,feePerLayer,Nat.cast_add]
  ring

#print axioms pair_unrestricted
#print axioms fee_add
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
