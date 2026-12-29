import LoopMarkedExitWeight
/-!
# Distance from unit response on the uncut input measure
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
variable {step D Z₀ : ℝ} {f : Field M → ℝ}
    (ok : C.valid) (p : 0 < i)
    (same : YMCS.Torus.Z N β₀ k = (Z₀:ℂ)) (pos : 0 < Z₀)
    (paid : matched C step D π₁)
    (h : Major C π₁ f) (w : Affordable t b J f)

include ok p same pos paid h w in
theorem towards_one :
    ‖(Real.exp (selfRate C π₁) : ℂ) * YMCS.Torus.expectation β₀ k C.fn - 1‖ ≤
      (Real.exp D * accrued step π₁ + terminalCost t b J f + accrued 0 π₁) / Z₀ := by
  have t₁ : YMCS.Torus.expectation β₀ k C.fn = markedInput C β₀ k / YMCS.Torus.Z N β₀ k := rfl
  rw [t₁,same,← mul_div_assoc,div_sub_one (by exact_mod_cast pos.ne'),
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  apply div_le_div_of_nonneg_right _ pos.le
  let z := (Real.exp (selfRate C π₁) : ℂ)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (totalIntegral (clip t b i J)) _).trans
    (add_le_add ?_ ?_)
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (z * reached C π₁) _).trans
      (add_le_add ?_ (average_price C π₁ f ok p h w))
    unfold z
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact discounted C π₁ ok paid
  rw [norm_sub_rev,← same]
  exact unmarked_error π₁

#print axioms towards_one
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

