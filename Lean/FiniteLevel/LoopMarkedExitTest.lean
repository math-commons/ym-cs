import LoopMarkedExitMask
/-!
# Signed price of a rejection measured by the unmarked absolute density on its input grid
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

def totalIntegral (F : Field M → ℂ) := ∫ V, F V ∂prior M

def unsigned (f : Comparison.Test M) (J : Field M → ℂ) :=
  ∫ V, ‖J V‖ * f.w V ∂prior M

lemma unsigned_nn (f : Comparison.Test M) (J : Field M → ℂ) : 0 ≤ unsigned f J :=
  integral_nonneg fun V => mul_nonneg (norm_nonneg _) (f.lo V)

def testCarrier (h : Integrable J (prior M)) : Laws M where
  a := J
  e := fun _ => 0
  p := fun _ => 0
  ia := h
  ie := integrable_zero _ _ _
  ip := integrable_zero _ _ _

theorem first_failure (q : Comparison.Cut l M) {u : ℝ} (hu : 0 ≤ u)
    {F Y : Field (fine l M) → ℂ} (f : Slice.Admitted F) (y : Slice.Admitted Y)
    {K : ℝ} (ratio : ∀ V, ‖F V‖ ≤ K * ‖Y V‖) :
    ‖totalIntegral F - totalIntegral (q.applyK u F)‖ ≤ K * unsigned (q.fail hu) Y := by
  have k := q.rejection hu (testCarrier f.int)
  change totalIntegral F - totalIntegral (q.applyK u F) = _ at k
  rw [k,unsigned,← integral_const_mul]
  refine ((q.fail hu).signed_le _).trans
    (integral_mono ((q.fail hu).weight f.int.norm)
      (((q.fail hu).weight y.int.norm).const_mul _) ?_)
  intro V
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ratio V) ((q.fail hu).lo _)

#print axioms unsigned_nn
#print axioms first_failure
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

