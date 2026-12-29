import LoopMarkedBasePrediction
/-!
# A quantitative conditional connected bound without division by Wilson expectations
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

variable {o : ℕ} (D : Panel.Family N o) {c : ℝ}
    (p : Prediction C π₁ D c) (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b)

def connected (v : AngleSlot M → ℝ) :=
  rawRatio (C.combine D) π₁ v - rawRatio C π₁ v * rawRatio D π₁ v

lemma connected_eq :
    jointRatio C π₁ D v - adjusted C π₁ v * adjusted D π₁ v =
      (Real.exp (selfRate C π₁ + selfRate D π₁) : ℂ) * connected C π₁ D v := by
  rw [connected,jointRatio,adjusted,adjusted,Real.exp_add,Complex.ofReal_mul]
  ring

include p z in
theorem Prediction.connected_bound :
    Real.exp (selfRate C π₁ + selfRate D π₁) * ‖connected C π₁ D v‖ ≤
    2 * (Real.exp (((n+o:ℕ):ℝ)/β₀*c) - 1) := by
  obtain ⟨x,y,w⟩ := p v z
  have t : ((n+o:ℕ):ℝ)/β₀*c = (n:ℝ)/β₀*c + (o:ℝ)/β₀*c := by push_cast; ring
  rw [t] at w ⊢
  have h := subtract_errors (C.bound _) (D.bound _) x y w
  rwa [connected_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at h

#print axioms connected_eq
#print axioms Prediction.connected_bound
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

