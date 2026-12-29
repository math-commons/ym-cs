import LoopMarkedCoverMatchDual
/-!
# A denominator and product estimate at matched exponents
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

variable {x y z : ℂ} {A B : ℝ}
    (hx : ‖x-1‖ ≤ Real.exp A-1)
    (hy : ‖y-1‖ ≤ Real.exp B-1)
    (hz : ‖z-1‖ ≤ Real.exp (A+B)-1)

include hx in
lemma norm_bracket :
    2 - Real.exp A ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp A := by
  have k := norm_sub_norm_le x 1
  have t := norm_sub_norm_le (1:ℂ) x
  rw [norm_one] at k t
  rw [norm_sub_rev] at t
  constructor <;> linarith only [hx,k,t]

include hx hy in
lemma joint_close :
    ‖x*y-1‖ ≤ Real.exp (A+B)-1 := by
  rw [show x*y-1 = (x-1)*y+(y-1) by ring,Real.exp_add]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have b := mul_le_mul hx (norm_bracket hy).2 (norm_nonneg _) ((norm_nonneg _).trans hx)
  linarith only [b,hy]

include hx hy hz in
theorem quotient_close (p : A < Real.log 2) (q : B < Real.log 2) :
    ‖z/(x*y)-1‖ ≤ (2*(Real.exp (A+B)-1)) / ((2-Real.exp A)*(2-Real.exp B)) := by
  have t : 0 < 2 - Real.exp A := sub_pos.mpr ((Real.lt_log_iff_exp_lt zero_lt_two).mp p)
  have h : 0 < 2 - Real.exp B := sub_pos.mpr ((Real.lt_log_iff_exp_lt zero_lt_two).mp q)
  have d := mul_le_mul (norm_bracket hx).1 (norm_bracket hy).1 h.le (norm_nonneg _)
  rw [← norm_mul] at d
  have g := (mul_pos t h).trans_le d
  have z₀ := norm_sub_le (z-1) (x*y-1)
  rw [sub_sub_sub_cancel_right] at z₀
  rw [div_sub_one (norm_pos_iff.mp g),norm_div]
  refine div_le_div₀ ?_ ?_ (mul_pos t h) d
  · linarith only [hz,norm_nonneg (z-1)]
  linarith only [z₀,hz,joint_close hx hy]

#print axioms norm_bracket
#print axioms joint_close
#print axioms quotient_close
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

