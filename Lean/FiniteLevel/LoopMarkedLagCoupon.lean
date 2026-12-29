import LoopMarkedQuietJoint
/-!
# Summing decay through the contact zone without exponentiating a negative separation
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

def coupon (a : ℝ) := if a < 0 then 3-a else 2*Real.exp (-a)

lemma coupon_nn (a : ℝ) : 0 ≤ coupon a := by
  unfold coupon
  split
  next h => linarith
  positivity

lemma coupon_step (a : ℝ) :
    Real.exp (-(max a 0)) + coupon (a+1) ≤ coupon a := by
  by_cases h : a < 0
  · rw [coupon,coupon,if_pos h,max_eq_right h.le,neg_zero,Real.exp_zero]
    split
    · linarith
    next x =>
      have u := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (not_lt.mp x))
      linarith
  have z := not_lt.mp h
  rw [coupon,coupon,if_neg h,if_neg (by linarith),max_eq_left z]
  linarith only [discount_next a]

lemma coupon_small {σ α : ℝ} (s : 0 ≤ σ) (u : α < 1) (v : 0 < α) :
    coupon (creditAt σ α) = 3+6*σ-2*Real.log α := by
  have k := Real.log_neg v u
  rw [coupon,creditAt,saving,if_neg (not_le.mpr u),if_pos (by linarith)]
  ring

#print axioms coupon_nn
#print axioms coupon_step
#print axioms coupon_small
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

