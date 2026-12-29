import LoopMarkedExitBound
/-!
# An unmarked failure condition that pays every late Gram increment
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
variable (C₀ c : ℝ)

def FailsAt (C₀ c : ℝ) : ∀ {i M β J U},
    Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U → Prop
  | _,_,_,_,_,.start _ => True
  | _,_,_,_,_,.next (i:=j) (W:=W) (β:=β) (J:=Y) old _ _ h _ _ =>
    FailsAt C₀ c old ∧
      unsigned ((restrictTo W t b).cut.fail h) (clip t b j Y) ≤ C₀ * Real.exp (-(c*β))

lemma outage_step {x y step c C₀ : ℝ} (p : 0 ≤ C₀) (u : 0 ≤ c)
    (h : 2*x ≤ y) (q : 1+step ≤ c*x) :
    Real.exp step * (C₀ * Real.exp (-(c*y)) + C₀ * Real.exp (-(c*y))) ≤
      C₀ * Real.exp (-(c*x)) := by
  have t : step + 1 + -(c*y) ≤ -(c*x) := by linarith only [q,mul_le_mul_of_nonneg_left h u]
  have d : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr t) p)
  rw [Real.exp_add,Real.exp_add]
  have b := mul_le_mul_of_nonneg_right d
    (show 0 ≤ Real.exp step * C₀ * Real.exp (-(c*y)) by positivity)
  linarith only [b]

#print axioms FailsAt
#print axioms outage_step
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

