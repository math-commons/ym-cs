import LoopMarkedExitSlice
/-!
# A scalar majorant that charges only the remaining Gram layers after a rejection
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
variable {Y : Field (fine l M) → ℂ} {V : (Field N → ℂ) → Field (fine l M) → ℂ}
    {W : Comparison.Window l M}
    (old : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i (fine l M) β Y V)
    (he : 0 < ε) (sq : β*ε^2 = l.val) (h : 0 ≤ heat τ ε)
    (move : Move s₀ s R K t b ε δ B E W)
    (read : Channel s B E Y b ε δ ξ Z μ₁ H₁ hσ)

def accrued (step : ℝ) : ∀ {i M β J U},
    Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U → ℝ
  | _,_,_,_,_,.start _ => 0
  | _,_,_,_,_,.next (i:=j) (W:=W) (J:=Y) old _ _ h _ _ =>
    Real.exp step * (accrued step old +
      unsigned ((restrictTo W t b).cut.fail h) (clip t b j Y))

theorem accrued_nonneg (step : ℝ) : 0 ≤ accrued step π₁ := by
  induction π₁ with
  | start => exact le_rfl
  | next _ _ _ _ _ _ ih =>
    rw [accrued]
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg ih (unsigned_nn _ _))

lemma switch_scale {p q step D t u r v : ℝ}
    (prior : Real.exp p*t ≤ Real.exp D * r)
    (inc : u ≤ Real.exp (D-p)*v)
    (bound : q ≤ p+step) (nn : 0 ≤ t+u) :
    Real.exp q*(t+u) ≤ Real.exp D*(Real.exp step*(r+v)) := by
  have e := mul_le_mul_of_nonneg_left inc (Real.exp_pos p).le
  rw [← mul_assoc,← Real.exp_add,show p+(D-p)=D by ring] at e
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr bound) nn).trans ?_
  rw [Real.exp_add]
  have a := mul_le_mul_of_nonneg_right (add_le_add prior e) (Real.exp_pos step).le
  linarith only [a]

#print axioms accrued_nonneg
#print axioms switch_scale
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

