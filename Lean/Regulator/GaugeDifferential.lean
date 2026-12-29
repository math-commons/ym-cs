import WardGenerator
/-! The two derivatives of the infinitesimal action differentiate
the same fixed three-link chart at every volume. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

open YMCS.Variation Continuation
namespace Infinitesimal
open Assembly.Smoothing
variable {q : Site N → Axis → ℝ} {x : Vars N} (i : AngleSlot N)

lemma first (q : Site N → Axis → ℝ) (a : Vars N) :
    D₁ (generator q) 0 a i =
    D₂ (turn i.2) 0 (middle i.1 a) (ends q i.1) := by
  let L : Vars N →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have d := DFunLike.congr_fun (L.hasFDerivAt.comp 0 (der (smooth_field q))).fderiv a
  have m := (middle i.1).contDiff.contDiffAt (x := 0) (n := ω)
  have t := turn_reg i.2
  rw [← (middle i.1).map_zero] at t
  have e := comp₁ m (at_fixed t (ends q i.1)) a
  rw [read₁ t,map_zero,show D₁ (middle i.1) 0 = middle i.1 from
    (middle i.1).hasFDerivAt.fderiv] at e
  exact d.symm.trans e

lemma second (q : Site N → Axis → ℝ) (a b : Vars N) :
    D₂ (generator q) 0 a b i =
    D₃ (turn i.2) 0 (middle i.1 a) (middle i.1 b) (ends q i.1) := by
  let L : Vars N →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have d := linear₂ L (smooth_field q) a b
  have t := turn_reg i.2
  have h := (at_fixed t (ends q i.1)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ω)
  have e := Mixed.right h (middle i.1) ![a,b]
  simp only [iteratedFDeriv_succ_apply_right] at e
  rw [← read₂ t]
  exact d.symm.trans e

def price₁ := ∑ j, ‖D₂ (turn j) 0‖
def price₂ := ∑ j, ‖D₃ (turn j) 0‖

lemma first_bound (q : Site N → Axis → ℝ) (a : Vars N) :
    |D₁ (generator q) 0 a i| ≤ price₁ * (‖middle i.1 a‖ * ‖ends q i.1‖) := by
  rw [first,← Real.norm_eq_abs,← mul_assoc]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    (norm_nonneg _))
  exact single_le_sum (f := fun j => ‖D₂ (turn j) 0‖) (fun _ _ => norm_nonneg _) (mem_univ i.2)

lemma second_bound (q : Site N → Axis → ℝ) (a b : Vars N) :
    |D₂ (generator q) 0 a b i| ≤
      price₂ * (‖middle i.1 a‖ * (‖middle i.1 b‖ * ‖ends q i.1‖)) := by
  rw [second,← Real.norm_eq_abs,← mul_assoc,← mul_assoc]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
      (norm_nonneg _))) (norm_nonneg _))
  exact single_le_sum (f := fun j => ‖D₃ (turn j) 0‖) (fun _ _ => norm_nonneg _) (mem_univ i.2)

end Infinitesimal

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
