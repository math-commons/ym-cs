import MomentShell
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

variable {F : Entries l M → Series (Letter l M)} {p : Space M × Space2 l M}
  (R : MixedRecipe b y) (hb : 0 < β) (a : Models F b β τ A)
  (h : ‖encode l M y (p,0)‖ < 1)
variable (k : AnchoredCost F hr K (placeAt l M))

def SliceH (β τ : ℝ) (A : Field (fine l M) → ℝ) (p : Space M × Space2 l M) :=
  Stationary.block (triple β τ A) (p,0)

lemma code_scale (p : Space M × Space2 l M) (y : ℝ) :
    ‖codeAt y p‖ = 16 * ‖encode l M y (p,0)‖ := by
  rw [codeAt,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (16:ℝ) > 0)]

lemma ps_pos (e : 0 < y) : 0 < physicalSize y := by unfold physicalSize; positivity

variable (z : ‖codeAt y p‖ < 1/2)
include R hb a k z
theorem moving_entries :
    ByEntries (SliceH β τ A p) (r/2) (physicalSize y*K) := by
  have g := ps_pos R.step
  have e : ‖encode l M y (p,0)‖ < 1/16 := by rw [code_scale] at z; linarith
  intro i j
  rw [SliceH,hessian_read R hb a e,abs_mul,abs_of_pos g]
  refine (mul_le_mul_of_nonneg_left (kernel_value R k
    (z.trans (by norm_num : (1:ℝ)/2 < 1)) i j) g.le).trans_eq ?_
  unfold weightAt
  ring

theorem difference_entries :
    ByEntries (SliceH β τ A p - SliceH β τ A 0) (r/2)
      (physicalSize y*K*‖codeAt y p‖) := by
  have g := ps_pos R.step
  have e : ‖encode l M y (p,0)‖ < 1/16 := by rw [code_scale] at z; linarith
  have e₀ : ‖encode l M y (0,0)‖ < 1/16 := by
    rw [Prod.mk_zero_zero,map_zero,norm_zero]; norm_num
  have d₀ : codeAt y (0:Space M × Space2 l M) = 0 := by
    rw [codeAt,Prod.mk_zero_zero,map_zero,smul_zero]
  intro i j
  change |SliceH β τ A p _ _ - SliceH β τ A 0 _ _| ≤ _
  rw [SliceH,SliceH,hessian_read R hb a e,hessian_read R hb a e₀,d₀,← mul_sub,abs_mul,abs_of_pos g]
  refine (mul_le_mul_of_nonneg_left (kernel_difference R k z i j) g.le).trans_eq ?_
  unfold weightAt
  ring

end
end YMCS.Torus.Vacuum.Slice.Continuation
