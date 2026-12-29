import DoubleTest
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
def letterShift (p : Space M × Space2 l M) (y : ℝ) (z : Space2 l M) :=
  encode l M y (p,z)

lemma shift_deriv (z : Space2 l M) :
    HasFDerivAt (letterShift p y) ((encode l M y).comp
      (ContinuousLinearMap.inr ℝ _ _)) z :=
  (encode l M y).hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) p z)

lemma kick_unit (i : Slot l M) :
    ((encode l M y).comp (ContinuousLinearMap.inr ℝ _ _)) (pulse i.1 i.2) =
    y⁻¹ • Pi.single (.inl i) 1 := by
  change y⁻¹ • place l M (0,pulse i.1 i.2) = _
  rw [pulse_eq]

def physicalSize (y : ℝ) := y⁻¹ * (4*y⁻¹)
def entryKernel (R : MixedRecipe b y) (F : Entries l M → Series (Letter l M))
    (i j : Slot l M) := twice (mixedRows R F) (.inl i) (.inl j)
def codeAt (y : ℝ) (p : Space M × Space2 l M) := (16:ℝ) • encode l M y (p,0)

include R hb a
theorem hessian_read (d : ‖encode l M y (p,0)‖ < 1/16) (i j : Slot l M) :
    Stationary.block (triple β τ A) (p,0) (pulse j.1 j.2) (pulse i.1 i.2) =
    physicalSize y * (evaluateReal (entryKernel R F i j) (codeAt y p)).re := by
  have d₀ := d.trans (by norm_num : (1:ℝ)/16 < 1)
  have g := regular_triple R hb a d₀
  rw [← Stationary.vertical g]
  have z : (fun X => triple β τ A (p,X)) =ᶠ[𝓝 (0:Space2 l M)] fun X =>
      (YMCS.SeriesGradient.total (mixedRows R F) (letterShift p y X)).re := by
    have c := (shift_deriv (p := p) (y := y) 0).continuousAt
    have e : ‖letterShift p y 0‖ < 1 := d₀
    filter_upwards [c.norm.eventually (gt_mem_nhds e)] with X f
    have z := point_read R hb a (show ‖encode l M y (p,X)‖ ≤ 1 from le_of_lt f)
    rw [letterShift,z,Complex.ofReal_re]
  have test := double_test (mixedRows R F) (f := fun X => triple β τ A (p,X)) (x := 0)
    (g := letterShift p y) (Stationary.fiber g) (kick_unit (y := y) i) (kick_unit j)
    (shift_deriv (p := p)) d z
  exact test

end
end YMCS.Torus.Vacuum.Slice.Continuation
