import PathGrid
import SmallerRate
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)
open scoped Matrix.Norms.L2Operator
open YMCS.SpectralRows
variable {θ s : ℝ} {F : Kernel (fine l M)}


def normed (F : Kernel (fine l M)) := (1/5:ℝ) • F

structure Free (d θ : ℝ) (F : Kernel (fine l M)) : Prop where
  reach : FiniteRange F d
  upper : ‖F‖ ≤ 5
  lower : ∀ x : Vec (fine l M), 5*θ*‖x‖ ≤ ‖act F x‖

variable (f : Free d θ F)

include f in
lemma normed_bound : ‖normed F‖ ≤ 1 := by
  rw [normed,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  linarith only [f.upper]

include f in
lemma normed_range : FiniteRange (normed F) d := by
  intro a b h
  rw [normed,Matrix.smul_apply,f.reach _ _ h,smul_zero]

include f in
lemma normed_lower (x : Vec (fine l M)) : θ*‖x‖ ≤ ‖act (normed F) x‖ := by
  have e : act (normed F) x = (1/5 : ℝ) • act F x := by
    unfold normed act
    rw [← Complex.coe_smul,map_smul,← Complex.coe_smul (1/5 : ℝ)
      (toEuclideanCLM (𝕜 := ℂ) (n := State (fine l M)) F x)]
    rfl
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  linarith only [f.lower x]

def shell (d : ℝ) := Real.exp ((1+1)*(d+d)) * RootCount.price 4 1 0

lemma shell_pos (d : ℝ) : 0 < shell d :=
  mul_pos (Real.exp_pos _) (WilsonFree.price_pos (by norm_num))
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
