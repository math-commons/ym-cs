import ParityStartPrice
/-!
# Vanishing error on the initial step for fine test grids

The exponential gain beats every fixed power of the displacement.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open PairStep.Inherited YMCS.Curvature YMCS.Curvature.Scales
variable (S : LadderScheme l τ 1)

lemma ratio_pos (l : ℕ+) (j : ℕ) : 0 < meshRatio l j := by
  unfold meshRatio gap
  positivity

theorem ratio_limit (l : ℕ+) : Tendsto (meshRatio l) atTop atTop := by
  have h : Tendsto gap atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with j e
    unfold gap
    omega
  have v := (tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp h).atTop_mul_const
    (show 0 < (l.val:ℝ)⁻¹ by positivity)
  exact v.congr (fun j => (div_eq_mul_inv (gap j:ℝ) (l.val:ℝ)).symm)

lemma polynomial (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => x^n * Real.exp (-(c*x))) atTop (𝓝 0) := by
  have u : Tendsto (fun x : ℝ => price c (n+1)/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ u
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x e
    positivity
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x e
  rw [le_div_iff₀ e,mul_right_comm,← pow_succ]
  exact monomial hc e.le _

theorem initialPrice_limit (hl : 32 ≤ l.val) (z : ℝ) (r : ℕ) :
    Tendsto (fun j => initialPrice S z (meshRatio l j) r) atTop (𝓝 0) := by
  have t := (polynomial (6-r) (decay_pos S hl)).comp (ratio_limit l)
  simpa only [initialPrice,Function.comp_def,mul_zero] using t.const_mul
    ((Bare.initialConstant S.setup)^2 * powerPrice S.setup.ε (2*(2+r)) * z^r)

#print axioms initialPrice_limit
end YMCS.Torus.ParityClover.Grid
end
