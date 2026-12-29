import LoopMarkedRay
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# First and second residuals of the mixed series tend to its exact pieces
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ray
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
open Slice.BoundMarks (Live)
open YMCS.Degrees YMCS.Occurrence
variable {l : ℕ+} {M : Shape} {J : Type} {m H : ℝ}
    (s : Scale l m H) (ε : ℝ) (x : J → ℂ) (T : TwoFields.Mixed l M J) (X : Modes l M)
variable (hx : disk x) (hu : ∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1)

include hx hu

lemma dominated (d : ℕ) {z : ℝ} (hz : |z| ≤ 1) (a : Live l M J) :
    ‖term s ε x T X d z a‖ ≤ ‖entry a.val T‖ := by
  have b : ‖coefficient s ε x T X a‖ ≤ ‖entry a.val T‖ :=
    Evaluation.bounded (TwoFields.point _ _ hu hx) a.val T
  unfold term
  split
  · refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_ |>.trans b)
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) hz
  simp

lemma converges (d : ℕ) {z : ℝ} (hz : |z| ≤ 1) : Summable (term s ε x T X d z) :=
  Summable.of_norm_bounded ((absolute T).1.subtype _) (dominated s ε x T X hx hu d hz)

lemma split (d : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    tail s ε x T X d z = piece s ε x T d X + (z:ℂ) * tail s ε x T X (d+1) z := by
  have u := converges s ε x T X hx hu d hz
  have v := (converges s ε x T X hx hu (d+1) hz).mul_left (z:ℂ)
  have h : (∑' a, (term s ε x T X d z a - (z:ℂ)*term s ε x T X (d+1) z a)) =
      piece s ε x T d X := by
    apply tsum_congr
    intro a
    rw [split_atom,add_sub_cancel_right]
    rfl
  rw [tail,tail,← tsum_mul_left,← h,u.tsum_sub v,sub_add_cancel]

lemma limit (d : ℕ) :
    Tendsto (tail s ε x T X d) (𝓝 0) (𝓝 (piece s ε x T d X)) := by
  have h : tail s ε x T X d 0 = piece s ε x T d X := by
    rw [split s ε x T X hx hu d (by norm_num : |(0:ℝ)| ≤ 1)]
    simp
  rw [← h]
  refine tendsto_tsum_of_dominated_convergence
    (f:=term s ε x T X d) ((absolute T).1.subtype _) ?_ ?_
  · intro a
    have c : Continuous (fun z => term s ε x T X d z a) := by
      unfold term
      split <;> fun_prop
    exact c.tendsto _
  filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one] with z hz
  exact dominated s ε x T X hx hu d (by simpa using hz)

#print axioms dominated
#print axioms converges
#print axioms split
#print axioms limit
end YMCS.Torus.WilsonLoop.Marked.Ray

