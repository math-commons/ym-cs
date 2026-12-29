import LinearWhitening

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

variable {F : Space2 l M → ℝ} (W : Form F)

variable {m H α z r : ℝ} (d : Decay m H α) (b : Controls m H W)
  (a : Reach (anchor l M) W.op 26) (hr : 0 ≤ r) (hz : 0 ≤ z)
  (fine_rate : r ≤ α * (1/l.val))

lemma letter_cost (i j : Free l M) (k : Axis) (u : ℝ) :
    cost (w (markAt l M) hr {locate i.val.1}) (letter (j,k) ↑u) =
      Real.exp (r * dist (locate i.val.1) (locate j.val.1)) * |u| := by
  rw [letter,atomCost]
  simp [w,markAt,Finsupp.support_single,Metric.diam_pair]

include fine_rate hz in
lemma term_cost (i j : Free l M) (k e : Axis) :
    cost (w (markAt l M) hr {locate i.val.1}) (letter (j,k) ↑(z * column W i j (unitAxis k) e)) ≤
      z * (Real.exp (α*dist (anchor l M i) (anchor l M j)) * ‖column W i j (unitAxis k)‖) := by
  rw [letter_cost,abs_mul,abs_of_nonneg hz,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hz
  apply mul_le_mul _ (show |column W i j (unitAxis k) e| ≤ ‖column W i j (unitAxis k)‖ by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ e) (abs_nonneg _) (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  unfold anchor scaledSite
  rw [Ward.Path.scaled (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right fine_rate dist_nonneg

def gain (l : ℕ+) (m H α : ℝ) := 3 * rowBound l m H α

include d in
lemma gain_pos (l : ℕ+) : 0 < gain l m H α := mul_pos (by norm_num) (row_pos d _)

include d b a fine_rate hz

theorem whitened_cost (i : Free l M) (e : Axis) :
    cost (w (markAt l M) hr {locate i.val.1}) (whitened W z i e) ≤ gain l m H α * z := by
  rw [whitened]
  refine (sumCost _ _ _).trans ?_
  have h (k : Axis) := inverse_root_rows d b a i (fun _ => unitAxis k)
    (fun _ => (axis_norm k).le)
  refine (sum_le_sum (g := fun _ => z * (rowBound l m H α * 1)) fun k _ => ?_).trans_eq ?_
  · refine (sumCost _ _ _).trans ((sum_le_sum fun j _ => term_cost W hr hz fine_rate i j k e).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h k) hz
  · simp [Axis,gain]
    ring

theorem high_fits :
    Fits (markAt l M) hr (highInput W z) (gain l m H α * z) := by
  intro e i
  rw [highInput]
  split
  · rw [zeroCost]; exact mul_nonneg (gain_pos d _).le hz
  next t => exact whitened_cost W d b a hr hz fine_rate ⟨e,t⟩ i

include hr in
theorem high_reads (e : gain l m H α * z ≤ 1)
    (u : Slot l M → ℝ) (h : ∀ j, |u j| ≤ 1) :
    WilsonFree.Reads (highInput W z) (unitPoint u h) (fill (offset W z (wave u))) := by
  refine ⟨?_,eval_high W u h z⟩
  intro i j
  have t := (contract (unitPoint u h) (highInput W z i j)).trans
    ((boundNorm _ _).trans ((high_fits W d b a hr hz fine_rate i j).trans e))
  change ‖evaluate _ _‖ ≤ _ at t
  rwa [eval_high,Complex.norm_real,Real.norm_eq_abs] at t


end
end YMCS.Torus.Vacuum.Slice
