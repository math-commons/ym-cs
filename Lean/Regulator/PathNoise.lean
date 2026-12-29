import PathHops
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

open WilsonFree.Layers
variable {X Y : Mat l M} {G : Kernel (fine l M)}

variable (g : Range l h t)


include g
lemma rate_one : r ≤ 1 :=
  g.rate.trans ((one_div_le_one_div_of_le one_pos (by exact_mod_cast l.property)).trans
    (by norm_num))

lemma noise_bound (M : Shape) (i : Axis) :
    Rows (geo l M h) (noise l M t i) (64*Real.exp 1*breadth*t) := by
  have w : 0 ≤ travelRadius t := (mul_pos breadth_pos g.pos).le
  have f := hop_bound (TwoFields.corners l M) h.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) w)
    (F := part (boundary l M (travelRadius t) t) (travelRadius t))
    (fun b e c d => (part_bounds _ h.le w g.cap _ (funds h g M) b e c d).1) i
  refine KernelRows.mono (KernelRows.pair (f false) (f true)) ?_
  have a := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (rate_one h g)) w
  unfold travelRadius at *
  linarith only [a]

lemma hop_bound_at (M : Shape) (i : Axis) :
    BoundAt h t hopCost (liftHop l M t i) (WilsonFree.kernel 1 i) := by
  have q := noise_bound h g M i
  have k := kernel_row h (rate_one h g) l M i
  have e : 0 ≤ 64*Real.exp 1*breadth := mul_nonneg (by positivity) breadth_pos.le
  refine ⟨hop_nonneg,KernelRows.mono (KernelRows.pair k q)
    (add_le_add le_rfl (mul_le_of_le_one_right e g.small)),
    KernelRows.mono k (le_add_of_nonneg_right e),?_⟩
  rw [liftHop,add_sub_cancel_left]
  exact KernelRows.mono q (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (shell_pos _).le) g.pos.le)
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
