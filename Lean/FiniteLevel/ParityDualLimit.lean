import ParityDualGrade
/-!
# Uniform control through total order two for the joint ray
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
    (s : Scale l m H) (ε : ℝ) (u : J → ℝ) (T : TwoFields.Mixed l M J) (X : Modes l M)

def dualTerm (keep : ℕ → Prop) (t : ℝ) (a : Live l M J) :=
  if keep (order a) then (t:ℂ)^(totalOrder a - 2) * coefficient s ε (atLow u) T X a else 0

def dualSum (keep : ℕ → Prop) (t : ℝ) := ∑' a, dualTerm s ε u T X keep t a

variable (hu : disk (atLow u)) (hx : ∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1)
variable (keep : ℕ → Prop)
include hu hx

theorem dual_bound {z : ℝ} (hz : |z| ≤ 1) (a : Live l M J) :
    ‖dualTerm s ε u T X keep z a‖ ≤ ‖entry a.val T‖ := by
  have b : ‖coefficient s ε (atLow u) T X a‖ ≤ ‖entry a.val T‖ :=
    Evaluation.bounded (TwoFields.point _ _ hx hu) a.val T
  unfold dualTerm
  split
  · refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_ |>.trans b)
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) hz
  simp

theorem dual_norm {z : ℝ} (hz : |z| ≤ 1) : ‖dualSum s ε u T X keep z‖ ≤ ‖T‖ :=
  (tsum_of_norm_bounded ((absolute T).1.subtype _).hasSum
    (dual_bound s ε u T X hu hx keep hz)).trans
    ((Summable.tsum_subtype_le (fun m => ‖entry m T‖) _ (fun _ => norm_nonneg _)
      (absolute T).1).trans (absolute T).2)

theorem dual_limit :
    Tendsto (dualSum s ε u T X keep) (𝓝 0) (𝓝 (dualSum s ε u T X keep 0)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f:=dualTerm s ε u T X keep) ((absolute T).1.subtype _) ?_ ?_
  · intro a
    have c : Continuous (fun z => dualTerm s ε u T X keep z a) := by
      unfold dualTerm
      split <;> fun_prop
    exact c.tendsto _
  filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one] with z hz
  exact dual_bound s ε u T X hu hx keep (by simpa using hz)

#print axioms dual_norm
#print axioms dual_limit
end YMCS.Torus.WilsonLoop.Marked.Ray
end
