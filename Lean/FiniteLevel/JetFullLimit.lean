import JetLocalObservable
/-!
# Infinitesimal recovery without a bound on the number of sites

The interval of admissible amplitudes can depend on the grid. A
pointwise identity of the limit at every finite grid is sufficient.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type} (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (v : α → ℂ) (X : ι → Colour.Triple)

variable [LinearOrder ι] {S : Finset ι} (h : pulse S X)
    (hv : ∀ a, ‖v a‖ ≤ 1) (row : Row V P) (u : linearCoords V)
include h hv row u

lemma along_bound {r : ℝ} (b : |r| ≤ 1) :
    ‖bulk V P v (r • X)‖ ≤ |r| * remainder P S 1 := by
  have m := (total V P v _ (small_pulse X h b) hv row).1
  obtain ⟨t,a⟩ := total V P v X h hv row
  refine (norm_tsum_le_tsum_norm m).trans ?_
  refine le_trans (Summable.tsum_le_tsum (fun i => ?_) m (t.mul_left |r|)) ?_
  · rw [rescale V P v X h u b,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one (abs_nonneg _) b (V.count i)).trans_eq (pow_one _)) (norm_nonneg _)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left a (abs_nonneg _)

theorem along_zero : Tendsto (fun r : ℝ => bulk V P v (r • X)) (𝓝 0) (𝓝 0) := by
  have t : Tendsto (fun r : ℝ => |r| * remainder P S 1) (𝓝 0) (𝓝 0) := by
    have d : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using (d.abs.mul_const (remainder P S 1))
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [t.eventually (gt_mem_nhds e), Metric.closedBall_mem_nhds (0:ℝ)
    zero_lt_one] with r er hr
  rw [dist_zero_right]
  exact lt_of_le_of_lt (along_bound V P v X h hv row u (by simpa using hr)) er

#print axioms along_zero
end YMCS.Curvature.Jet.Sparse
end
