import TorusRegulator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-! Continuity of the Wilson integral in the inverse coupling at fixed
counts. The counts rounded upwards are locally constant from the right. -/
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology
namespace YMCS.Torus

theorem continuous_wilson_coupling (M : Shape) (k : ℤ) :
    Continuous (fun β : ℝ => Z M β k) := by
  let f := fun (β : ℝ) (U : Field M) => density β k U
  have h : Continuous f.uncurry := by
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_fst.mul (energy_continuous.comp continuous_snd)).neg)).mul
        ((determinant_continuous k).comp continuous_snd)
  simpa only [f,Z,Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := prior M) (f := f) h isCompact_univ)

lemma round_stable_right {r x : ℝ} (p : 0 < r) (q : 0 < x) :
    ∀ᶠ y in 𝓝[>] x, ⌊r/y⁻¹⌋₊ = ⌊r/x⁻¹⌋₊ := by
  have h : Tendsto (fun y : ℝ => r*y) (𝓝[>] x) (𝓝 (r*x)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds (Nat.lt_floor_add_one (r*x)))]
    with y hy b
  rw [div_inv_eq_mul,div_inv_eq_mul]
  have z : r*x ≤ r*y := mul_le_mul_of_nonneg_left (le_of_lt hy) p.le
  exact Nat.floor_eq_iff (le_trans (mul_pos p q).le z) |>.mpr
    ⟨(Nat.floor_le (mul_pos p q).le).trans z,b⟩

end YMCS.Torus
