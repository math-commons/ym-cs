import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp

open Filter Topology Set
open scoped ContDiff
namespace YMCS.Stationary
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Hessian for the implicit function theorem can be read from
the compact curve comparison at a minimum. -/
theorem ray {f : E → ℝ} (h : ContDiffAt ℝ ω f 0) (z : fderiv ℝ f 0 = 0) (v : E) :
    Tendsto (fun t : ℝ => 2 * (f (t • v) - f 0) / t^2) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ f) 0 v v)) := by
  have line (t : ℝ) : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa using (hasDerivAt_id' t).smul_const v
  have lt : Tendsto (fun s : ℝ => s • v) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (line 0).continuousAt.continuousWithinAt (s := {0}ᶜ) |>.tendsto
  have hf : ContDiffAt ℝ ω (fderiv ℝ f) 0 := h.fderiv_right (by simp)
  have d := (hf.differentiableAt (by simp)).hasFDerivAt
  have der : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • v) v)
      (fderiv ℝ (fderiv ℝ f) 0 v v) 0 := by
    have e : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • v)) (fderiv ℝ (fderiv ℝ f) 0 v) 0 := by
      exact (show HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) ((0:ℝ) • v) by
        simpa using d).comp_hasDerivAt 0 (line 0)
    simpa using e.clm_apply (hasDerivAt_const (0:ℝ) v)
  refine HasDerivAt.lhopital_zero_nhdsNE
    (f' := fun t => 2 * fderiv ℝ f (t • v) v) (g' := fun t => 2*t) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [lt.eventually (h.eventually (by simp))] with t ht
    exact (((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (line t)).sub_const (f 0)).const_mul 2
  · exact Eventually.of_forall fun t => by simpa [sq,two_mul] using! (hasDerivAt_id' t).mul (hasDerivAt_id' t)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero ht
  · simpa using ((h.continuousAt.tendsto.comp lt).sub_const (f 0)).const_mul 2
  · simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := ({0}:Set ℝ)ᶜ) (tendsto_id (α := ℝ) (x := 𝓝 0))).pow 2)
  · rw [hasDerivAt_iff_tendsto_slope_zero] at der
    refine der.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ne : t ≠ (0:ℝ) := ht
    simp only [zero_add,zero_smul,z,zero_apply,sub_zero,smul_eq_mul]
    field_simp

end
end YMCS.Stationary
