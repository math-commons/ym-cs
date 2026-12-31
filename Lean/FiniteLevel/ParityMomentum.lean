import ParityAxis
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The sign of the actual transverse Wilson bubble at small positive momentum.
The color and spin trace conventions are those of SlopeVertex. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter
open scoped Topology
namespace YMCS.Terminal.Band.SlopeSign

def derivativeAt (t : ℝ) (q : Triple) : ℂ :=
  let x := step q 2 t
  (-2 : ℂ) * (prop q * vertex q 0 * prop x * vertex x 2 * prop x * vertex q 1).trace

lemma derivativeAt_zero (q : Triple) : derivativeAt 0 q = point q 0 2 1 := by
  simp only [derivativeAt, step_zero, point_eq]

lemma at_momentum (q : Triple) (t : ℝ) :
    HasDerivAt (bubble q 0 2 1) (derivativeAt t q) t := by
  let r := step q 2 t
  have h := response (L := prop q * vertex q 0) (R := vertex q 1)
    (g := fun s => prop (step r 2 s)) (symbol_d r 2)
    (fun _ => (inverse_symbol _).1) (inverse_symbol _).2 (prop_d r 2)
  simp only [step_zero] at h
  have sh (s : ℝ) : step r 2 (s-t) = step q 2 s := by
    funext i
    by_cases e : i = 2 <;> simp [r, step, e]
  have w := h
  rw [← sub_self t] at w
  simpa only [bubble, sh] using! w.comp_sub_const t t

lemma step_cont : Continuous (fun p : ℝ × Triple => step p.2 2 p.1) := by
  apply continuous_pi
  intro i
  by_cases h : i = 2 <;> simp only [step, h, if_true, if_false] <;> fun_prop

lemma deriv_cont : Continuous (fun p : ℝ × Triple => derivativeAt p.1 p.2) := by
  have u := (prop_c.matrix_mul (vertex_c 0)).comp (continuous_snd (X := ℝ))
  have v := prop_c.comp step_cont
  have w := (vertex_c 2).comp step_cont
  have z := (vertex_c 1).comp (continuous_snd (X := ℝ))
  exact continuous_const.mul ((((u.matrix_mul v).matrix_mul w).matrix_mul v).matrix_mul z).matrix_trace

lemma integrand_cont (t : ℝ) : Continuous (fun q => bubble q 0 2 1 t) := by
  have h : Continuous (fun q : Triple => step q 2 t) :=
    step_cont.comp (continuous_const.prodMk continuous_id)
  exact continuous_const.mul ((((prop_c.matrix_mul (vertex_c 0)).matrix_mul
    (prop_c.comp h)).matrix_mul (vertex_c 1)).matrix_trace)

def integrated (t : ℝ) := ∫ q, bubble q 0 2 1 t ∂measureBox

theorem integrated_d : HasDerivAt integrated (band measureBox 0 2 1) 0 := by
  have hb : IsCompact box := isCompact_Icc
  let s := Set.Icc (-1 : ℝ) 1
  have hs : s ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hb).exists_bound_of_continuousOn
    (s := s ×ˢ box) deriv_cont.continuousOn
  let F := fun t q => bubble q 0 2 1 t
  have H : ∀ᵐ q ∂measureBox, ∀ x ∈ s, ‖derivativeAt x q‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := MeasureTheory.volume) (s := box) measurableSet_Icc]
      with q hq x hx
    exact hC (x,q) ⟨hx,hq⟩
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := measureBox) (F := F) (F' := derivativeAt) (bound := fun _ => C) hs
    (.of_forall fun x => (integrand_cont x).aestronglyMeasurable)
    ((integrand_cont 0).continuousOn.integrableOn_compact hb)
    (show AEStronglyMeasurable (derivativeAt 0) measureBox by
      rw [show derivativeAt 0 = fun q => point q 0 2 1 from funext derivativeAt_zero]
      exact (point_c 0 2 1).aestronglyMeasurable)
    H (continuous_const.continuousOn.integrableOn_compact hb)
    (.of_forall fun q t _ => at_momentum q t)
  simpa only [derivativeAt_zero, integrated, F, band] using! key.2

def transverse (t : ℝ) := (integrated t / factor).re

theorem transverse_d : HasDerivAt transverse (-slope) 0 := by
  have h := integrated_d.mul_const factor⁻¹
  rw [← div_eq_mul_inv, axis_response] at h
  simpa only [transverse, div_eq_mul_inv, Complex.reCLM_apply, Complex.neg_re,
    Complex.ofReal_re, Function.comp_def] using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h

theorem transverse_drop :
    ∀ᶠ t in 𝓝[>] (0:ℝ), transverse t < transverse 0 - t * (slope/2) := by
  have f := transverse_d.tendsto_slope_zero_right.eventually
    (gt_mem_nhds (show -slope < -(slope/2) by linarith [slope_pos]))
  filter_upwards [f, self_mem_nhdsWithin] with t ht pos
  have hp : 0 < t := pos
  rw [zero_add, smul_eq_mul, inv_mul_lt_iff₀ hp] at ht
  linarith

/-- Subtract opposite momenta. No information on the constant term is needed. -/
theorem odd_response :
    ∀ᶠ t in 𝓝[>] (0:ℝ), transverse t - transverse (-t) < -t * slope := by
  have k : HasDerivAt transverse (-slope) (-(0:ℝ)) := by simpa using transverse_d
  have hn : HasDerivAt (fun t => transverse (-t)) slope 0 := by
    simpa [Function.comp_def] using k.comp 0 (hasDerivAt_id' (0:ℝ)).neg
  have f := (transverse_d.fun_sub hn).tendsto_slope_zero_right.eventually
    (gt_mem_nhds (show -slope - slope < -slope by linarith [slope_pos]))
  filter_upwards [f, self_mem_nhdsWithin] with t ht ht'
  have hp : 0 < t := ht'
  simp only [zero_add, neg_zero, sub_self, sub_zero, smul_eq_mul] at ht
  rw [inv_mul_lt_iff₀ hp] at ht
  linarith

#print axioms integrated_d
#print axioms transverse_d
#print axioms transverse_drop
#print axioms odd_response

end YMCS.Terminal.Band.SlopeSign
end
