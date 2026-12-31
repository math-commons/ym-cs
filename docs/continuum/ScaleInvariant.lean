import ScaleFlux
import Mathlib.Analysis.Calculus.ParametricIntegral
/-!
# The integrated radial Jacobian is constant for positive scales
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace YMCS.Terminal.Band.Scale
variable {t : ℝ}

lemma rate_cont (ht : 0 < t) : Continuous (rate t) := by
  unfold rate
  exact Continuous.div (by unfold J jac even B sq sine cosine; fun_prop)
    (by unfold M even B sq sine; fun_prop) (fun q => (pow_pos (positive q ht) _).ne')

theorem rate_zero (ht : 0 < t) : (∫ q, rate t q ∂measureBox) = 0 := by
  have e : (fun q : Triple => ∑ i, fderiv ℝ (flux t i) q (Pi.single i 1)) = rate t := by
    funext q
    simp only [flux_partial ht,rate_sum]
  have a := integral_divergence_of_hasFDerivAt_off_countable' (n := 2)
    (fun _ => -π) (fun _ => π) (fun _ => neg_le_self pi_pos.le) (flux t)
    (fun i => fderiv ℝ (flux t i)) ∅ Set.countable_empty
    (fun i => (flux_diff ht i).continuous.continuousOn)
    (fun x _ i => ((flux_diff ht i) x).hasFDerivAt)
    (by rw [e]; exact (rate_cont ht).integrableOn_Icc)
  rw [e] at a
  refine a.trans (sum_eq_zero fun i _ => ?_)
  simp [flux]

def total (t : ℝ) := ∫ q, density t q ∂measureBox

theorem total_deriv (ht : 0 < t) : HasDerivAt total 0 t := by
  let S := Set.Icc (t/2) (t+1)
  have u : S ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have p : ∀ x ∈ S, 0 < x := fun x hx => lt_of_lt_of_le (half_pos ht) hx.1
  have c : ContinuousOn (fun z : ℝ × Triple => rate z.1 z.2) (S ×ˢ box) := by
    unfold rate
    exact ContinuousOn.div (by unfold J jac even B sq sine cosine; fun_prop)
      (by unfold M even B sq sine; fun_prop)
      (fun z hz => (pow_pos (positive z.2 (p z.1 hz.1)) _).ne')
  obtain ⟨C,hC⟩ := (IsCompact.prod (show IsCompact S from isCompact_Icc)
    (show IsCompact box from isCompact_Icc)).exists_bound_of_continuousOn c
  rw [← rate_zero ht]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=measureBox)
    (bound:=fun _ => C) (F:=density) (F':=rate) u _ _ _ _ _ _).2
  · filter_upwards [u] with x hx using (density_cont (p x hx)).aestronglyMeasurable
  · exact (density_cont ht).integrableOn_Icc
  · exact (rate_cont ht).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=MeasureTheory.volume) (s:=box) measurableSet_Icc] with q hq
    exact fun x hx => hC (x,q) ⟨hx,hq⟩
  · exact continuous_const.integrableOn_Icc
  · exact ae_of_all _ fun q x hx => density_deriv q (p x hx)

theorem invariant (ht : 0 < t) : total t = ∫ q, radial q ∂measureBox := by
  have r : total t = total 1 := isOpen_Ioi.is_const_of_deriv_eq_zero
    (convex_Ioi (0:ℝ)).isPreconnected
    (fun _ h => (total_deriv h).differentiableAt.differentiableWithinAt)
    (fun _ h => (total_deriv h).deriv) ht (show (0:ℝ) < 1 from zero_lt_one)
  rw [r,total,density_unit]

#print axioms invariant

end YMCS.Terminal.Band.Scale
end
