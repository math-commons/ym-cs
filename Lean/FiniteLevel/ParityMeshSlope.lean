import ParityMeshTurn
/-!
# The diagonal regulator average converges to the positive slope
-/
set_option autoImplicit false
noncomputable section
open Finset Real MeasureTheory Filter
open scoped Classical ComplexConjugate Topology
namespace YMCS.Curvature.Block.Wilson.Quadrature
open YMCS.Terminal.Band hiding volume
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
open Bloch
variable {L : ℕ+}

theorem slope_average :
    (∫ p, localSlope p ∂measureBox) / (2*π)^3 = SlopeSign.slope := by
  rw [SlopeSign.slope]
  simp only [localSlope,integral_const_mul]

theorem midpoint_limit {f : Triple → ℝ} (h : Continuous f) {M : ℕ → ℕ+}
    (t : Tendsto (fun j => (M j).val) atTop atTop) :
    Tendsto (fun j => midpoint f (M j)) atTop (𝓝 ((∫ p, f p ∂measureBox) / (2*π)^3)) := by
  have r : Tendsto (fun j => radius (M j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp t)
  apply Metric.tendsto_nhds.mpr
  intro ε a
  have c : IsCompact box := isCompact_Icc
  obtain ⟨δ,p,u⟩ := Metric.uniformContinuousOn_iff.mp
    (c.uniformContinuousOn_of_continuous h.continuousOn) (ε/2) (half_pos a)
  filter_upwards [r.eventually (gt_mem_nhds p)] with j hj
  rw [dist_comm,Real.dist_eq]
  exact lt_of_le_of_lt (quadrature _ h (fun x hx y hy e => (u x hx y hy (e.trans_lt hj)).le))
    (half_lt_self a)

theorem slope_limit {M : ℕ → ℕ+}
    (t : Tendsto (fun j => (M j).val) atTop atTop) (e : ∀ j, Even (M j).val) :
    Tendsto (fun j => Differences.meanSlope (M j)) atTop (𝓝 SlopeSign.slope) := by
  have c : Continuous localSlope := continuous_const.mul SlopeSign.radial_continuous
  simp only [fun j => actual_midpoint (e j),← slope_average]
  exact midpoint_limit c t

#print axioms slope_average
#print axioms midpoint_limit
#print axioms slope_limit
end YMCS.Curvature.Block.Wilson.Quadrature
end
