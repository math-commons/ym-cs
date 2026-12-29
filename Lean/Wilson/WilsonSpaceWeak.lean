import WilsonSpaceElement
/-!
# Holomorphy for scalar overlaps with an arbitrary Hilbert vector
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)


include u

theorem Represents.local_uniform (p : ℕ) {x : E} {y : ℕ → E}
    (d : Tendsto y atTop (𝓝 x)) :
    TendstoLocallyUniformlyOn (fun n z => ⟪y n,state φ p z⟫_ℂ)
      (fun z => ⟪x,state φ p z⟫_ℂ) atTop zone := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact zone_open).mpr
  intro K h a
  have c₀ : ContinuousOn (state φ p) K :=
    fun _ b => (u.continuous_state p (h b)).continuousWithinAt
  obtain ⟨D,w⟩ := a.exists_bound_of_continuousOn c₀
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε e
  have t := (((tendsto_const_nhds (x:=x)).sub d).norm.mul_const D)
  rw [sub_self,norm_zero,zero_mul] at t
  filter_upwards [t.eventually (gt_mem_nhds e)] with n b
  intro z hz
  rw [dist_eq_norm,← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans_lt
    ((mul_le_mul_of_nonneg_left (w z hz) (norm_nonneg _)).trans_lt b)

theorem Represents.weak (p : ℕ) (x : E) :
    AnalyticOnNhd ℂ (fun z => ⟪x,state φ p z⟫_ℂ) zone := by
  obtain ⟨y,b,d⟩ := mem_closure_iff_seq_limit.mp (u.total x)
  have r := (u.local_uniform p d).differentiableOn
    (Eventually.of_forall (fun n => u.element_span p (b n))) zone_open
  exact r.analyticOnNhd zone_open

#print axioms Represents.local_uniform
#print axioms Represents.weak
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
