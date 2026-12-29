import WilsonSpacePacketAdjoint
/-!
# Time-smeared states span the full thermal two-point space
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

open scoped ENNReal
variable {s t θ : ℝ} {p q : ℕ}

variable (d : ∀ i j, IntegrableOn (W i j) (Set.Ioo 0 1)) 
  {f j : ℝ → ℂ}
variable [CompleteSpace E]

lemma tends_position : Tendsto position (𝓝[≠] (1/2:ℝ)) (𝓝[≠] (0:ℂ)) := by
  rw [tendsto_nhdsWithin_iff]
  have e : Continuous position := by unfold position; fun_prop
  refine ⟨?_,?_⟩
  · simpa [position] using (e.continuousWithinAt (x:=1/2) (s:={(1/2:ℝ)}ᶜ)).tendsto
  filter_upwards [self_mem_nhdsWithin] with t h
  exact Complex.ofReal_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr h) (by norm_num))

theorem Represents.total_source :
    Dense (Submodule.span ℂ {x | ∃ (p : ℕ) (f : Lp ℂ 2 clock),
      u.source d p f = x} : Set E) := by
  let K := Submodule.span ℂ {x | ∃ (p : ℕ) (f : Lp ℂ 2 clock), u.source d p f = x}
  have r : Kᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply u.detect
    rintro ⟨p,⟨w,e⟩⟩
    have t : ContinuousLinearMap.adjoint (u.source d p) x = 0 := by
      apply ext_inner_right ℂ
      intro f
      rw [ContinuousLinearMap.adjoint_inner_left,inner_zero_left]
      exact K.inner_left_of_mem_orthogonal (Submodule.subset_span ⟨p,f,rfl⟩) hx
    have v : Set.EqOn (fun a => ⟪x,state φ p a⟫_ℂ) (fun _ => 0) zone := by
      apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (u.weak p x)
        analyticOnNhd_const zone_connected zero_zone
      apply tends_position.frequently
      apply Eventually.frequently
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
        (show (0:ℝ)<1/2 by norm_num) (show (1/2:ℝ)<1 by norm_num))] with y hy
      exact u.adjoint_zero d t hy
    change ⟪x,φ (p,⟨w,e⟩)⟫_ℂ = 0
    rw [← state_value (φ:=φ) p e]
    exact v e
  intro y
  change y ∈ K.topologicalClosure
  rw [K.topologicalClosure_eq_top_iff.mpr r]
  trivial

#print axioms tends_position
#print axioms Represents.total_source
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
