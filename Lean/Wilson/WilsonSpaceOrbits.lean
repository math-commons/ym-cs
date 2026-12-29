import WilsonSpaceCyclic
/-!
# Cyclicity already holds for the real-time translates in any open window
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

variable [CompleteSpace E]


lemma zero_zone : (0:ℂ) ∈ zone := by norm_num [zone]

def evolDate (t : ℝ) := (t:ℂ)*Complex.I

lemma tends_evol : Tendsto evolDate (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
  rw [tendsto_nhdsWithin_iff]
  have e : Continuous evolDate := by unfold evolDate; fun_prop
  refine ⟨?_,?_⟩
  · simpa [evolDate] using (e.continuousWithinAt (x:=0) (s:={0}ᶜ)).tendsto
  filter_upwards [self_mem_nhdsWithin] with t h
  simpa [evolDate,Complex.I_ne_zero] using h

theorem Represents.cyclic_window (V : Set ℝ) (d : V ∈ 𝓝 (0:ℝ)) :
    Dense (Submodule.span ℂ {x | ∃ (p : ℕ) (t : ℝ), t ∈ V ∧
      u.evolution t (state φ p 0) = x} : Set E) := by
  refine u.cyclic _ zero_zone ?_
  intro p
  apply tends_evol.frequently
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds d] with t h
  exact ⟨p,t,h,by rw [u.evolve_state p zero_zone,zero_add]; rfl⟩

theorem Represents.cyclic_orbit :
    Dense (Submodule.span ℂ {x | ∃ (p : ℕ) (t : ℝ),
      u.evolution t (state φ p 0) = x} : Set E) := by
  simpa only [Set.mem_univ,true_and] using u.cyclic_window Set.univ univ_mem

#print axioms tends_evol
#print axioms Represents.cyclic_window
#print axioms Represents.cyclic_orbit
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
