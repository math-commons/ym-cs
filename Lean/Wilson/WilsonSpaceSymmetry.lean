import WilsonSpaceGraph
/-!
# The derivative graph is symmetric and has a dense domain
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

open scoped Interval
variable {x y a b : E}


theorem generator_dense : Dense ((generator u).domain : Set E) := by
  refine u.total.mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨p,z,h⟩,rfl⟩
  have d := LinearPMap.mem_domain_of_mem_graph
    ((generator_iff u _ _).mpr (state_generator u p h))
  rw [state_value _ h] at d
  exact d

theorem graph_symm (d : graphAt u x y) (e : graphAt u a b) :
    ⟪y,a⟫_ℂ = ⟪x,b⟫_ℂ := by
  have p := HasDerivAt.inner ℂ d e
  simp_rw [LinearIsometryEquiv.inner_map_map] at p
  have z := p.unique (hasDerivAt_const _ _)
  rw [inner_smul_left,inner_smul_right,Complex.conj_I,neg_mul,← sub_eq_add_neg,
    sub_eq_zero] at z
  simpa only [u.evolves_zero] using (mul_left_cancel₀ Complex.I_ne_zero z).symm

lemma evolve_dual (s : ℝ) (x y : E) :
    ⟪u.evolution (-s) x,y⟫_ℂ = ⟪x,u.evolution s y⟫_ℂ := by
  have a := (u.evolution s).inner_map_map (u.evolution (-s) x) y
  rw [← u.evolves_add,add_neg_cancel,u.evolves_zero] at a
  exact a.symm

#print axioms generator_dense
#print axioms graph_symm
#print axioms evolve_dual
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
