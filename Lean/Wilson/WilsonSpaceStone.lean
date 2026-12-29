import WilsonSpaceIntegral
/-!
# The thermal Hamiltonian is self-adjoint on the strong derivative domain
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


theorem graph_adjoint :
    (generator u).graph.adjoint = (generator u).graph := by
  ext ⟨x,y⟩
  rw [Submodule.mem_adjoint_iff,generator_iff]
  refine ⟨fun h => (graph_iff_tests u x y).mpr ?_,fun d a b s => ?_⟩
  · intro p z v
    exact sub_eq_zero.mp (h _ _ ((generator_iff u _ _).mpr (state_generator u p v)))
  exact sub_eq_zero.mpr (graph_symm u ((generator_iff u _ _).mp s) d)

theorem self_adjoint : IsSelfAdjoint (generator u) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (generator_dense u),graph_adjoint]

theorem closed : (generator u).IsClosed := (self_adjoint u).isClosed

theorem invariant_iff (x : E) :
    (x,0) ∈ (generator u).graph ↔ ∀ s, u.evolution s x = x := by
  rw [generator_iff]
  constructor
  · intro d s
    have r := integral_equation u (graph_tests u d) s
    apply sub_eq_zero.mp
    simpa using r.symm
  intro d
  simp only [graphAt,d,smul_zero]
  exact hasDerivAt_const _ _

#print axioms graph_adjoint
#print axioms self_adjoint
#print axioms closed
#print axioms invariant_iff
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
