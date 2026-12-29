import WilsonSpaceStone
/-!
# The analytic vector pairs already determine the entire adjoint graph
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


def nodes (φ : Point → E) (x : Point) : E × E :=
  (φ x,deriv (state φ x.1) x.2.val)

def fragment (φ : Point → E) := Submodule.span ℂ (Set.range (nodes φ))

theorem fragment_le : fragment φ ≤ (generator u).graph := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨p,z,h⟩,rfl⟩
  exact (generator_iff u _ _).mpr (by
    simpa only [state_value p h] using state_generator u p h)

include u in
theorem fragment_adjoint : (fragment φ).adjoint = (generator u).graph := by
  ext ⟨x,y⟩
  rw [Submodule.mem_adjoint_iff,generator_iff]
  refine ⟨fun r => (graph_iff_tests u x y).mpr ?_,fun d a b s => ?_⟩
  · intro p z h
    rw [state_value p h]
    exact sub_eq_zero.mp (r _ _ (show nodes φ (p,⟨z,h⟩) ∈ fragment φ from
      Submodule.subset_span (Set.mem_range_self _)))
  exact sub_eq_zero.mpr (graph_symm u ((generator_iff u _ _).mp (fragment_le u s)) d)

#print axioms fragment
#print axioms fragment_le
#print axioms fragment_adjoint
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
