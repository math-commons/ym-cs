import WilsonSpaceSymmetry
/-!
# A weak graph test on analytic states differentiates every scalar orbit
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


def Tests (φ : Point → E) (x y : E) :=
  ∀ (p : ℕ) (z : ℂ), z ∈ zone →
    ⟪deriv (state φ p) z,x⟫_ℂ = ⟪state φ p z,y⟫_ℂ

theorem graph_tests (d : graphAt u x y) : Tests φ x y :=
  fun p _ h => graph_symm u (state_generator u p h) d

theorem weak_derivative (e : Tests φ x y) (p : ℕ) {z : ℂ} (h : z ∈ zone) (s : ℝ) :
    HasDerivAt (fun t => ⟪state φ p z,u.evolution t x⟫_ℂ)
      ⟪state φ p z,u.evolution s (Complex.I • y)⟫_ℂ s := by
  have q := (u.orbit_deriv p h (-s)).scomp (h:=fun t : ℝ => -t) s (hasDerivAt_neg s)
  have r := HasDerivAt.inner ℂ q (hasDerivAt_const s x)
  simp only [Function.comp_apply,neg_smul,one_smul,inner_zero_right,zero_add,inner_neg_left,
    inner_smul_left,Complex.conj_I,neg_mul,neg_neg,e p _ (move_zone _ h (-s)),evolve_dual] at r
  rw [← evolve_dual,inner_smul_right,u.evolve_state p h]
  exact r

#print axioms Tests
#print axioms graph_tests
#print axioms weak_derivative
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
