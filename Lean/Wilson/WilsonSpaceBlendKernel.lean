import WilsonSpacePlaceCriterion
/-!
# Spatially smeared Wilson covariance with arbitrary complex weights
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


variable {A B G : Type} [Fintype A] [Fintype B] [Fintype G]
    {v : A → ℂ} {w : B → ℂ} {M : ℝ}


def stencil (v : A → ℂ) (w : B → ℂ) (X : A → B → ℂ) :=
  ∑ a, ∑ b, v a * conj (w b) * X a b

theorem stencil_sub (v : A → ℂ) (w : B → ℂ) (X Y : A → B → ℂ) :
    stencil v w X - stencil v w Y = stencil v w (fun a b => X a b - Y a b) := by
  simp [stencil,mul_sub,sum_sub_distrib]

theorem stencil_bound (X : A → B → ℂ) (e : ∀ a b, ‖X a b‖ ≤ M) :
    ‖stencil v w X‖ ≤ (∑ a, ‖v a‖) * (∑ b, ‖w b‖) * M := by
  rw [stencil,sum_mul_sum,sum_mul]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro a _
  rw [sum_mul]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro b _
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (e _ _) (by positivity)

theorem stencil_unit (a : (∑ i, ‖v i‖) ≤ 1) (b : (∑ i, ‖w i‖) ≤ 1)
    (d : 0 ≤ M) {X : A → B → ℂ} (e : ∀ i j, ‖X i j‖ ≤ M) :
    ‖stencil v w X‖ ≤ M :=
  (stencil_bound X e).trans (mul_le_of_le_one_left d
    (mul_le_one₀ a (by positivity) b))

#print axioms stencil_sub
#print axioms stencil_bound
#print axioms stencil_unit
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
