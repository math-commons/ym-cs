import WilsonSpaceCommuteSlide
/-!
# Weak commutation for real time at arbitrary Euclidean dates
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

variable {A : E ≃ₗᵢ[ℂ] E}

variable [CompleteSpace E]


include u

theorem time_inverse (a : ℝ) (x : E) :
    (u.evolution a).symm x = u.evolution (-a) x := by
  apply (u.evolution a).injective
  rw [LinearIsometryEquiv.apply_symm_apply,← u.evolves_add,add_neg_cancel,u.evolves_zero]

theorem weak_commutation (h : Hankel φ A) (p q : ℕ) (s t : Date) (b : ℝ) :
    ⟪packet φ p s.val,A (u.evolution b (packet φ q t.val))⟫_ℂ =
    ⟪packet φ p s.val,u.evolution b (A (packet φ q t.val))⟫_ℂ := by
  have l := slide u h s t p q (tube_imaginary s t b)
  dsimp only at l
  rw [map_mul,Complex.conj_ofReal,Complex.conj_I,← neg_mul_eq_mul_neg,← neg_mul,← Complex.ofReal_neg] at l
  have y := (u.evolution b).symm.inner_map_eq_flip (packet φ p s.val) (A (packet φ q t.val))
  rw [LinearIsometryEquiv.symm_symm,time_inverse] at y
  rw [← y]
  simp only [packet,u.evolve_state _ (position_zone s.2),u.evolve_state _ (position_zone t.2)]
  exact l

#print axioms time_inverse
#print axioms weak_commutation
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
