import WilsonSpaceBlendFrequency
/-!
# Conservation of spatial momentum for arbitrary translated kernels
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


variable {G : Type} [AddCommGroup G] [Fintype G]
    {K : G → ℂ} (a : LinkRP.formPositive (fun x y => K (x-y)))


theorem mode_diagonal (K : G → ℂ) (χ : AddChar G ℂ) :
    modePair K χ χ = coefficient K χ := by
  unfold modePair stencil frequency
  simp_rw [map_div₀,map_natCast,div_mul_div_comm,div_mul_eq_mul_div,← sum_div]
  rw [mode_form,← sq]
  have n : (Fintype.card G:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem mode_offdiag (K : G → ℂ) {χ ψ : AddChar G ℂ} (h : χ ≠ ψ) :
    modePair K χ ψ = 0 := by
  by_contra z
  apply h
  ext v
  have e := mode_joint K χ ψ v
  have r : χ v * conj (ψ v) = 1 :=
    mul_right_cancel₀ z (e.symm.trans (one_mul _).symm)
  rw [← Complex.inv_eq_conj (ψ.norm_apply v),← div_eq_mul_inv] at r
  exact (div_eq_one_iff_eq (norm_ne_zero_iff.mp ((ψ.norm_apply v).trans_ne one_ne_zero))).mp r

theorem mode_conservation (K : G → ℂ) (χ ψ : AddChar G ℂ) :
    modePair K χ ψ = if χ = ψ then coefficient K χ else 0 := by
  by_cases h : χ = ψ
  · rw [if_pos h,h,mode_diagonal]
  rw [if_neg h,mode_offdiag K h]

#print axioms mode_diagonal
#print axioms mode_offdiag
#print axioms mode_conservation
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
