import WilsonSpacePlaceModes
/-!
# Exact spatial Fourier inversion and total centered mass
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


variable {G : Type} [AddCommGroup G] [Fintype G]
    {K : G → ℂ} (a : LinkRP.formPositive (fun x y => K (x-y)))


theorem reconstruct (K : G → ℂ) (v : G) :
    (∑ χ : AddChar G ℂ, conj (χ v) * coefficient K χ) = K v := by
  have r (x : G) (χ : AddChar G ℂ) :
      conj (χ v) * (χ x * K x) = χ (x-v) * K x := by
    rw [χ.map_sub_eq_div,div_eq_mul_inv,Complex.inv_eq_conj (χ.norm_apply v)]
    ring
  have h (x : G) :
      (∑ χ : AddChar G ℂ, χ (x-v) * K x) =
        if x = v then (Fintype.card G:ℂ) * K v else 0 := by
    rw [← sum_mul,AddChar.sum_apply_eq_ite]
    by_cases a : x = v
    · simp [a]
    simp [sub_eq_zero,a]
  unfold coefficient
  simp_rw [← mul_div_assoc,mul_sum,r]
  rw [← sum_div,sum_comm]
  simp_rw [h]
  simp [Fintype.card_ne_zero]

include a

theorem modes (v : G) :
    (∑ χ : AddChar G ℂ, conj (χ v) * (power K χ : ℂ)) = K v := by
  simp_rw [(mode_positive a _).2]
  exact reconstruct K v

theorem modes_real (v : G) :
    (K v).re = ∑ χ : AddChar G ℂ, (χ v).re * power K χ := by
  rw [← modes a v,Complex.re_sum]
  simp

theorem mass : (∑ χ : AddChar G ℂ, power K χ) = (K 0).re := by
  rw [modes_real a]
  simp

#print axioms reconstruct
#print axioms modes
#print axioms modes_real
#print axioms mass
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
