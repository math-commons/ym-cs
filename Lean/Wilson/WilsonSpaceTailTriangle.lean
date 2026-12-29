import WilsonSpaceSourcePoint
/-!
# Spatial increments obey a uniform squared triangle bound
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


variable {G : Type} [AddCommGroup G] [Fintype G]
    {K : G → ℂ} (a : LinkRP.formPositive (fun x y => K (x-y)))


lemma phase_square (χ : AddChar G ℂ) (v : G) : phase χ v ^ 2 = 2 * (1-(χ v).re) := by
  rw [phase,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    χ.norm_apply,Complex.normSq_one,map_one,mul_one]
  ring

lemma phase_triangle (χ : AddChar G ℂ) (x y : G) :
    1 - (χ x).re ≤ 2*((1-(χ (x-y)).re)+(1-(χ (-y)).re)) := by
  have a := phase_add χ (x-y) y
  rw [sub_add_cancel] at a
  have j := pow_le_pow_left₀ (show 0 ≤ phase χ x from norm_nonneg _) a 2
  have h : phase χ x ^ 2 ≤ 2*(phase χ (x-y)^2 + phase χ y^2) := by
    nlinarith only [j,sq_nonneg (phase χ (x-y)-phase χ y)]
  rw [← phase_neg χ y,phase_square,phase_square,phase_square] at h
  linarith only [h]

include a in
theorem loss_triangle (x y : G) : loss K x ≤ 2*(loss K (x-y) + loss K (-y)) := by
  simp_rw [loss_modes a]
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro χ _
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (phase_triangle χ x y) (mode_positive a χ).1

#print axioms phase_square
#print axioms phase_triangle
#print axioms loss_triangle
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
