import WilsonSpacePlaceTravel
/-!
# A translation cost and its spatial momentum tail
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


variable {G : Type} [AddCommGroup G] [Fintype G]
    {K : G → ℂ} (a : LinkRP.formPositive (fun x y => K (x-y)))


def loss (K : G → ℂ) (v : G) := (K 0).re - (K v).re

def mileage (K : G → ℂ) (v : G) :=
  ∑ χ : AddChar G ℂ, phase χ v * power K χ

def tail (K : G → ℂ) (e : G) (L R : ℝ) :=
  ∑ χ : AddChar G ℂ, if R < L * phase χ e then power K χ else 0

include a

theorem loss_modes (v : G) :
    loss K v = ∑ χ : AddChar G ℂ, (1 - (χ v).re) * power K χ := by
  simp_rw [loss,← mass a,modes_real a v,← sum_sub_distrib,sub_mul,one_mul]

theorem loss_bounds (v : G) : 0 ≤ loss K v ∧ loss K v ≤ mileage K v := by
  rw [loss_modes a]
  refine ⟨sum_nonneg (fun χ _ => mul_nonneg (phase_cost χ v).1 (mode_positive a χ).1),
    sum_le_sum ?_⟩
  exact fun χ _ => mul_le_mul_of_nonneg_right (phase_cost χ v).2 (mode_positive a χ).1

theorem mileage_add (x y : G) : mileage K (x+y) ≤ mileage K x + mileage K y := by
  rw [mileage,mileage,mileage,← sum_add_distrib]
  apply sum_le_sum
  intro χ _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (phase_add χ x y) (mode_positive a χ).1

theorem mileage_price (e : G) {L R : ℝ} (l : 0 < L) (r : 0 ≤ R) (m : ℤ) :
    mileage K (m • e) ≤ |(m:ℝ)| / L * R * (K 0).re + 2 * tail K e L R := by
  rw [mileage,← mass a,tail,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro χ _
  have z := (mode_positive a χ).1
  split
  · exact (mul_le_mul_of_nonneg_right (phase_bound χ _) z).trans
      (le_add_of_nonneg_left (by positivity))
  rename_i h
  rw [mul_zero,add_zero,div_mul_eq_mul_div,mul_div_assoc]
  have u := (le_div_iff₀' l).mpr (le_of_not_gt h)
  exact mul_le_mul_of_nonneg_right ((phase_zsmul χ e m).trans
    (mul_le_mul_of_nonneg_left u (abs_nonneg _))) z

#print axioms loss_modes
#print axioms loss_bounds
#print axioms mileage_add
#print axioms mileage_price
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
