import ParityDiffRatio
/-!
# Restoring both lattice volumes

The residual contains a normalized sum over fermion momenta and a
normalized sum over transfers. The reference already included one
inverse side length in the fourth-difference estimate.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Differences
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
open Bloch
variable {L : ℕ+}

def meanSlope (L : ℕ+) :=
  (∑ p : Grid L, Bloch.scalar (q p) (q p)) / (L:ℝ)^3

def loss (k : Grid L) := fermion k - meanSlope L * filters k

lemma residual_sum (k : Grid L) :
    (∑ p, residual p k) / (L:ℝ)^3 = derivative k * loss k := by
  simp only [residual,loss,fermion,meanSlope,← mul_sum,sum_sub_distrib,← sum_mul]
  ring

theorem loss_read (L : ℕ+) (n : ℕ) :
    weighted (L:=L) loss n =
      (Complex.I * (∑ p : Grid L, read (residual p) n) / (L:ℂ)^6).re := by
  rw [weighted,axialValue]
  congr 1
  simp only [read]
  rw [sum_comm (f:=fun p k => Fourier.phase L k.2.2 ^ n * (residual p k:ℂ)),
    mul_sum,sum_div]
  apply sum_congr rfl
  intro k _
  rw [derivative_kernel,weight,mul_assoc Complex.I,← Complex.ofReal_mul,← residual_sum,
    ← mul_sum]
  push_cast
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem filters_read (L : ℕ+) (n : ℕ) :
    weighted (L:=L) filters n =
      (Complex.I * read (reference (L:=L)) n / (L:ℂ)^2).re := by
  rw [weighted,axialValue,read,mul_sum,sum_div]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [derivative_kernel,weight,reference]
  push_cast
  simp only [div_eq_mul_inv,← inv_pow]
  ring

lemma norm_read (z : ℂ) (L : ℕ+) (d : ℕ) :
    |(Complex.I * z / (L:ℂ)^d).re| ≤ ‖z‖ / (L:ℝ)^d := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div,norm_mul,norm_pow,Complex.norm_I,one_mul,Complex.norm_natCast]

theorem loss_cost (m : ℕ+) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ+) (n : ℕ), L.val = 8*m.val*n →
      |weighted (L:=L) loss n| ≤ C / (L:ℝ)^3 := by
  obtain ⟨C,u,h⟩ := uniform_residual m
  refine ⟨C,u,fun L n e => ?_⟩
  have g : ‖∑ p : Grid L, read (residual p) n‖ ≤ (L:ℝ)^3 * C := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun p _ => h L n e p)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    simp [Grid]
    exact le_of_eq (by ring)
  rw [loss_read]
  refine (norm_read _ L 6).trans ?_
  refine (div_le_div_of_nonneg_right g (by positivity)).trans ?_
  have a : (0:ℝ) < L := by positivity
  field_simp
  exact le_rfl

theorem filters_cost (m : ℕ+) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ+) (n : ℕ), L.val = 8*m.val*n →
      |weighted (L:=L) filters n| ≤ C / (L:ℝ)^2 := by
  obtain ⟨C,u,h⟩ := uniform_reference m
  refine ⟨C,u,fun L n e => ?_⟩
  rw [filters_read]
  exact (norm_read _ L 2).trans (div_le_div_of_nonneg_right (h L n e) (by positivity))

#print axioms loss_read
#print axioms filters_read
#print axioms loss_cost
#print axioms filters_cost
end YMCS.Curvature.Block.Wilson.Differences
end
