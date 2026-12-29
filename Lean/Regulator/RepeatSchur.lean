import BareDet
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma square_row (z : ι → ℂ) (v : ι → ℂ) :
    ‖∑ i, z i * v i‖^2 ≤ (∑ i, ‖z i‖) * ∑ i, ‖z i‖ * ‖v i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have a := sum_mul_sq_le_sq_mul_sq univ (fun i => √‖z i‖) (fun i => √‖z i‖ * ‖v i‖)
  simp only [← mul_assoc,Real.mul_self_sqrt (norm_nonneg _),mul_pow,
    Real.sq_sqrt (norm_nonneg _)] at a
  simpa only [norm_mul] using a

lemma schur_norm (A : Matrix ι ι ℂ) (p : 0 ≤ ε)
    (a : ∀ i, ∑ j, ‖A i j‖ ≤ ε) (b : ∀ j, ∑ i, ‖A i j‖ ≤ ε) : ‖A‖ ≤ ε := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ p
  intro v
  apply le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2]
  refine (sum_le_sum (g := fun i => ε * ∑ j, ‖A i j‖ * ‖v j‖^2) (fun i _ => ?_)).trans ?_
  · change ‖(A *ᵥ (fun j => v j)) i‖ ^ 2 ≤ _
    exact (square_row (A i) (fun j => v j)).trans
      (mul_le_mul_of_nonneg_right (a i) (by positivity))
  rw [← mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ p
  rw [mul_sum]
  exact sum_le_sum fun j _ => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (b j) (sq_nonneg _)

end Repeated

end
end YMCS.Torus.Vacuum.Forest
