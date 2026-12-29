import LevelUnion
/-!
# Quaternion averages and their distance from the unit sphere
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Peak

variable {ι R : Type} [Fintype ι] [NormedDivisionRing R] [NormedAlgebra ℝ R]
  {h s d : ℝ} {U A B V : R}


structure Law (ι : Type) [Fintype ι] where
  w : ι → ℝ
  pos : ∀ i, 0 ≤ w i
  one : ∑ i, w i = 1

variable (p : Law ι)

def Law.avg (f : ι → R) := ∑ i, p.w i • f i

theorem Law.constant (x : R) : p.avg (fun _ => x) = x := by
  rw [avg,← Finset.sum_smul,p.one,one_smul]

theorem Law.sub (f g : ι → R) :
    p.avg (fun i => f i - g i) = p.avg f - p.avg g := by
  simp only [avg,smul_sub,sum_sub_distrib]

theorem Law.left (x : R) (f : ι → R) :
    p.avg (fun i => x * f i) = x * p.avg f := by
  simp only [avg,mul_sum,mul_smul_comm]

theorem Law.right (x : R) (f : ι → R) :
    p.avg (fun i => f i * x) = p.avg f * x := by
  simp only [avg,sum_mul,smul_mul_assoc]

theorem Law.norm_avg (f : ι → R) (a : ∀ i, ‖f i‖ ≤ h) : ‖p.avg f‖ ≤ h := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, p.w i * h := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_smul,Real.norm_of_nonneg (p.pos i)]
      exact mul_le_mul_of_nonneg_left (a i) (p.pos i)
    _ = h := by rw [← sum_mul,p.one,one_mul]

theorem Law.near {f : ι → R} (a : ∀ i, ‖f i - 1‖ ≤ h) :
    ‖p.avg f - 1‖ ≤ h := by
  simpa only [p.sub,p.constant] using p.norm_avg (fun i => f i - 1) a

omit [NormedAlgebra ℝ R] in
theorem opposite (a : ‖U‖ = 1) (b : ‖U - 1‖ ≤ h) : ‖(1+1:R)-U‖ ≤ 1+h^2 := by
  have t : U*((1+1)-U) = 1 - (U-1)*(U-1) := by
    simp only [mul_sub,mul_add,sub_mul,mul_one,one_mul]
    abel
  rw [← one_mul ‖_‖,← a,← norm_mul,t]
  apply (norm_sub_le _ _).trans
  rw [norm_one,norm_mul,pow_two,a]
  exact add_le_add le_rfl (mul_self_le_mul_self (norm_nonneg _) b)

theorem Law.band (f : ι → R) (a : ∀ i, ‖f i‖ = 1) (b : ∀ i, ‖f i - 1‖ ≤ h) :
    1-h^2 ≤ ‖p.avg f‖ ∧ ‖p.avg f‖ ≤ 1 := by
  refine ⟨?_,p.norm_avg _ (fun i => (a i).le)⟩
  have c := p.norm_avg (fun i => (1+1:R)-f i) (fun i => opposite (a i) (b i))
  rw [p.sub,p.constant] at c
  have d := norm_sub_norm_le ((1+1):R) (p.avg f)
  have e : ‖(1+1:R)‖ = 2 := by
    rw [← one_smul ℝ (1:R),← add_smul,norm_smul,norm_one]
    norm_num
  rw [e] at d
  linarith only [c,d]

#print axioms Law.constant
#print axioms Law.sub
#print axioms Law.left
#print axioms Law.right
#print axioms Law.norm_avg
#print axioms Law.near
#print axioms opposite
#print axioms Law.band

end YMCS.Peak
