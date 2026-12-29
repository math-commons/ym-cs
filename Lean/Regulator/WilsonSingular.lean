import WilsonSquare

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}

open ContinuousLinearMap

abbrev Vec (N : Shape) := EuclideanSpace ℂ (State N)
abbrev act (A : Kernel N) : Vec N →L[ℂ] Vec N := toEuclideanCLM (𝕜 := ℂ) (n := State N) A

def quadratic (x : Vec N) (A : Kernel N) : ℝ := RCLike.re (inner ℂ x (act A x))

lemma adjoint_sq (x : Vec N) (A : Kernel N) :
    quadratic x (star A * A) = ‖act A x‖^2 := by
  unfold quadratic act
  rw [map_mul,map_star,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    adjoint_inner_right,inner_self_eq_norm_sq]

lemma add_q (x : Vec N) (A B : Kernel N) :
    quadratic x (A+B) = quadratic x A + quadratic x B := by
  simp only [quadratic,act,map_add,_root_.add_apply,inner_add_right]

lemma one_q (x : Vec N) : quadratic x 1 = ‖x‖^2 := by
  rw [quadratic,act,map_one,one_apply_eq_self,inner_self_eq_norm_sq]

lemma singular_identity (x : Vec N) :
    4 * ‖act (dirac (1 : Field N)) x‖^2 = 4 * ‖x‖^2 +
    2 * (‖act (mixed N 0 1) x‖^2 + ‖act (mixed N 0 2) x‖^2 + ‖act (mixed N 1 2) x‖^2) := by
  have e := congrArg (quadratic x) (square N)
  rw [adjoint_sq] at e
  have d (A : Kernel N) : act (A+A) x = (2 : ℕ) • act A x := by
    rw [two_smul,act,map_add,_root_.add_apply]
  rw [d,← Nat.cast_smul_eq_nsmul ℝ,norm_smul] at e
  simp only [show (4 : ℕ) = 2+2 from rfl,add_smul,two_smul,add_q,one_q,adjoint_sq] at e
  norm_num at e
  linarith

lemma mixed_bound (x : Vec N) (i j : Axis) : ‖act (mixed N i j) x‖^2 ≤ 16 * ‖x‖^2 := by
  have d (k : Axis) : ‖dif N k‖ ≤ 2 := calc
    _ ≤ ‖(1 : Kernel N)‖ + ‖trans N k‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_one,CStarRing.norm_of_mem_unitary (trans_unitary N k)]; norm_num
  have h : ‖act (mixed N i j)‖ ≤ 4 := calc
    _ = ‖mixed N i j‖ := l2_opNorm_toEuclideanCLM _
    _ ≤ ‖dif N i‖ * ‖dif N j‖ := norm_mul_le _ _
    _ ≤ 2*2 := mul_le_mul (d i) (d j) (norm_nonneg _) (by norm_num)
    _ = 4 := by norm_num
  have p := pow_le_pow_left₀ (norm_nonneg _) (((act (mixed N i j)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg x))) 2
  linarith

theorem singular (x : Vec N) :
    ‖x‖ ≤ ‖act (dirac (1 : Field N)) x‖ ∧ ‖act (dirac (1 : Field N)) x‖ ≤ 5 * ‖x‖ := by
  have e := singular_identity x
  constructor
  · apply le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) (norm_nonneg _)
    linarith only [e,sq_nonneg ‖act (mixed N 0 1) x‖,sq_nonneg ‖act (mixed N 0 2) x‖,
      sq_nonneg ‖act (mixed N 1 2) x‖]
  · apply le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) (by positivity)
    linarith only [e,mixed_bound x 0 1,mixed_bound x 0 2,mixed_bound x 1 2]

theorem upper (N : Shape) : ‖dirac (1 : Field N)‖ ≤ 5 := by
  rw [← l2_opNorm_toEuclideanCLM]
  exact opNorm_le_bound _ (by norm_num) fun x => (singular x).2


end
end YMCS.Torus.WilsonFree
