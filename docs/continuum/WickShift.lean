import WickAffine
import WickGram
/-!
# Exact shifted Gaussian moments in curl coordinates
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped Classical RealInnerProductSpace Matrix
namespace YMCS.CloverTail.Moments
open YMCS.Curvature.Block.Matching
open YMCS.CloverTail.Gaussian
open InnerProductSpace
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable (V : ι → E) (X Y K S : Matrix ι ι ℝ) (a : ι → ℝ)

def grad : E := (2:ℝ) • emit V (X *ᵥ a)

lemma shifted {X : Matrix ι ι ℝ} (hx : Xᵀ = X) (c : ℝ) :
    (fun z => c + quad X (a + read V z)) =
    affine (op V X) (grad V X a) (c + quad X a) := by
  funext z
  rw [affine,fluct,lin,grad,real_inner_smul_left,emit_inner,swap hx,← quad_read]
  simp only [quad,Matrix.mulVec_add,dotProduct_add,add_dotProduct]
  rw [dotProduct_comm (read V z) (X *ᵥ a),swap hx]
  ring

omit [FiniteDimensional ℝ E] in
lemma grad_dot {X : Matrix ι ι ℝ} (hx : Xᵀ = X) :
    ⟪grad V X a,grad V Y a⟫ = 4 * quad (X * gram V * Y) a := by
  rw [grad,grad,real_inner_smul_left,real_inner_smul_right,emit_inner,read_emit,swap hx]
  simp only [quad,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  ring

lemma grad_op {X : Matrix ι ι ℝ} (hx : Xᵀ = X) :
    ⟪grad V X a,op V K (grad V Y a)⟫ =
      4 * quad (X * gram V * K * gram V * Y) a := by
  rw [grad,grad,map_smul,real_inner_smul_left,real_inner_smul_right,op_apply,
    emit_inner,read_emit,read_emit,swap hx]
  simp only [quad,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  ring

lemma quad_add : quad (X + Y) a = quad X a + quad Y a := by
  simp only [quad,Matrix.add_mulVec,dotProduct_add]

lemma quad_smul (r : ℝ) : quad (r • X) a = r * quad X a := by
  simp only [quad,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

lemma quad_rev : quad Xᵀ a = quad X a := by
  rw [quad,quad,← Matrix.vecMul_transpose,Matrix.transpose_transpose,dotProduct_comm,
    Matrix.dotProduct_mulVec]

variable {X Y K S}

lemma quad_pair (hx : Xᵀ = X) (hy : Yᵀ = Y) (hs : Sᵀ = S) :
    quad (pair X Y S) a = 4 * quad (X * S * Y) a := by
  have u := quad_rev (Y * S * X) a
  simp only [Matrix.transpose_mul,hx,hy,hs,← Matrix.mul_assoc] at u
  rw [pair,quad_smul,quad_add,← u]
  ring

lemma quad_arm (hx : Xᵀ = X) (hy : Yᵀ = Y) (hk : Kᵀ = K) (hs : Sᵀ = S) :
    quad (arm X K Y S) a = 2 * quad (X * S * K * S * Y) a := by
  have u := quad_rev (Y * S * K * S * X) a
  simp only [Matrix.transpose_mul,hx,hy,hk,hs,← Matrix.mul_assoc] at u
  rw [arm,quad_add,← u,two_mul]

lemma quad_tree (hk : Kᵀ = K) (hx : Xᵀ = X) (hy : Yᵀ = Y) (hs : Sᵀ = S) :
    quad (tree K X Y S) a =
      8 * quad (X*S*K*S*Y) a + 8 * quad (Y*S*X*S*K) a + 8 * quad (K*S*Y*S*X) a := by
  have u := quad_rev (K*S*X*S*Y) a
  simp only [Matrix.transpose_mul,hx,hy,hk,hs,← Matrix.mul_assoc] at u
  rw [tree,quad_smul,quad_add,quad_add,quad_arm a hk hy hx hs,quad_arm a hk hx hy hs,
    quad_arm a hx hy hk hs,← u]
  ring

variable [MeasurableSpace E] [BorelSpace E]
variable (c d e : ℝ)
def onNoise (V : ι → E) (a : ι → ℝ) (X : Matrix ι ι ℝ) (c : ℝ) (z : E) :=
  c + quad X (a + read V z)

theorem noise_mean (hx : Xᵀ = X) :
    (Average.gaussian (stdGaussian E)).eval (onNoise V a X c) =
      c + quad X a + (X * gram V).trace := by
  unfold onNoise
  rw [shifted V a hx,affine_mean,op_trace]

theorem noise_cov (hx : Xᵀ = X) (hy : Yᵀ = Y) :
    (Average.gaussian (stdGaussian E)).cov (onNoise V a X c) (onNoise V a Y d) =
      2 * (X * gram V * Y * gram V).trace + quad (pair X Y (gram V)) a := by
  unfold onNoise
  rw [shifted V a hx,shifted V a hy,affine_cov _ _ _ _ _ _ (op_symm V hx),
    op_mul,op_trace,grad_dot V Y a hx,quad_pair a hx hy (gram_symm V)]

theorem noise_third (hk : Kᵀ = K) (hx : Xᵀ = X) (hy : Yᵀ = Y) :
    (Average.gaussian (stdGaussian E)).third
      (onNoise V a K c) (onNoise V a X d) (onNoise V a Y e) =
      tri K X Y (gram V) (gram V) (gram V) + quad (tree K X Y (gram V)) a := by
  unfold onNoise
  rw [shifted V a hk,shifted V a hx,shifted V a hy,
    affine_third _ _ _ _ _ _ _ _ _ (op_symm V hk) (op_symm V hx) (op_symm V hy),
    op_mul,op_mul,op_trace,grad_op V Y K a hx,grad_op V K X a hy,grad_op V X Y a hk,
    quad_tree a hk hx hy (gram_symm V)]
  simp only [tri,Matrix.mul_assoc]
  ring

#print axioms noise_mean
#print axioms noise_cov
#print axioms noise_third

end YMCS.CloverTail.Moments
end
