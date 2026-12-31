import ParityWickTrace
import WickMatrices
/-!
# From microscopic quadratic forms to the Gaussian noise space

The coordinates V may have any linear relations. The Gram matrix C
returns the noise-space trace to the microscopic indices.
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

def read (V : ι → E) (z : E) : ι → ℝ := fun i => ⟪V i,z⟫
def emit (V : ι → E) (a : ι → ℝ) : E := ∑ i, a i • V i
def gram (V : ι → E) : Matrix ι ι ℝ := Matrix.of fun i j => ⟪V i,V j⟫
def quad (X : Matrix ι ι ℝ) (a : ι → ℝ) := a ⬝ᵥ (X *ᵥ a)

variable (V : ι → E) (X Y K : Matrix ι ι ℝ)

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem gram_symm : (gram V)ᵀ = gram V := by
  ext i j
  exact real_inner_comm _ _

omit [FiniteDimensional ℝ E] in
lemma read_emit (a : ι → ℝ) : read V (emit V a) = gram V *ᵥ a := by
  ext i
  simp only [read,emit,inner_sum,real_inner_smul_right,Matrix.mulVec,dotProduct,gram,
    Matrix.of_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _

omit [FiniteDimensional ℝ E] in
lemma emit_inner (a : ι → ℝ) (z : E) : ⟪emit V a,z⟫ = a ⬝ᵥ read V z := by
  simp only [emit,sum_inner,real_inner_smul_left,dotProduct,read]

omit [FiniteDimensional ℝ E] [Fintype ι] in
lemma read_add (x y : E) : read V (x+y) = read V x + read V y := by
  ext; simp [read,inner_add_right]

def op : E →L[ℝ] E := LinearMap.toContinuousLinearMap {
  toFun z := emit V (X *ᵥ read V z)
  map_add' := by
    intro z w
    simp only [read_add,Matrix.mulVec_add,emit,Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' := by
    intro r z
    have e : read V (r • z) = r • read V z := by ext; simp [read,real_inner_smul_right]
    simp only [e,Matrix.mulVec_smul,emit,Pi.smul_apply,smul_eq_mul,smul_sum,mul_smul,
      RingHom.id_apply] }

lemma op_apply (z : E) : op V X z = emit V (X *ᵥ read V z) := rfl

omit [FiniteDimensional ℝ E] in
lemma swap {X : Matrix ι ι ℝ} (hx : Xᵀ = X) (x y : ι → ℝ) :
    (X *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (X *ᵥ y) := by
  rw [← Matrix.vecMul_transpose, hx, Matrix.dotProduct_mulVec]

lemma op_symm {X : Matrix ι ι ℝ} (hx : Xᵀ = X) :
    (op V X).toLinearMap.IsSymmetric := by
  intro z w
  change ⟪op V X z,w⟫ = ⟪z,op V X w⟫
  rw [op_apply,op_apply,emit_inner,real_inner_comm,emit_inner,swap hx,dotProduct_comm]

lemma op_mul : (op V X).comp (op V Y) = op V (X * gram V * Y) := by
  ext z
  simp only [ContinuousLinearMap.comp_apply,op_apply,read_emit,Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

lemma quad_read (z : E) : quad X (read V z) = Wick.Q (op V X) z := by
  rw [quad,Wick.Q,op_apply,real_inner_comm,emit_inner,dotProduct_comm]

theorem op_trace : Wick.tr (op V X) = (X * gram V).trace := by
  let b := stdOrthonormalBasis ℝ E
  rw [Wick.tr_sum _ b]
  simp only [Wick.mode,ContinuousLinearMap.comp_apply,innerSL_apply_apply,op_apply,
    emit,inner_sum,real_inner_smul_right,Matrix.mulVec,dotProduct,read,sum_mul]
  rw [sum_comm]
  unfold Matrix.trace
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [Matrix.diag_apply,Matrix.mul_apply,gram,Matrix.of_apply]
  apply sum_congr rfl
  intro j _
  simp only [mul_assoc,← mul_sum]
  rw [b.sum_inner_mul_inner]
#print axioms gram_symm
#print axioms op_symm
#print axioms op_mul
#print axioms op_trace

end YMCS.CloverTail.Moments
end
