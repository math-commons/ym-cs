import DepthPositive
import Mathlib.Analysis.Normed.Operator.Banach
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
noncomputable section
namespace YMCS.HighForm.Depth
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {A B X Y : E →L[ℝ] E}

lemma unit (h : Good A) : IsUnit A := by
  have k : Function.LeftInverse (invRoot h * invRoot h) A := fun x =>
    DFunLike.congr_fun (root_mul h) x
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨k.injective,LinearMap.injective_iff_surjective.mp k.injective⟩

lemma square_inverse (h : Good A) : invRoot h * invRoot h = Ring.inverse A := by
  calc
    _ = invRoot h * invRoot h * (A * Ring.inverse A) := by rw [Ring.mul_inverse_cancel _ (unit h),mul_one]
    _ = _ := by rw [← mul_assoc,root_mul,one_mul]

lemma unique_positive (h : Good A) (p : Positive X.toLinearMap)
    (k : X * X = Ring.inverse A) : X = invRoot h := by
  rw [← square_inverse h] at k
  have e (i) : X (h.symm.eigenvectorBasis rfl i) =
      invRoot h (h.symm.eigenvectorBasis rfl i) := by
    let v := h.symm.eigenvectorBasis rfl i
    let r := (Real.sqrt (h.symm.eigenvalues rfl i))⁻¹
    have a : invRoot h v = r • v := root_eigen h i
    have b : X (X v) = invRoot h (invRoot h v) := DFunLike.congr_fun k v
    change X v = invRoot h v
    rw [a]
    refine sub_eq_zero.mp (no_negative p (inv_pos.mpr
      (Real.sqrt_pos.mpr (positive_spectrum h.symm h.pos i))) ?_)
    rw [map_sub,map_smul,b,a,map_smul,a,smul_sub]
    abel
  ext x
  rw [← (h.symm.eigenvectorBasis rfl).sum_repr x]
  simp only [map_sum,map_smul,e]

lemma sylvester (h : Good A) (k : invRoot h * X + X * invRoot h = 0) : X = 0 := by
  have e (i) : X (h.symm.eigenvectorBasis rfl i) = 0 := by
    refine no_negative (invRoot_pos h)
      (inv_pos.mpr (Real.sqrt_pos.mpr (positive_spectrum h.symm h.pos i))) ?_
    have r := DFunLike.congr_fun k (h.symm.eigenvectorBasis rfl i)
    rw [add_apply,mul_apply_eq_comp,mul_apply_eq_comp,
      root_eigen,map_smul] at r
    exact r
  ext x
  rw [← (h.symm.eigenvectorBasis rfl).sum_repr x]
  simp [e]

def sqMap (X : E →L[ℝ] E) := X * X

omit [FiniteDimensional ℝ E] in
lemma sq_der (X Y : E →L[ℝ] E) :
    fderiv ℝ sqMap X Y = X * Y + Y * X := by
  have a := hasFDerivAt_id (𝕜 := ℝ) X
  have q := DFunLike.congr_fun (a.mul' a).fderiv Y
  exact q

lemma sq_unit (h : Good A) :
    ∃ L : (E →L[ℝ] E) ≃L[ℝ] (E →L[ℝ] E), HasFDerivAt sqMap L.toContinuousLinearMap (invRoot h) := by
  let D := fderiv ℝ sqMap (invRoot h)
  have a : Function.Injective D := by
    intro x y e
    have f : D (x-y) = 0 := by rw [map_sub,e,sub_self]
    exact sub_eq_zero.mp (sylvester h ((sq_der _ _).symm.trans f))
  let L := LinearEquiv.ofInjectiveEndo D.toLinearMap a
  have q : ContDiffAt ℝ ω sqMap (invRoot h) := contDiffAt_id.mul contDiffAt_id
  exact ⟨L.toContinuousLinearEquiv,(q.differentiableAt (by simp)).hasFDerivAt⟩

end YMCS.HighForm.Depth
end
