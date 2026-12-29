import SchurStationary
import RealWhitening
/-!
# Orthogonal products and the actual inverse square root used on a compact block
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace


open YMCS.HighForm
open YMCS.Torus.Vacuum.Slice

variable (E H : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Split.product : Split (WithLp 2 (E × H)) E H where
  low z := z.ofLp.1
  high z := z.ofLp.2
  covers v h := ⟨WithLp.toLp 2 (v,h),rfl,rfl⟩
  inner _ _ := WithLp.prod_inner_apply _ _

variable {E H} [FiniteDimensional ℝ H] {A : H →ₗ[ℝ] H}

theorem root_onto (s : A.IsSymmetric) (p : Positive A) :
    Function.Surjective (root s) := fun x => ⟨A (root s x),square s p x⟩

theorem root_pair (s : A.IsSymmetric) (p : Positive A) (x y : H) :
    ⟪A (root s x),root s y⟫ = ⟪x,y⟫ := by
  rw [← symmetric s _ _,square s p]

variable {l : ℕ+} {M : YMCS.Torus.Shape} {F : Space2 l M → ℝ}

theorem form_root_onto (W : Form F) : Function.Surjective (root W.symm) :=
  root_onto W.symm W.positive

theorem form_root_pair (W : Form F) (x y : Space2 l M) :
    ⟪W.op (root W.symm x), root W.symm y⟫ = ⟪x,y⟫ :=
  root_pair W.symm W.positive x y

theorem form_offset_onto (W : Form F) {t : ℝ} (h : t ≠ 0) :
    Function.Surjective (offset W t) := by
  intro x
  obtain ⟨y,e⟩ := form_root_onto W (t⁻¹ • x)
  exact ⟨y.ofLp,by rw [offset,WithLp.toLp_ofLp,e,smul_inv_smul₀ h]⟩

#print axioms Split.product
#print axioms root_onto
#print axioms root_pair
#print axioms form_root_onto
#print axioms form_root_pair
#print axioms form_offset_onto

end YMCS.Curvature.Block
