import ParityWilsonComparison
import ParityWickPairs
/-!
# Whitening the actual Wilson and clover matrices

The space of complex Fourier noise is used with its real inner
product. The operator on noise includes the factor 1/2 from Taylor's
formula. The resulting quadratic form is the full Wilson insertion.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace Classical ComplexConjugate
namespace YMCS.Curvature.Block.Clover
open YMCS.Torus hiding face
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open Matching
variable {L : ℕ+}
open YMCS.Torus.ParityClover
open YMCS.Variation
open InnerProductSpace

def tangentMap (L : ℕ+) := (Wilson.pack (cube L)).comp (produce L)

def hessianRow (z : Noise L) : Noise L →L[ℝ] ℝ :=
  (D₂ Wilson.odd 0 (tangentMap L z)).comp (tangentMap L)

def matrix (L : ℕ+) : Noise L →L[ℝ] Noise L :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (2:ℝ)⁻¹ • (toDual ℝ (Noise L)).symm (hessianRow (L:=L) x)
    map_add' x y := by
      have e : hessianRow (L:=L) (x+y) = hessianRow (L:=L) x + hessianRow (L:=L) y := by
        ext z
        simp only [hessianRow,ContinuousLinearMap.comp_apply,map_add,_root_.add_apply]
      rw [e,map_add,smul_add]
    map_smul' t x := by
      have e : hessianRow (L:=L) (t • x) = t • hessianRow (L:=L) x := by
        ext z
        simp only [hessianRow,ContinuousLinearMap.comp_apply,map_smul,_root_.smul_apply]
      rw [e,map_smulₛₗ,smul_comm]
      simp }

lemma matrix_pair (x y : Noise L) :
    ⟪matrix L x,y⟫ = D₂ Wilson.odd 0 (tangentMap L x) (tangentMap L y) / 2 := by
  change ⟪(2:ℝ)⁻¹ • (toDual ℝ (Noise L)).symm (hessianRow (L:=L) x), y⟫ = _
  rw [real_inner_smul_left,toDual_symm_apply,div_eq_inv_mul]
  rfl

theorem matrix_symm (L : ℕ+) : (matrix L).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪matrix L x,y⟫ = ⟪x,matrix L y⟫
  rw [real_inner_comm (matrix L y) x,matrix_pair,matrix_pair]
  exact congrArg (· / 2) (Wilson.odd_smooth.isSymmSndFDerivAt_of_omega _ _)

theorem matrix_Q (z : Noise L) :
    Wick.Q (matrix L) z = Wilson.quadratic (cube L) (link L z) := by
  rw [Wick.Q,real_inner_comm,matrix_pair]
  rfl

theorem diagonal_Q (L : ℕ+) (n : ℕ) (z : Noise L) :
    Wick.Q (Wick.squares (vector rowX L n)) z = mark (alongZ L n) diagonal (link L z) := by
  rw [Wick.Q,Wick.squares_inner,mark_eq,tensor]
  apply sum_congr rfl
  intro c _
  rw [← magnetic_x (L:=L) n c z]
  rfl

theorem shear_Q (L : ℕ+) (n : ℕ) (z : Noise L) :
    Wick.Q (Wick.pair (vector rowX L n) (vector rowY L n)) z =
      mark (alongZ L n) shear (link L z) := by
  rw [Wick.pair_Q,mark_shear,stress]
  simp only [magnetic_x,magnetic_y]

#print axioms matrix_pair
#print axioms matrix_symm
#print axioms matrix_Q
#print axioms diagonal_Q
#print axioms shear_Q
end YMCS.Curvature.Block.Clover
end
