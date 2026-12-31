import ParityWilsonSingle
import ParityCubeComparison
/-!
# The single Wilson line contraction on the observation grid

The sites straddle the seam. Two point inversions translate the shear
to zero without changing the sign of the odd pair. The resulting
distance is the positive gap used in the centered finite model.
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

lemma gaussian_reflect (p x y : Point L) :
    gaussianTerm x y = -gaussianTerm (p-x) (p-y) := by
  obtain ⟨H,a,h⟩ := Wilson.flux_form L
  have e := invariant p ((a.mul (tensor_poly x diagonal)).mul (tensor_poly y shear))
  simp only [← h,← mark_eq,quadratic_reflect,mark_reflect,neg_mul,integral_neg] at e
  exact e.symm

lemma gaussian_translate (x y : Point L) : gaussianTerm x y = gaussianTerm (x-y) 0 := by
  rw [gaussian_reflect y x y,sub_self,gaussian_reflect 0 (y-x) 0,
    sub_self,zero_sub,neg_sub,neg_neg]

#print axioms gaussian_reflect
#print axioms gaussian_translate
end YMCS.Curvature.Block.Clover
end

set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open YMCS.Curvature.Block.Clover
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {g L : ℝ} (m : ℕ+) (j : ℕ)
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Curvature.Block.Clover

lemma seam_separation :
    testPoints m j 0 - testPoints m j 1 = alongZ (sideIndex m j) (gap j) := by
  have h : j+1 ≤ count m j := by have u := large m j; unfold gap at u; omega
  funext i
  by_cases e : i = 2
  · subst i
    have a : ((count m j:ℕ) : ZMod (count m j)) = 0 := ZMod.natCast_self _
    change ((if (2:Axis) = 2 then (index m j 0 : ZMod (count m j)) else 0) -
      (if (2:Axis) = 2 then (index m j 1 : ZMod (count m j)) else 0)) = _
    simp only [ite_true,index,show (1:Fin 2) ≠ 0 by decide,ite_false,Nat.cast_sub h,a,
      alongZ,stepVec,Pi.smul_apply,Pi.single_eq_same,nsmul_eq_mul,mul_one]
    change ((↑(j+1) : ZMod (count m j)) - (0 - ↑(j+1))) = (gap j:ZMod (count m j))
    rw [gap,Nat.cast_mul,Nat.cast_ofNat,zero_sub,sub_neg_eq_add,two_mul]
  simp [testPoints,e,alongZ,stepVec]

def wilsonResponse (g : ℝ) :=
  g / 4 * (gap j:ℝ)^2 * YMCS.Curvature.Block.Clover.line (sideIndex m j) (gap j) 0

theorem wilson_six (g : ℝ) :
    wilson m j g = 6 * maxwell m j * wilsonResponse m j g := by
  rw [wilson,YMCS.Curvature.Block.Clover.comparison,gaussian_translate,seam_separation,
    axial_six,maxwell,wilsonResponse]
  rw [show (sideIndex m j).val = count m j from rfl]
  ring

theorem regulator_line (g : ℝ) :
    regulatorError m j g = 6 * maxwell m j *
      (wilsonResponse m j g - Odd.response g (count m j) (gap j)) := by
  rw [regulatorError,wilson_six,model,Odd.six g (show 0 < count m j by
    have := large m j; omega) (show 0 < gap j by unfold gap; omega),mul_sub]
  rfl

#print axioms seam_separation
#print axioms wilson_six
#print axioms regulator_line
end YMCS.Torus.ParityClover.Grid
end
