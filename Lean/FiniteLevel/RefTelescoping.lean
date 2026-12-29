import RefRotation
/-!
# A discrete double summation by parts along one straight side
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier.Strip
open FiveBox Torus
variable {L : ℕ+} {m p q : ℕ}


def kernel (L : ℕ+) (p q : ℕ) := propagator (axial L p q)
def sides (L : ℕ+) (a : Axis) (m : ℕ) :=
  ∑ p ∈ range m, ∑ q ∈ range m, stencil a (axial L p q)

lemma difference (L : ℕ+) (p q : ℕ) :
    stencil 2 (axial L p q) =
    (kernel L (p+1) (q+1) - kernel L (p+1) q) - (kernel L p (q+1) - kernel L p q) := by
  have e : axial L (p+1) (q+1) = axial L p q := by
    simp only [axial,alongZ,add_smul,one_smul]; abel
  have f : axial L (p+1) q = axial L p q + stepVec L 2 := by
    simp only [axial,alongZ,add_smul,one_smul]; abel
  have g : axial L p (q+1) = axial L p q - stepVec L 2 := by
    simp only [axial,alongZ,add_smul,one_smul]; abel
  simp only [stencil,kernel,e,f,g]
  ring

theorem ends (L : ℕ+) (m : ℕ) :
    sides L 2 m = 2*(propagator (0:Point L)-propagator (alongZ L m)) := by
  unfold sides
  have u (p : ℕ) : (∑ q ∈ range m, stencil 2 (axial L p q)) =
      (kernel L (p+1) m - kernel L (p+1) 0) - (kernel L p m - kernel L p 0) := by
    simp only [difference]
    rw [sum_sub_distrib,sum_range_sub (kernel L (p+1)),sum_range_sub (kernel L p)]
  simp only [u]
  rw [sum_range_sub (fun p => kernel L p m - kernel L p 0)]
  simp only [kernel, axial, sub_self,show alongZ L 0 = 0 by simp [alongZ],
    zero_sub,green_even,sub_zero]
  ring

#print axioms difference
#print axioms ends

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier.Strip
