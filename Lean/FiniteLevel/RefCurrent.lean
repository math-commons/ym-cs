import RefStrip
import CurlLinkLaw
/-!
# The rectangular difference of link vectors realizes the strip energy
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier.Strip
open FiveBox Torus
variable {L : ℕ+} {m p q : ℕ}


open scoped RealInnerProductSpace
variable (L : ℕ+) (c : Color)

def long (p : ℕ) := linkVector L c (alongZ L p) 2 -
  linkVector L c (alongZ L p + stepVec L 0) 2
def cap (m : ℕ) := linkVector L c (alongZ L m) 0 - linkVector L c 0 0
def current (m : ℕ) := (∑ p ∈ range m, long L c p) + cap L c m

lemma parallel (p q : ℕ) :
    (⟪long L c p,long L c q⟫:ℂ) = stencil 0 (axial L p q) := by
  simp only [long,inner_sub_left,inner_sub_right,link_inner,and_self,ite_true,
    Complex.ofReal_sub,scalar_real]
  have e (x y z : Point L) : x - (y+z) = x-y-z := by abel
  have f (x y z : Point L) : x + z - y = x-y+z := by abel
  rw [add_sub_add_right_eq_sub,e,f]
  unfold stencil axial
  ring

lemma closing (m : ℕ) :
    (⟪cap L c m,cap L c m⟫:ℂ) = 2*(propagator (0:Point L)-propagator (alongZ L m)) := by
  simp only [cap,inner_sub_left,inner_sub_right,link_inner,and_self,ite_true,
    Complex.ofReal_sub,scalar_real,sub_self,sub_zero,zero_sub,green_even]
  ring

lemma orthogonal (m p : ℕ) : ⟪long L c p,cap L c m⟫ = 0 := by
  simp [long,cap,inner_sub_left,inner_sub_right,link_inner,show (2:Axis) ≠ 0 by decide]

theorem realized (m : ℕ) : (⟪current L c m,current L c m⟫:ℂ) = energy L m := by
  have z : ⟪∑ p ∈ range m, long L c p,cap L c m⟫ = 0 := by
    simp [sum_inner,orthogonal]
  rw [current,inner_add_left,inner_add_right,inner_add_right,real_inner_comm (∑ p ∈ range m, long L c p)
    (cap L c m),z,add_zero,zero_add,Complex.ofReal_add,closing]
  simp only [sum_inner,inner_sum,Complex.ofReal_sum,parallel,energy,sides]
  rw [sum_comm]

#print axioms parallel
#print axioms closing
#print axioms orthogonal
#print axioms realized

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier.Strip
