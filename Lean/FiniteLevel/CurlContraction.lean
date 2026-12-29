import CurlGreen
/-!
# Removing the direction and color sums from the position-space link covariance
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {v w : Rows} {c d : Color} {t u : ℕ}

open Torus
variable {L : ℕ+}

variable {a b : Axis} {x : Point L}

variable {y : Point L} {r : Grid L}

def tag (r : Grid L) (a : Axis) : Mode L := (r.1,r.2.1,r.2.2,a)

lemma tagged (r : Grid L) (q : Axis) (x : Point L) (a : Axis) :
    mono L (tag r q) x a = charOf r x *
      (if a = q then 1/(scale L r.1 r.2.1 r.2.2:ℂ) else 0) := rfl

lemma product_tag (r : Grid L) (x y : Point L) (a : Axis) :
    mono L (tag r a) x a * conj (mono L (tag r a) y a) =
      greenTerm r (x-y)/(L:ℂ)^3 := by
  simp only [tagged,if_true,map_mul,map_div₀,map_one,Complex.conj_ofReal]
  rw [mul_mul_mul_comm,mono_kernel,div_mul_div_comm,scale_sq,greenTerm,stiffness]
  ring

lemma axis_sum (r : Grid L) (x y : Point L) (a b : Axis) :
    (∑ q, mono L (tag r q) x a * conj (mono L (tag r q) y b)) =
      if a = b then greenTerm r (x-y)/(L:ℂ)^3 else 0 := by
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · split
    · subst b
      exact product_tag r x y a
    next h => simp [tagged,Ne.symm h]
  intro q _ e
  simp [tagged,Ne.symm e]

lemma sum_modes (f : Mode L → ℂ) :
    ∑ s, f s = ∑ r : Grid L, ∑ q, f (tag r q) := by
  simp only [Mode,Grid,Fintype.sum_prod_type,tag]

lemma base_sum (x y : Point L) (a b : Axis) :
    ∑ s : Mode L, mono L s x a * conj (mono L s y b) =
      if a = b then propagator (x-y) else 0 := by
  rw [sum_modes (L:=L)]
  simp only [axis_sum]
  split <;> simp_all only [sum_const_zero,propagator,sum_div]

#print axioms product_tag
#print axioms axis_sum
#print axioms base_sum

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
