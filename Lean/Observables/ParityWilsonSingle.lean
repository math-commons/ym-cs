import ParityWilsonAxial
import ParityWilsonCycle
/-!
# One color suffices for the axial Wilson propagator

A clover probe creates a real link field supported on its own color.
It has the same link values in each color. The quaternion rotation
therefore gives the factor three before any large-volume limit.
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

def profile (L : ℕ+) (v : Rows) (t : ℕ) (x : Point L) (a : Axis) :=
  (∑ r : Mode L, modeRay v L t r * conj (mono L r x a)).re

theorem link_vector (L : ℕ+) (v : Rows) (t : ℕ) (c d : Axis) (x : Point L) (a : Axis) :
    link L (vector v L t c) d x a =
      if c = d then profile L v t x a else 0 := by
  have r (z w : Noise L) : ⟪z,w⟫ = (inner ℂ z w).re := by
    rw [PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum]
    exact sum_congr rfl fun i _ => real_inner_eq_re_inner ℂ (z i) (w i)
  rw [link,r,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type]
  by_cases e : c = d
  · subst d
    simp [linkVector,vector,profile,ite_mul,apply_ite,sum_ite_eq,mul_comm]
  rw [if_neg e]
  refine (congrArg Complex.re (show _ = (0:ℂ) from ?_)).trans Complex.zero_re
  refine sum_eq_zero fun i _ => sum_eq_zero fun r _ => ?_
  by_cases g : c = i
  · have h : d ≠ i := fun u => e (g.trans u.symm)
    simp [linkVector,h]
  simp [vector,g]

theorem cycle_probe (L : ℕ+) (v : Rows) (t : ℕ) (c : Axis) :
    Wilson.cycle (tangentMap L (vector v L t c)) = tangentMap L (vector v L t (c+1)) := by
  funext j
  change link L (vector v L t c) (j.2+2) j.1.1 j.1.2 =
    link L (vector v L t (c+1)) j.2 j.1.1 j.1.2
  have m (c d : Axis) : c = d+2 ↔ c+1 = d := by fin_cases c <;> fin_cases d <;> decide
  rw [link_vector,link_vector,if_congr (m c j.2) rfl rfl]

theorem line_cycle (L : ℕ+) (n : ℕ) (c : Axis) : line L n (c+1) = line L n c := by
  unfold line
  rw [← cycle_probe,← cycle_probe,Wilson.cycle_hessian]

theorem axial_six (L : ℕ+) (n : ℕ) :
    gaussianTerm (alongZ L n) 0 = 6 * (cov rowX rowX L n).re * line L n 0 := by
  have a : line L n 1 = line L n 0 := line_cycle L n 0
  have b : line L n 2 = line L n 1 := line_cycle L n 1
  rw [axial_contraction,Fin.sum_univ_three,b,a]
  ring

#print axioms link_vector
#print axioms cycle_probe
#print axioms line_cycle
#print axioms axial_six
end YMCS.Curvature.Block.Clover
end
