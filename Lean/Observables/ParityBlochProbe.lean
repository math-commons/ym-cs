import ParityBlochResponse
import ParityWilsonTest
/-!
# Specialization to the physical clover pair

Both rows use the same Fourier normalization and the same angular
coordinate of SU(2) as the projective chart at the identity.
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
open Wilson.Bloch

lemma input_profile (L : ℕ+) (v : Rows) (n : ℕ) :
    tangentMap L (vector v L n 0) = input (profile L v n) := by
  funext j
  exact link_vector L v n 0 j.2 j.1.1 j.1.2

theorem line_bubble (L : ℕ+) (n : ℕ) :
    line L n 0 = -(∑ p, ∑ r, loopTrace (profile L rowX n) (profile L rowY 0) p r).im := by
  rw [line,input_profile,input_profile,finite_bubble]

#print axioms line_bubble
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
open YMCS.Curvature.Block.Wilson.Bloch

theorem response_bubble (g : ℝ) :
    wilsonResponse m j g = -(g / 4 * (gap j:ℝ)^2) *
      (∑ p, ∑ r, loopTrace (profile (sideIndex m j) rowX (gap j))
        (profile (sideIndex m j) rowY 0) p r).im := by
  rw [wilsonResponse,line_bubble,neg_mul,mul_neg]

#print axioms response_bubble
end YMCS.Torus.ParityClover.Grid
end
