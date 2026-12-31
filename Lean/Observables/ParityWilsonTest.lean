import ParityWilsonSeam
/-!
# The zeroth-order mixed pair and a sufficient bound on the actual vertex

Orthogonality between the two axial probe directions removes the
unperturbed mixed pair. At first order one needs only a positive
lower bound on the normalized Wilson line for the signed test.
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

theorem mixed_free (L : ℕ+) (n : ℕ) :
    (∫ A, mark (alongZ L n) diagonal A * mark 0 shear A ∂law L) = 0 := by
  have d := Wick.cov_Q (Wick.squares (vector rowX L n))
    (Wick.pair (vector rowX L 0) (vector rowY L 0)) (Wick.squares_symm _)
  have h (i j : Axis) : ⟪vector rowY L 0 j,vector rowX L n i⟫ = 0 := by
    rw [real_inner_comm]
    exact orthogonal L.property n 0 i j
  rw [← Wick.tr_cycle,Wick.trace_squares] at d
  simp only [Wick.pair_inner,h,mul_zero,zero_mul,add_zero,sum_const_zero] at d
  rw [Jet.Response.cov,funext (diagonal_Q L n),funext (shear_Q L 0),
    ← integrate (mark_poly _ shear).continuous,shear_mean,mul_zero,sub_zero] at d
  rw [show (0 : Point L) = alongZ L 0 by simp [alongZ],
    integrate ((mark_poly _ diagonal).mul (mark_poly _ shear)).continuous]
  exact d

#print axioms mixed_free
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

theorem actual_bound (hg : 0 < g)
    (p : 3 * Odd.floorValue g / 4 ≤ wilsonResponse m j g) :
    wilson m j g ≤ -(3 * reserve g / 2) := by
  have c : minimum ≤ -maxwell m j := by linarith [maxwell_bound m j]
  have u := mul_le_mul c p (by have := Odd.floor_pos hg; positivity) (positive.le.trans c)
  rw [wilson_six,reserve]
  linarith only [u]

theorem actual_margin (hg : 0 < g) (hL : 0 < L)
    (h : ∃ᶠ j in atTop, 3 * Odd.floorValue g / 4 ≤ wilsonResponse m j g ∧
      interactingError m j g hL ≤ reserve g / 2) :
    continuumOdd hL m hg ≤ -reserve g := by
  apply le_of_tendsto_of_frequently (scaled_limit m hg hL)
  apply h.mono
  rintro i ⟨u,v⟩
  unfold interactingError at v
  linarith only [actual_bound m i hg u,v]

#print axioms actual_bound
#print axioms actual_margin
end YMCS.Torus.ParityClover.Grid
end
