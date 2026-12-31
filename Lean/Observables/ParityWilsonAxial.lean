import ParityWilsonOnNoise
import ParityGaussian
/-!
# Exact axial contraction with the finite Wilson phase Hessian

The diagonal clover is at displacement n and the shear is at zero.
The cross-polarization Maxwell propagator vanishes on this axis.
Only equal colors survive in the other pairing.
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

lemma whiten (L : ℕ+) :
    (Average.gaussian (law L)).Agrees (Average.image (produce L)) := by
  intro f h
  exact integrate h.continuous

theorem axial_trace (L : ℕ+) (n : ℕ) :
    gaussianTerm (alongZ L n) 0 =
      8 * Wick.tr ((matrix L).comp ((Wick.squares (vector rowX L n)).comp
        (Wick.pair (vector rowX L 0) (vector rowY L 0)))) := by
  have k := Average.Agrees.third (whiten L) (Wilson.quadratic_poly (cube L))
    (mark_poly (alongZ L n) diagonal) (mark_poly (alongZ L 0) shear)
  have e : alongZ L 0 = 0 := by simp [alongZ]
  rw [connected,← Average.response,← e,k]
  have d := Wick.third_trace (matrix L) (Wick.squares (vector rowX L n))
    (Wick.pair (vector rowX L 0) (vector rowY L 0)) (matrix_symm L)
    (Wick.squares_symm _) (Wick.pair_symm _ _)
  rw [← d,funext (matrix_Q (L:=L)),funext (diagonal_Q L n),funext (shear_Q L 0)]
  rfl

def line (L : ℕ+) (n : ℕ) (c : Axis) :=
  D₂ Wilson.odd 0 (tangentMap L (vector rowX L n c)) (tangentMap L (vector rowY L 0 c))

theorem axial_contraction (L : ℕ+) (n : ℕ) :
    gaussianTerm (alongZ L n) 0 =
      2 * (cov rowX rowX L n).re * ∑ c, line L n c := by
  rw [axial_trace,Wick.trace_pairs]
  have x (i j : Axis) : ⟪vector rowX L 0 j,vector rowX L n i⟫ =
      if i = j then (cov rowX rowX L n).re else 0 := by
    rw [real_inner_comm,inner_real (Nat.zero_le n),Nat.sub_zero]
  have y (i j : Axis) : ⟪vector rowY L 0 j,vector rowX L n i⟫ = 0 := by
    rw [real_inner_comm]
    exact orthogonal L.property n 0 i j
  have k (i j : Axis) : ⟪vector rowY L 0 j,matrix L (vector rowX L n i)⟫ =
      D₂ Wilson.odd 0 (tangentMap L (vector rowX L n i)) (tangentMap L (vector rowY L 0 j)) / 2 :=
    (real_inner_comm _ _).trans (matrix_pair _ _)
  simp only [x,y,k,zero_mul,add_zero,ite_mul,sum_ite_eq,mem_univ,ite_true]
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => by unfold line; ring

#print axioms axial_trace
#print axioms axial_contraction
end YMCS.Curvature.Block.Clover
end
