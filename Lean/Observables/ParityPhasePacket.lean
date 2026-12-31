import ParityPhaseMix
import RealDisplacement
/-!
# The centered high packet and its relative phase
-/
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Finset MeasureTheory
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary Comparison
variable {l : ℕ+} {M : Shape} {τ : ℝ} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  (W : Form (Slice.bare l M τ A V U))
  (J : Field (fine l M) → ℂ) (t R : ℝ)

lemma packet_center :
    signedPacket W J t R 0 = (common volume W t R : ℂ) * J U := by
  have a : Slice.offset W t 0 = 0 := by
    rw [Slice.offset,WithLp.toLp_zero,map_zero,smul_zero]
  rw [signedPacket,ratioWeight,Comparison.displaced,a,WithLp.ofLp_zero,still]
  simp [haarSin,restoreGaussian]

lemma packet_cancel (h : signedPacket W J t R 0 ≠ 0) (X : Modes l M) :
    signedPacket W J t R X =
      signedPacket W J t R 0 * varying W J t X := by
  rw [packet_center] at h ⊢
  have n : J U ≠ 0 := right_ne_zero_of_mul h
  unfold signedPacket ratioWeight varying Comparison.displaced
  dsimp only
  field_simp

lemma relative_packet (h : signedPacket W J t R 0 ≠ 0) (X : Modes l M) {z : ℂ}
    (k : signedPacket W J t R X = signedPacket W J t R 0 * z) :
    z = varying W J t X :=
  mul_left_cancel₀ h (k.symm.trans (packet_cancel W J t R h X))

#print axioms packet_center
#print axioms packet_cancel
#print axioms relative_packet
end YMCS.Torus.Vacuum.Slice.Continuation
end
