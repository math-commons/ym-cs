import ParityBareNumerator
import ParityIntegral
/-!
# Finite partition normalization of the mixed odd moment

The reference terms vanish by shear symmetry. The free determinant
divides both integrals and cancels before taking a limit. At separation
d the exact conversion to the dimensionless response uses g(d/a)^5/4.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover
open YMCS.Curvature.Block
open YMCS.Curvature.Block.Clover
open Vacuum.Slice.Continuation
variable {N : Shape} {β a g : ℝ}

def freeDet (N : Shape) := (determinant 1 (1:Field N)).re

lemma freeDet_eq (N : Shape) : (freeDet N:ℂ) = determinant 1 (1:Field N) :=
  Complex.conj_eq_iff_re.mp Wilson.free_real

lemma freeDet_ne (N : Shape) : freeDet N ≠ 0 := by
  intro h
  apply Combined.Axial.RegularCover.det_nz N 1
  rw [← freeDet_eq,h,Complex.ofReal_zero]

def relativePartition (N : Shape) (β : ℝ) := (Z N β 1).re / freeDet N

lemma relativePartition_ne (N : Shape) (hb : 0 ≤ β) : relativePartition N β ≠ 0 :=
  div_ne_zero (strict_trace N hb 1).2.ne' (freeDet_ne N)

lemma relative_im (U : Field N) :
    (relative U).im = (dirac U).det.im / freeDet N := by
  rw [relative,← freeDet_eq,Complex.div_ofReal_im]
  simp [determinant]

theorem divided_numerator (β : ℝ) (x y : Site N) :
    (∫ U, bareProduct β x y diagonal shear U ∂prior N) =
      phaseIntegral β x y / freeDet N := by
  rw [phaseIntegral,← integral_div]
  apply integral_congr_ae
  filter_upwards with U
  rw [bareProduct,relative_im]
  ring

def scaledAverage (β : ℝ) (x y : Site N) :=
  (∫ U, β * bareProduct β x y diagonal shear U ∂prior N) / relativePartition N β

theorem scaled_average_eq (β : ℝ) (x y : Site N) :
    scaledAverage β x y = β * phaseIntegral β x y / (Z N β 1).re := by
  rw [scaledAverage,integral_const_mul,divided_numerator,relativePartition,← mul_div_assoc,
    div_div_div_cancel_right₀ (freeDet_ne N)]

theorem normalized_moment (m : ℕ+) (x : Fin 2 → Site N) (a : ℝ) (hb : 0 < β) :
    (moment a β 1 m (labels diagonal shear) x).im =
      scaledAverage β (x 0) (x 1) / (β * a^6) := by
  rw [level_one_integral a hb.le,scaled_average_eq,div_div]
  rw [mul_left_comm (Z N β 1).re, mul_div_mul_left _ _ hb.ne']

theorem normalized_scale (m : ℕ+) (x : Fin 2 → Site N) (ha : 0 < a) (hg : 0 < g) (d : ℝ) :
    d^5 * (moment a (beta g a) 1 m (labels diagonal shear) x).im =
      g * (d/a)^5 / 4 * scaledAverage (beta g a) (x 0) (x 1) := by
  rw [normalized_moment m x a (show 0 < beta g a by unfold beta; positivity)]
  generalize scaledAverage (beta g a) (x 0) (x 1) = z
  unfold beta
  field_simp

#print axioms relativePartition_ne
#print axioms divided_numerator
#print axioms normalized_moment
#print axioms normalized_scale
end YMCS.Torus.ParityClover
end
