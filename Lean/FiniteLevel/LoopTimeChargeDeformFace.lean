import LoopTimeChargeDeformBound
/-!
# The two endpoint orientations of a twisted time-face
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

lemma pulse_inv (t : ℝ) : (pulse t)⁻¹ = pulse (-t) := by
  apply Subtype.ext
  change (energy tone (angle t))ᴴ = energy tone (angle (-t))
  rw [energy_adj]
  simp [energy,angle]

lemma half_cyclic (a b : SU) : half (a*b) = half (b*a) := by
  rw [half,half,su_cyclic]

def front (h a b X Y : SU) := h * (X * (b * (Y⁻¹ * (a⁻¹ * h⁻¹))))

def back (h a b X Y : SU) := h * (b * (Y⁻¹ * (a⁻¹ * (X * h⁻¹))))

lemma front_shift (h a b X Y : SU) (t : ℝ) :
    (half ((h⁻¹ * ((pulse t)⁻¹ * (h*a)))⁻¹ * X * b * Y⁻¹) : ℂ) =
      shiftedHalf (angle t) (front h a b X Y) := by
  rw [shifted_angle]
  simp only [_root_.mul_inv_rev,inv_inv,mul_assoc]
  rw [← mul_assoc a⁻¹ h⁻¹,half_cyclic]
  simp only [front,mul_assoc]

lemma back_shift (h a b X Y : SU) (t : ℝ) :
    (half (a⁻¹ * X * (h⁻¹ * ((pulse t)⁻¹ * (h*b))) * Y⁻¹) : ℂ) =
      shiftedHalf (-angle t) (back h a b X Y) := by
  rw [show -angle t = angle (-t) by simp [angle],shifted_angle,pulse_inv]
  simp only [mul_assoc]
  rw [← mul_assoc X h⁻¹,← mul_assoc a⁻¹,half_cyclic]
  simp only [back,mul_assoc]

end Charge

#print axioms Charge.pulse_inv
#print axioms Charge.half_cyclic
#print axioms Charge.front_shift
#print axioms Charge.back_shift

end YMCS.Torus.WilsonLoop.Time
