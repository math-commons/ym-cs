import TimeAction
/-!
# Uniform control of the coarse charge and both high links
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace Decimation
open MeasureTheory
variable {M : Shape}

open Vacuum Vacuum.Comparison

lemma triangle (F G : Site M → Axis → SU) :
    charge (fun x i => F x i * G x i) ≤ 2*(charge F + charge G) := by
  unfold charge
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun x _ => by
    linarith only [product_charge (F x 0) (G x 0),product_charge (F x 1) (G x 1)]

variable (Q V : Torus.Field M)

lemma complement_upper : complement Q V ≤ 2*(temporal Q + high V) := by
  have h := triangle (fun x i => face Q x 2 i) (fun x i => (V (x,i))⁻¹)
  simpa only [charge,complement,temporal,high,inverse_charge] using h

lemma temporal_upper : temporal Q ≤ 2*(complement Q V + high V) := by
  have h := triangle (fun x i => face Q x 2 i * (V (x,i))⁻¹) (fun x i => V (x,i))
  simpa only [complement,temporal,high,inv_mul_cancel_right] using h

theorem high_le : high V ≤ energy (planted Q V) := by
  have c : 0 ≤ complement Q V := charge_nn _
  rw [action]
  linarith only [c,spatial_nn Q,spatial_nn (V*Q)]

theorem coarse_le : energy Q ≤ 2 * energy (planted Q V) := by
  rw [action,decomposition]
  linarith only [temporal_upper Q V,spatial_nn Q,spatial_nn (V*Q)]

theorem lower : energy Q + high V ≤ 3 * energy (planted Q V) := by
  linarith only [coarse_le Q V,high_le Q V]

end Decimation

#print axioms Decimation.triangle
#print axioms Decimation.complement_upper
#print axioms Decimation.temporal_upper
#print axioms Decimation.high_le
#print axioms Decimation.coarse_le
#print axioms Decimation.lower

end FiveBox
end YMCS.Marked.FiniteLevel
