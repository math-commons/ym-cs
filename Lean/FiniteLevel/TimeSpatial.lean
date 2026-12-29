import TimeControl
/-!
# An upper bound on the odd spatial face after varying all four links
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

lemma factor (a b c d A B C D : SU) :
    (A*a)*(B*b)*(C*c)⁻¹*(D*d)⁻¹ =
    (A*(a*B*a⁻¹))*(a*b*c⁻¹*d⁻¹)*((d*C⁻¹*d⁻¹)*D⁻¹) := by group

lemma price (a b c d A B C D : SU) :
    defect ((A*a)*(B*b)*(C*c)⁻¹*(D*d)⁻¹) ≤
      2*defect (a*b*c⁻¹*d⁻¹)+8*(defect A+defect B+defect C+defect D) := by
  let l := A*(a*B*a⁻¹)
  let r := (d*C⁻¹*d⁻¹)*D⁻¹
  let f := a*b*c⁻¹*d⁻¹
  rw [factor,defect_cycle]
  change defect (r*(l*f)) ≤ 2*defect f+_
  rw [← mul_assoc]
  have h := product_charge A (a*B*a⁻¹)
  have k := product_charge (d*C⁻¹*d⁻¹) D⁻¹
  rw [Slice.defect_frame] at h
  rw [Slice.defect_frame,inverse_charge,inverse_charge] at k
  change defect l ≤ _ at h
  change defect r ≤ _ at k
  linarith only [h,k,product_charge (r*l) f,product_charge r l]

lemma site_shift (g : Site M → ℝ) (i : Axis) :
    ∑ x, g (Torus.step x i) = ∑ x, g x :=
  Equiv.sum_comp (Equiv.addRight (Pi.single i (1:ZMod (M i).val) : Site M)) g

variable (Q V : Torus.Field M)

theorem spatial_upper : spatial (V*Q) ≤ 2*spatial Q + 16*high V := by
  have a (x : Site M) : defect (face (V*Q) x 0 1) ≤ 2*defect (face Q x 0 1)+
      8*(defect (V (x,0))+defect (V (Torus.step x 0,1))+
        defect (V (Torus.step x 1,0))+defect (V (x,1))) :=
    price _ _ _ _ _ _ _ _
  have w := sum_le_sum (s:=univ) (fun x _ => a x)
  simp only [sum_add_distrib,← mul_sum] at w
  have u := site_shift (fun x => defect (V (x,1))) 0
  have v := site_shift (fun x => defect (V (x,0))) 1
  unfold spatial high charge
  rw [sum_add_distrib]
  linarith only [w,u,v]

theorem upper : energy (planted Q V) ≤ 3*energy Q + 19*high V := by
  rw [action,decomposition]
  linarith only [complement_upper Q V,spatial_upper Q V,temporal_nn Q]

end Decimation

#print axioms Decimation.factor
#print axioms Decimation.price
#print axioms Decimation.site_shift
#print axioms Decimation.spatial_upper
#print axioms Decimation.upper

end FiveBox
end YMCS.Marked.FiniteLevel
