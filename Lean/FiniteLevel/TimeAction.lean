import TimeFaces
import TimeReduce
/-!
# Exact Wilson action in the retained and high variables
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

def spatial (Q : Torus.Field M) := ∑ x, defect (face Q x 0 1)

def charge (W : Site M → Axis → SU) :=
  ∑ x, (defect (W x 0) + defect (W x 1))

def temporal (Q : Torus.Field M) := charge (fun x i => face Q x 2 i)
def high (V : Torus.Field M) := charge (fun x i => V (x,i))
def complement (Q V : Torus.Field M) :=
  charge (fun x i => face Q x 2 i * (V (x,i))⁻¹)

variable (Q V : Torus.Field M)

theorem decomposition : energy Q = spatial Q + temporal Q := by
  unfold energy spatial temporal charge
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  change (∑ i : Fin 3, defect (face Q x (i+1) (i+2))) = _
  rw [Fin.sum_univ_three]
  change defect (face Q x 1 2) + defect (face Q x 2 0) + defect (face Q x 0 1) = _
  rw [← face_inv Q x 2 1,inverse_charge]
  ring

lemma spatial_planted :
    spatial (planted Q V) = spatial Q + spatial (V*Q) := by
  unfold spatial
  rw [sites_sum,← sum_add_distrib]
  simp only [floor_even,floor_odd]

lemma temporal_planted :
    temporal (planted Q V) = high V + complement Q V := by
  unfold temporal high complement charge
  rw [sites_sum,← sum_add_distrib]
  simp only [face_even _ _ _ (by decide : (0:Axis) ≠ 2),face_even _ _ _ (by decide : (1:Axis) ≠ 2),
    face_odd _ _ _ (by decide : (0:Axis) ≠ 2),face_odd _ _ _ (by decide : (1:Axis) ≠ 2)]

theorem action :
    energy (planted Q V) = spatial Q + spatial (V*Q) + (high V + complement Q V) := by
  rw [decomposition,spatial_planted,temporal_planted]

lemma spatial_nn : 0 ≤ spatial Q := sum_nonneg (fun _ _ => defect_nn _)

lemma charge_nn (W : Site M → Axis → SU) :
    0 ≤ charge W := sum_nonneg (fun _ _ => add_nonneg (defect_nn _) (defect_nn _))

lemma high_nn : 0 ≤ high Q := charge_nn _

lemma temporal_nn : 0 ≤ temporal Q := charge_nn _

end Decimation

#print axioms Decimation.decomposition
#print axioms Decimation.spatial_planted
#print axioms Decimation.temporal_planted
#print axioms Decimation.action
#print axioms Decimation.spatial_nn
#print axioms Decimation.high_nn
#print axioms Decimation.temporal_nn

end FiveBox
end YMCS.Marked.FiniteLevel
