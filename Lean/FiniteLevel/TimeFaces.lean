import TimeFrame
/-!
# The temporal plaquettes split into a free link and its complement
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
variable (Q V : Torus.Field M) (x : Site M) {i : Axis}

lemma defect_nn (g : SU) : 0 ≤ defect g := by
  rw [defect]
  linarith only [trace_le g]

lemma defect_cycle (g h : SU) : defect (g*h) = defect (h*g) := by
  change 1 - (g.val*h.val).trace.re / 2 = 1 - (h.val*g.val).trace.re / 2
  rw [Matrix.trace_mul_comm]

lemma face_inv (i j : Axis) : (face Q x i j)⁻¹ = face Q x j i := by
  unfold face
  group

lemma face_even (a : i ≠ 2) :
    face (planted Q V) (lift x false) 2 i = V (x,i) := by
  rw [face,side _ a,up,low_time,low_time,low_space Q V x a,high_space Q V x a]
  group

lemma face_odd (a : i ≠ 2) :
    face (planted Q V) (lift x true) 2 i = face Q x 2 i * (V (x,i))⁻¹ := by
  rw [face,side _ a,down,high_time,high_time,low_space Q V _ a,high_space Q V x a,face]
  group

lemma floor_even :
    face (planted Q V) (lift x false) 0 1 = face Q x 0 1 := by
  rw [face,side _ (by decide : (0:Axis) ≠ 2),side _ (by decide : (1:Axis) ≠ 2)]
  rw [low_space _ _ _ (by decide),low_space _ _ _ (by decide),
    low_space _ _ _ (by decide),low_space _ _ _ (by decide)]
  rfl

lemma floor_odd :
    face (planted Q V) (lift x true) 0 1 = face (V*Q) x 0 1 := by
  rw [face,side _ (by decide : (0:Axis) ≠ 2),side _ (by decide : (1:Axis) ≠ 2)]
  rw [high_space _ _ _ (by decide),high_space _ _ _ (by decide),
    high_space _ _ _ (by decide),high_space _ _ _ (by decide)]
  rfl

end Decimation

#print axioms Decimation.defect_nn
#print axioms Decimation.defect_cycle
#print axioms Decimation.face_inv
#print axioms Decimation.face_even
#print axioms Decimation.face_odd
#print axioms Decimation.floor_even
#print axioms Decimation.floor_odd

end FiveBox
end YMCS.Marked.FiniteLevel
