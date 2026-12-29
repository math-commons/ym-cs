import TimeHaar
import TimeNeighbors
/-!
# Eliminating the odd site frame without changing the determinant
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

def planted (Q V : Torus.Field M) : Torus.Field (twice M) :=
  join (select Q 1,select (V*Q) Q)

def frame (V : Torus.Field M) : Frames (twice M) :=
  fun x => if odd x then V (parent x,2) else 1

variable (Q V : Torus.Field M) (x : Site M) {i : Axis}

lemma low_space (h : i ≠ 2) :
    planted Q V (lift x false,i) = Q (x,i) := by
  simp [planted,even_slot,select,h]

lemma low_time :
    planted Q V (lift x false,2) = 1 := by
  simp [planted,even_slot,select]

lemma high_space (h : i ≠ 2) :
    planted Q V (lift x true,i) = V (x,i) * Q (x,i) := by
  simp [planted,odd_slot,select,h]

lemma high_time :
    planted Q V (lift x true,2) = Q (x,2) := by
  simp [planted,odd_slot,select]

lemma low_frame : frame V (lift x false) = 1 := by
  simp [frame,odd_lift]

lemma high_frame : frame V (lift x true) = V (x,2) := by
  simp [frame,odd_lift,parent_lift]

theorem eliminate :
    rotate (frame V) (unpack (Q,V)) = planted Q V := by
  funext e
  rcases e with ⟨w,j⟩
  obtain ⟨y,rfl⟩ := (splitSite M).symm.surjective w
  rcases y with ⟨y,b⟩
  change rotate _ _ (lift y b,j) = planted Q V (lift y b,j)
  cases b
  · by_cases a : j = 2
    · subst j
      simp [rotate,up,low_frame,high_frame,unpack,even_slot,exchange,select,low_time]
    simp [rotate,side _ a,low_frame,unpack,even_slot,exchange,select,a,low_space]
  by_cases a : j = 2
  · subst j
    simp [rotate,down,low_frame,high_frame,unpack,odd_slot,exchange,select,shifted,right,high_time]
  simp only [rotate,side _ a,high_frame,unpack,odd_slot,exchange,select,a,shifted,right,
    if_false,if_true,high_space Q V y a]
  group

theorem det_fixed (k : ℤ) :
    Torus.determinant k (unpack (Q,V)) = Torus.determinant k (planted Q V) := by
  rw [← eliminate,determinant_rotated]

theorem fixed (β : ℝ) (k : ℤ) :
    density β k (unpack (Q,V)) = density β k (planted Q V) := by
  rw [← eliminate,density_rotated]

end Decimation

#print axioms Decimation.low_space
#print axioms Decimation.low_time
#print axioms Decimation.high_space
#print axioms Decimation.high_time
#print axioms Decimation.eliminate
#print axioms Decimation.det_fixed
#print axioms Decimation.fixed

end FiveBox
end YMCS.Marked.FiniteLevel
