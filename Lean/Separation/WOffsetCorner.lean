import WOffsetSupport
import WOffsetRotate
import WOffsetPair
/-! Fill only the coordinate normal to a spatial strip. The other two coordinates stay fixed. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

namespace StripFrame
open Rigid (turn look)
variable (P : StripFrame)

def setAt (x : Site N) (h : ℤ) : Site N :=
  Function.update x (P.axes 2) (h : ZMod (N (P.axes 2)).val)

def cursor (x : Site N) (h : ℤ) : Site (P.grid N) := (turn P.axes N).symm (P.setAt x h)

lemma cursor_val (x : Site N) (h : ℤ) : P.cursor x h 2 = (h:Stamp (P.grid N)) := by
  refine (look (N:=N) P.axes (P.cursor x h) 2).symm.trans ?_
  simp [cursor,setAt]
  rfl

lemma cursor_ne (x : Site N) (h : ℤ) (j : Axis) (w : j ≠ 2) :
    P.cursor x h j = x (P.axes j) := by
  refine (look (N:=N) P.axes (P.cursor x h) j).symm.trans ?_
  simp [cursor,setAt,Function.update_of_ne (P.axes.injective.ne w)]

lemma raised (x : Site N) (h t : ℤ) :
    P.cursor x h + Plane.join 0 (t:Stamp (P.grid N)) = P.cursor x (h+t) := by
  funext j
  by_cases w : j = 2
  · subst j
    rw [Pi.add_apply,cursor_val,cursor_val,Int.cast_add]
    rfl
  have z : Plane.join 0 (t:Stamp (P.grid N)) j = 0 := by
    fin_cases j <;> simp_all [Plane.join] <;> rfl
  rw [Pi.add_apply,z,add_zero,cursor_ne _ _ _ _ w,cursor_ne _ _ _ _ w]

lemma mirrored (e : (P.grid N 2).val = endIndex n + 1) (x : Site N) (h : ℤ) (a : ℕ) :
    (origin e).image (Tile.reach 2 (P.cursor x h) a) = P.cursor x (-h-a) := by
  funext j
  by_cases w : j = 2
  · subst j
    rw [reflected_height,at_top _ (P.cursor_val x h),cursor_val]
    push_cast; abel
  rw [Separation.transverse e _ w,Tile.other (Ne.symm w),cursor_ne _ _ _ _ w,cursor_ne _ _ _ _ w]

def mark (β : ℝ) (k a : ℕ) (x : Site N) (h : ℤ) (U : Field (P.grid N)) :=
  (rectangle (P.cursor x h) 2 P.cross a a).value U / unitMean N β k a

lemma mark_cont (a : ℕ) (x : Site N) (h : ℤ) :
    Continuous (P.mark β k a x h) :=
  (Contour.continuous _).div_const _

lemma mark_support (e : XJ.Cut (P.grid N) r) {R h : ℤ} (x : Site N)
    (z : 0 ≤ R) (u : R ≤ h) (v : h+(a:ℤ) ≤ r-R-1) :
    Slab R (r-R-1) (P.mark β k a x h) := by
  intro U V g
  unfold mark
  rw [square_slab _ (P.cursor_val x h) e P.transverse z u v U V g]

lemma mark_shift (a : ℕ) (x : Site N) (h t : ℤ) (U : Field (P.grid N)) :
    moveField t (P.mark β k a x h) U = P.mark β k a x (h+t) U := by
  rw [moveField,mark,mark,shiftBy,traced_shift,raised]

lemma mark_mirror (e : (P.grid N 2).val = endIndex n + 1)
    (d : EvenBox N) (f : 1 ≤ β) (a : ℕ) (x : Site N) (h : ℤ) (U : Field (P.grid N)) :
    conj (P.mark β k a x h ((origin e).mirror U)) = P.mark β k a x (-h-a) U := by
  have r : conj (unitMean N β k a) = unitMean N β k a := mean_real _ d f
  have c (C : Contour (P.grid N)) : conj (C.value U) = C.value U := C.real U
  rw [mark,mark,folded_square e _ P.transverse,mirrored,map_div₀,c,r]

lemma mark_input (a : ℕ) (x : Site N) (h : ℤ) (U : Field N) :
    P.mark β k a x h (Rigid.axisMap P.axes U) = fieldAt β k a (P.setAt x h) U := by
  rw [mark,fieldAt,P.orient,cursor,Equiv.apply_symm_apply]

end StripFrame
#print axioms StripFrame.mark_mirror
#print axioms StripFrame.mark_input
#print axioms StripFrame.mark_support

end YMCS.Torus.WilsonLoop.Time.Separation
