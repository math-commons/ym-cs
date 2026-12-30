import WOffsetEntry
import WOffsetCost
/-! Short time averages of the two positive-side representatives. Reflection fixes the original date. -/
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
variable (P : StripFrame) {θ : ℝ} {m : ℕ}

lemma source_date (x : Site N) (h : ℤ) :
    P.setAt x h 2 = x 2 := by
  have w : (2:Axis) ≠ P.axes 2 := by
    rcases P.plane with ⟨q,_⟩|⟨q,_⟩ <;> rw [q] <;> decide
  exact Function.update_of_ne w _ _

def spread (β : ℝ) (k a : ℕ) (v : Plane.Base N) (h u : ℤ) (i : Fin m) :=
  P.mark β k a (Plane.join v ((u+i.val:ℤ):Stamp N)) h

lemma spread_cont (a : ℕ) (v : Plane.Base N) (h u : ℤ) (i : Fin m) :
    Continuous (P.spread β k a v h u i) := P.mark_cont _ _ _

lemma spread_slab (e : XJ.Cut (P.grid N) r) {R h : ℤ} (v : Plane.Base N) (u : ℤ)
    (z : 0 ≤ R) (lo : R ≤ h) (hi : h+(a:ℤ) ≤ r-R-1) (i : Fin m) :
    Slab R (r-R-1) (P.spread β k a v h u i) :=
  P.mark_support e _ z lo hi

lemma spread_control (d : Priced N β k a θ) (v : Plane.Base N) (h u t : ℤ) (i j : Fin m)
    (bound : 2*(m-1) ≤ (N 2).val) :
    ‖XJ.innerRP β k (moveField (t-1) (P.spread β k a v h u i))
      (P.spread β k a v h u j)‖ ≤ major θ (N 2).val (delay i j) := by
  rw [spread,spread,P.reflect_pair d.box d.inv]
  apply d.distance _ _ _ _ bound
  rw [source_date,source_date]
  change (((u+i.val:ℤ):Stamp N) - ((u+j.val:ℤ):Stamp N)) = _
  push_cast
  abel

def offset (v : Plane.Base N) (d : ℤ) : Plane.Base N :=
  base (P.setAt (Plane.join v 0) d)

lemma horizontal (x : Site N) (j : Axis) (h : ℤ) (w : j ≠ P.axes 2) :
    P.setAt x h j = x j := Function.update_of_ne w _ _

lemma offset_diff (v : Plane.Base N) (u z x y : ℤ) :
    base (P.setAt (Plane.join v (u:Stamp N)) x) -
      base (P.setAt (Plane.join 0 (z:Stamp N)) y) = P.offset v (x-y) := by
  have a (j : Axis) (t : j ≠ 2) :
      P.setAt (Plane.join v (u:Stamp N)) x j - P.setAt (Plane.join 0 (z:Stamp N)) y j =
      P.setAt (Plane.join v 0) (x-y) j := by
    by_cases r : j = P.axes 2
    · subst j; simp [setAt]
    rw [horizontal _ _ _ _ r,horizontal _ _ _ _ r,horizontal _ _ _ _ r]
    fin_cases j
    · exact sub_zero _
    · exact sub_zero _
    · exact (t rfl).elim
  exact Prod.ext (a 0 (by decide)) (a 1 (by decide))

def read (β : ℝ) (k a b : ℕ) (v : Plane.Base N) (u : ℤ) :=
  across β k (atPlace v a) (boxSquare N b) u

theorem spread_mixed (d : EvenBox N) (f : 1 ≤ β) (v : Plane.Base N) (x y t u : ℤ)
    (i j : Fin m) :
    XJ.innerRP β k (moveField (t-1) (P.spread β k a v x u i))
        (P.spread β k b (0:Plane.Base N) y 0 j) =
      read β k a b (P.offset v (x+y+b+t)) (u+i.val-j.val) := by
  rw [spread,spread,P.reflect_pair d f]
  have w : P.setAt (Plane.join v ((u+i.val:ℤ):Stamp N)) (x+t) 2 -
      P.setAt (Plane.join 0 ((0+j.val:ℤ):Stamp N)) (-y-b) 2 =
      ((u+i.val-j.val:ℤ):Stamp N) := by
    rw [source_date,source_date]
    change (((u+i.val:ℤ):Stamp N) - ((0+j.val:ℤ):Stamp N)) = _
    rw [zero_add,Int.cast_sub]
  rw [sites_pair _ _ _ w,offset_diff,show x+t-(-y-b)=x+y+b+t by omega]
  rfl

end StripFrame
#print axioms StripFrame.spread_control
#print axioms StripFrame.spread_mixed

end YMCS.Torus.WilsonLoop.Time.Separation
