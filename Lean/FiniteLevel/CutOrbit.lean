import CutPasteLaw
/-!
# Reindex an arbitrary site cut as a final-axis history
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace Cut
variable (c : Cut N)

def perm : Rigid.Order := Equiv.swap 2 c.axis
lemma turn : c.perm 2 = c.axis := Equiv.swap_apply_left _ _
def shape : Shape := N ∘ c.perm
lemma length : (c.shape 2).val = endIndex c.n + 1 := by
  change (N (c.perm 2)).val = _
  rw [turn,c.period]

def origin : Site N := Pi.single c.axis c.base
def point (x : Bridge.Plane.Base c.shape) (i : ℕ) :=
  Rigid.turn c.perm N (Bridge.Plane.join x i) + c.origin

def present (U : Field N) := Rigid.reindex c.origin c.perm U

lemma point_axis (x : Bridge.Plane.Base c.shape) (i : ℕ) :
    c.coord (c.point x i) = i := by
  rw [coord,point,Pi.add_apply,origin,Pi.single_eq_same,add_sub_cancel_right]
  generalize h : c.axis = d
  have q := c.turn.trans h
  subst d
  exact Rigid.look c.perm _ 2

lemma point_height (x : Bridge.Plane.Base c.shape) {i : ℕ} (h : i < (N c.axis).val) :
    c.height (c.point x i) = i := by
  rw [height,point_axis,ZMod.val_natCast_of_lt h]

lemma point_other (x : Bridge.Plane.Base c.shape) (i j : ℕ) {a : Axis} (p : a ≠ c.axis) :
    c.point x i a = c.point x j a := by
  obtain ⟨b,rfl⟩ := c.perm.surjective a
  have e : b ≠ 2 := by rintro rfl; exact p c.turn
  rw [point,point,Pi.add_apply,Pi.add_apply,Rigid.look,Rigid.look]
  fin_cases b <;> first | rfl | contradiction

lemma point_step (x : Bridge.Plane.Base c.shape) (i : ℕ) :
    Torus.step (c.point x i) c.axis = c.point x (i+1) := by
  funext j
  by_cases h : j = c.axis
  · subst j
    have a := c.point_axis x i
    have b := c.point_axis x (i+1)
    rw [coord] at a b
    rw [Torus.step,Pi.add_apply,Pi.single_eq_same]
    rw [Nat.cast_add,Nat.cast_one] at b
    exact sub_left_inj (a:=c.base) |>.mp (by rw [add_sub_right_comm,a,b])
  · simp [Torus.step,h,c.point_other x i (i+1) h]

lemma point_back (x : Bridge.Plane.Base c.shape) {i j : ℕ} (t : i+j = (N c.axis).val) :
    c.image (c.point x i) = c.point x j := by
  funext a
  by_cases h : a = c.axis
  · subst a
    apply (sub_left_inj (a:=c.base)).mp
    change c.coord (c.foot false _) = c.coord _
    rw [coord_foot,point_axis,point_axis]
    have e : (i:ZMod (N c.axis).val) + (j:ZMod (N c.axis).val) = 0 := by
      rw [← Nat.cast_add,t,ZMod.natCast_self]
    simp
    exact neg_eq_of_add_eq_zero_right e
  · rw [image_ne _ _ h,point_other _ _ _ _ h]

end Cut

end SiteCut

#print axioms SiteCut.Cut.turn
#print axioms SiteCut.Cut.length
#print axioms SiteCut.Cut.point_axis
#print axioms SiteCut.Cut.point_height
#print axioms SiteCut.Cut.point_other
#print axioms SiteCut.Cut.point_step
#print axioms SiteCut.Cut.point_back

end FiveBox
end YMCS.Marked.FiniteLevel
