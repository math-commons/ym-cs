import ClosedWilson
/-!
# Opposite site cuts on a rectangular periodic lattice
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

structure Cut (N : Shape) where
  axis : Axis
  base : ZMod (N axis).val
  n : ℕ
  period : (N axis).val = endIndex n + 1

abbrev Place (N : Shape) := Site N × Axis
namespace Cut
variable (c : Cut N)

def width := c.n + 2

lemma period_width : (N c.axis).val = c.width + c.width := by
  have h := c.period
  unfold width
  unfold endIndex at h
  omega

lemma two : 2 ≤ c.width := Nat.le_add_left _ _

def coord (x : Site N) := x c.axis - c.base
def height (x : Site N) := (c.coord x).val

lemma bound (x : Site N) : c.height x < c.width + c.width :=
  (ZMod.val_lt _).trans_eq c.period_width

def image (x : Site N) : Site N := Function.update x c.axis (c.base + c.base - x c.axis)

lemma image_same (x : Site N) : c.image x c.axis = c.base + c.base - x c.axis := by
  simp [image]

lemma image_ne (x : Site N) {a : Axis} (t : a ≠ c.axis) : c.image x a = x a := by
  simp [image,t]

lemma image_image (x : Site N) : c.image (c.image x) = x := by
  funext i
  by_cases t : i = c.axis
  · subst i; rw [image_same,image_same,sub_sub_cancel]
  · rw [image_ne _ _ t,image_ne _ _ t]

lemma image_step (x : Site N) {i : Axis} (h : i ≠ c.axis) :
    c.image (Torus.step x i) = Torus.step (c.image x) i := by
  funext j
  by_cases p : j = c.axis
  · subst j
    simp [image,Torus.step,Ne.symm h]
  · simp [image,Torus.step,p]

lemma image_back (x : Site N) :
    Torus.step (c.image (Torus.step x c.axis)) c.axis = c.image x := by
  funext i
  by_cases t : i = c.axis
  · subst i
    simp [image,Torus.step]
    abel
  · simp [image,Torus.step,t]

def foot (b : Bool) (x : Site N) := if b then c.image (Torus.step x c.axis) else c.image x

lemma foot_foot (b : Bool) (x : Site N) : c.foot b (c.foot b x) = x := by
  cases b <;> simp [foot,image_back,image_image]

lemma coord_foot (b : Bool) (x : Site N) :
    c.coord (c.foot b x) = -c.coord x - (b.toNat:ZMod (N c.axis).val) := by
  cases b <;> simp [coord,foot,image,Torus.step] <;> abel

end Cut

end SiteCut

#print axioms SiteCut.Cut.period_width
#print axioms SiteCut.Cut.two
#print axioms SiteCut.Cut.bound
#print axioms SiteCut.Cut.image_same
#print axioms SiteCut.Cut.image_ne
#print axioms SiteCut.Cut.image_image
#print axioms SiteCut.Cut.image_step
#print axioms SiteCut.Cut.image_back
#print axioms SiteCut.Cut.foot_foot
#print axioms SiteCut.Cut.coord_foot

end FiveBox
end YMCS.Marked.FiniteLevel
