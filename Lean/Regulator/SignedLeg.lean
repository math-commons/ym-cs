import WardWords
import LinkVariation
import Mathlib.Data.ZMod.ValMinAbs

namespace YMCS.Ward.Path
open Torus Torus.Prediction
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

variable {B : Type*} [AddCommGroup B] {M : Shape}

/-- The sum along a signed straight segment, with the negative
segment using the same positive edges and a minus sign. -/
def primitive (F : ℤ → B) (n : ℤ) : B :=
  Int.inductionOn' (motive := fun _ => B) n 0 0
    (fun k _ s => s + F k) (fun k _ s => s - F (k-1))

lemma start (F : ℤ → B) : primitive F 0 = 0 := by
  rw [primitive,Int.inductionOn'_self]

lemma step (F : ℤ → B) (n : ℤ) : primitive F (n+1) = primitive F n + F n := by
  rcases le_or_gt 0 n with h|h
  · rw [primitive,Int.inductionOn'_add_one h]; rfl
  have e : primitive F (n+1-1) = primitive F (n+1) - F (n+1-1) := by
    rw [primitive,Int.inductionOn'_sub_one (by omega : n+1 ≤ 0)]
    rfl
  rw [add_sub_cancel_right] at e
  exact (eq_sub_iff_add_eq.mp e).symm

def walk (y : Site M) (j : Axis) (n : ℤ) := y + n • d M j

lemma here (y : Site M) (j : Axis) : walk y j 0 = y := by simp [walk]

lemma next (y : Site M) (j : Axis) (n : ℤ) : walk y j (n+1) = walk y j n + d M j := by
  simp [walk,add_smul,add_assoc]

lemma shift (y : Site M) (i j : Axis) (n : ℤ) :
    walk (y + d M i) j n = walk y j n + d M i := by
  unfold walk; abel

abbrev Links (M : Shape) (B : Type*) := Site M → Axis → B

def leg (A : Links M B) (y : Site M) (j : Axis) (n : ℤ) :=
  primitive (fun k => A (walk y j k) j) n

def curl (A : Links M B) (y : Site M) (i j : Axis) :=
  A y i + A (y + d M i) j - A (y + d M j) i - A y j

def strip (A : Links M B) (y : Site M) (i j : Axis) (n : ℤ) :=
  leg A (y+d M i) j n - leg A y j n - (A (walk y j n) i - A y i)

theorem strip_zero (A : Links M B) (y : Site M) (i j : Axis) :
    strip A y i j 0 = 0 := by simp [strip,leg,start,here]

theorem strip_step (A : Links M B) (y : Site M) (i j : Axis) (n : ℤ) :
    strip A y i j (n+1) - strip A y i j n = curl A (walk y j n) i j := by
  simp only [strip,curl,leg,step,shift,next]
  abel

end
end YMCS.Ward.Path
