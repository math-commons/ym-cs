import CutMarks
/-!
# Reflection law for the two types of scalar marks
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

open Vacuum Vacuum.Comparison
lemma mark_mirror (p : Bool) (e : Place N) (U : Field N) :
    mark p e (c.mirror U) = mark p (c.reflectMark p e) U := by
  obtain ⟨x,i⟩ := e
  cases p
  · change defect (c.mirror U (x,i)) = defect (U (c.edge (x,i)))
    rw [mirror]
    split
    · exact inverse_charge _
    · rfl
  · change defect (face (c.mirror U) x (i+1) (i+2)) =
      defect (face U (c.foot (decide (i ≠ c.axis)) x) (i+1) (i+2))
    have p : ∀ a : Axis, a+1 ≠ a ∧ a+2 ≠ a ∧ a+1 ≠ a+2 := by decide
    by_cases h : i = c.axis
    · rw [decide_eq_false (not_not.mpr h),c.pair_face U x
         ((p i).1.trans_eq h) ((p i).2.1.trans_eq h)]
    rw [decide_eq_true h]
    have u : i+1 = c.axis ∨ i+2 = c.axis :=
      (by decide : ∀ i j : Axis, i ≠ j → i+1 = j ∨ i+2 = j) i c.axis h
    rcases u with a | a
    · rw [a,c.cross_face U x ((p i).2.2.symm.trans_eq a)]
    · rw [a,← Decimation.face_inv _ _ c.axis (i+1),← Decimation.face_inv U _ c.axis (i+1),
        inverse_charge,inverse_charge,c.cross_face U x ((p i).2.2.trans_eq a)]

lemma height_side (x : Site N) {i : Axis} (h : i ≠ c.axis) :
    c.height (Torus.step x i) = c.height x := by
  simp [height,coord,Torus.step,Ne.symm h]

lemma height_up {x : Site N} (h : c.inside true x) :
    c.height (Torus.step x c.axis) = c.height x + 1 := by
  have k : c.height x + 1 < (N c.axis).val := by
    simp [inside] at h
    rw [c.period_width]
    have := c.two
    omega
  have z : c.coord (Torus.step x c.axis) = ((c.height x + 1 : ℕ) : ZMod (N c.axis).val) := by
    simp [height,coord,Torus.step]
    abel
  exact (congrArg ZMod.val z).trans (ZMod.val_natCast_of_lt k)

end Cut

end SiteCut

#print axioms SiteCut.Cut.mark_mirror
#print axioms SiteCut.Cut.height_side
#print axioms SiteCut.Cut.height_up

end FiveBox
end YMCS.Marked.FiniteLevel
