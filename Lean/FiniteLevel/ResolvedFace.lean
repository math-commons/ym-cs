import ResolvedLink
/-!
# The plaquette holonomy has a fresh Haar factor on a nondegenerate rectangle
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Resolved

open YMCS.Torus YMCS.Torus.Vacuum MeasureTheory Filter Real
open scoped Topology
variable {N : Shape}


open YMCS.Level.Patch

theorem moving (x : Site N) (j : Axis) (h : 1 < (N j).val) : step x j ≠ x := by
  intro q
  have e : x j + 1 = x j := by simpa [Torus.step] using congrFun q j
  have u := congrArg ZMod.val (add_left_cancel (e.trans (add_zero _).symm))
  rw [ZMod.val_one'' h.ne',ZMod.val_zero] at u
  contradiction

theorem fresh (x : Site N) {i j : Axis} (a : i ≠ j) (h : 1 < (N j).val) :
    free (fun U => face U x i j) (x,i) := by
  intro U
  refine ⟨U (step x i,j) * (U (step x j,i))⁻¹ * (U (x,j))⁻¹,fun V => ?_⟩
  simp [face,refresh,a.symm,moving x j h,mul_assoc]

def plaquette (x : Site N) (i j : Axis) (U : Field N) := scalar (face U x i j)

theorem diffuse (x : Site N) {i j : Axis} (a : i ≠ j) (h : 1 < (N j).val) :
    Nonatomic (plaquette x i j) :=
  no_atom (fresh x a h) (face_continuous _ _ _).measurable

#print axioms moving
#print axioms fresh
#print axioms diffuse

end YMCS.Resolved
