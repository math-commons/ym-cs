import NearestLift
/-!
# Geometric cost of the elementary loop for a single transformed link
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open Vacuum (defect)
open Ward.Path RootCount

open Vacuum.Forest
open LatticePaths

lemma one_step (U : Field N) (x : Site N) (d : Dir) :
    dist (locate (x + (links U).shift d)) (locate x) ≤ 1 := by
  rcases d with ⟨a,b⟩
  cases b
  · rw [dist_comm]
    exact step_len x a
  · have h := step_len (x - Pi.single a 1) a
    rw [Torus.step,sub_add_cancel,sub_eq_add_neg] at h
    exact h

lemma reach (U : Field N) (o : Site N) (w : List Dir) :
    dist (locate ((links U).endAt o w)) (locate o) ≤ w.length := by
  induction w generalizing o with
  | nil => simp [Links.endAt]
  | cons d w ih =>
    rw [Links.start,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (dist_triangle _ _ _).trans (add_le_add (ih _) (one_step U o d))

def detour (o x : Site N) (a : Axis) := path o x ++ [(a,false)]
def perimeter (o x : Site N) (a : Axis) :=
  (detour o x a).length + (path o (Torus.step x a)).length

lemma size_edge {j b : State N} {x : Site N} (a : Axis) (h : dist (locate x) (site b) ≤ 1) :
    (perimeter j.1 x a : ℝ) ≤ 2 * dist (site b) (site j) + 4 := by
  simp only [perimeter,detour,List.length_append,List.length_cons,List.length_nil,Nat.cast_add,
    Nat.cast_zero,Nat.cast_one,shortest]
  have v := step_len x a
  rw [dist_comm] at v
  unfold site at *
  linarith [dist_triangle (locate x) (locate b.1) (locate j.1),
    dist_triangle (locate (Torus.step x a)) (locate x) (locate j.1)]

lemma detour_end (U : Field N) (o x : Site N) (a : Axis) :
    (links U).endAt o (detour o x a) = (links U).endAt o (path o (Torus.step x a)) := by
  rw [arrives,detour,Links.endAt,List.map_append,List.sum_append,← add_assoc]
  change (links U).endAt o (path o x) + _ = _
  rw [arrives,List.map_singleton,List.sum_singleton]
  rfl

lemma detour_along (U : Field N) (o x : Site N) (a : Axis) :
    (links U).along o (detour o x a) = frame U o x * U (x,a) := by
  rw [detour,Links.join,arrives,Links.along,Links.along,mul_one]
  rfl

lemma detour_defect (U : Field N) (o x : Site N) (a : Axis) :
    2 * defect (rotate (frame U o) U (x,a)) =
      ‖((links U).along o (detour o x a)).val -
        ((links U).along o (path o (Torus.step x a))).val‖^2 := by
  rw [detour_along,defect,← wilson_norm]
  exact congrArg (fun z : ℝ => z^2) (Fold.moved (frame U o) U x a)

end LocalDet

#print axioms LocalDet.one_step
#print axioms LocalDet.reach
#print axioms LocalDet.size_edge
#print axioms LocalDet.detour_end
#print axioms LocalDet.detour_along
#print axioms LocalDet.detour_defect

end FiveBox
end YMCS.Marked.FiniteLevel
