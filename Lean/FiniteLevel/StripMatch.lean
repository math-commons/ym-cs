import StripSiteMean
/-!
# Transferring all plaquettes of an interior date between two time lengths
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
open FiveBox FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
open Physical
variable {C D c δ : ℝ}

variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}

lemma next_time {N : Shape} (x : Site N) (q : (x 2).val+1 < r) (e : r ≤ (N 2).val)
    (i : Axis) : (Torus.step x i 2).val < r := by
  by_cases p : i = 2
  · subst i
    have v := lt_of_lt_of_le q e
    simp [Torus.step,ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt v,
      Nat.mod_eq_of_lt (show 1 < (N 2).val by omega),q]
  simp [Torus.step,Pi.single_eq_of_ne (Ne.symm p)]
  omega

lemma read_next (w : LengthChange.Match x y) (h : LinkRP.margin r 1 x)
    (U : Torus.Field (rect a b r s)) (i z : Axis) :
    shortField U (Torus.step x i,z) = U (Torus.step y i,z) := by
  have t : LengthChange.Match (Torus.step x i) (Torus.step y i) :=
    matched_step w (d:=0) h i false
  exact read_link t (next_time x h.2 (by rw [LengthChange.count]; omega) i) U z

lemma read_defect (w : LengthChange.Match x y) (h : LinkRP.margin r 1 x)
    (U : Torus.Field (rect a b r s)) (i : Axis) :
    SiteCut.mark true (x,i) (shortField U) = SiteCut.mark true (y,i) U := by
  have q (i : Axis) : shortField U (x,i) = U (y,i) := read_link w (by have := h.2;omega) U i
  simp only [SiteCut.mark,↓reduceIte,Torus.face,q,read_next w h U]

lemma cross_row (h : 1 ≤ j) (e : j+1 < r) (β : ℝ) (U : Torus.Field (rect a b r s)) :
    row β j (shortField U) = row β j U := by
  unfold row
  have p : j < (rect a b r r 2).val := by rw [LengthChange.count]; omega
  have q : j < (rect a b r s 2).val := by rw [LengthChange.count]; omega
  have f (x : Base (rect a b r r)) :
      LengthChange.Match (Plane.join (N:=rect a b r r) x j) (Plane.join (N:=rect a b r s) x j) :=
    ⟨rfl,rfl,(ZMod.val_natCast_of_lt p).trans (ZMod.val_natCast_of_lt q).symm⟩
  have g (x : Base (rect a b r r)) : LinkRP.margin r 1 (Plane.join (N:=rect a b r r) x j) := by
    change 1 ≤ (j : Date (rect a b r r)).val ∧ (j : Date (rect a b r r)).val + 1 < r
    rw [ZMod.val_natCast_of_lt p]
    exact ⟨h,e⟩
  refine congrArg (fun z => β / area (rect a b r r) * z) ?_
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => read_defect (f x) (g x) U i

#print axioms next_time
#print axioms read_next
#print axioms read_defect
#print axioms cross_row

end YMCS.Marked.FiniteLevel.Flow.Strips
