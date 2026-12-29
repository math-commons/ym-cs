import LoopField
import CellCoordinates
/-!
# Range of the spatial Wilson observable on one time slice
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open Bridge

structure Spatial (N : Shape) extends Contour N where
  at_zero : point 2 = 0
  flat : ∀ a ∈ word, a.1 ≠ 2

namespace Spatial
variable {n : ℕ}

def fill (X : Plane.Links N) (e : Site N × Axis) : SU :=
  if h : e.2.val < 2 then X ((e.1 0,e.1 1),⟨e.2.val,h⟩) else 1

lemma fill_continuous : Continuous (fill (N:=N)) := by
  apply continuous_pi
  intro e
  unfold fill
  split <;> fun_prop

lemma zero_site (e : (N 2).val = n+1) (x : Site N) (a : x 2 = 0) :
    Plane.point e ((x 0,x 1),0) = x := by
  have h : Plane.clock e 0 = 0 := (ZMod.val_injective _)
    ((Plane.clock_val e 0).trans ZMod.val_zero.symm)
  funext i
  fin_cases i
  · rfl
  · rfl
  exact h.trans a.symm

lemma fill_links (e : (N 2).val = n+1) (U : Field N)
    (x : Site N) (a : x 2 = 0) (i : Axis) (b : i ≠ 2) :
    fill (Plane.links e U 0) (x,i) = U (x,i) := by
  have h : i.val < 2 := by fin_cases i <;> first | decide | exact (b rfl).elim
  rw [fill,dif_pos h]
  exact congrArg (fun y => U (y,i)) (zero_site e x a)

lemma fill_along (e : (N 2).val = n+1) (U : Field N)
    (x : Site N) (a : x 2 = 0) (p : List Dir) (b : ∀ i ∈ p, i.1 ≠ 2) :
    (links (fill (Plane.links e U 0))).along x p = (links U).along x p := by
  induction p generalizing x with
  | nil => rfl
  | cons i p ih =>
    have j : i.1 ≠ 2 := b i (List.mem_cons_self)
    have r : (Pi.single i.1 1 : Site N) 2 = 0 := Pi.single_eq_of_ne (Ne.symm j) _
    have c : (x + (links U).shift i) 2 = 0 := by simp [links,ite_apply,a,r]
    have y : (links (fill (Plane.links e U 0))).U x i = (links U).U x i := by
      simp only [links]
      split
      · rw [fill_links e U _ (by simp [a,r]) _ j]
      rw [fill_links e U _ a _ j]
    rw [Links.along,Links.along,y]
    exact congrArg ((links U).U x i * ·)
      (ih _ c fun j z => b j (List.mem_cons_of_mem _ z))

variable (C : Spatial N)

def eval (X : Plane.Links N) := C.value (fill X)

theorem actual (e : (N 2).val = n+1) (U : Field N) :
    C.eval (Plane.links e U 0) = C.value U := by
  rw [eval,Contour.value,Contour.hol,fill_along e U _ C.at_zero _ C.flat]
  rfl

theorem cont : Continuous C.eval := C.toContour.continuous.comp fill_continuous

def multiplier : Insertion (Plane.Links N) :=
  ⟨C.eval,C.cont.measurable,fun _ => C.bound _,fun _ => C.real _⟩

end Spatial

#print axioms Spatial.fill_continuous
#print axioms Spatial.zero_site
#print axioms Spatial.fill_links
#print axioms Spatial.fill_along
#print axioms Spatial.actual
#print axioms Spatial.cont

end YMCS.Torus.WilsonLoop
