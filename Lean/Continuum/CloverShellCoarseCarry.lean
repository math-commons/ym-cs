import CloverShellCoarsePathLimit
/-! Insert extra rows in a free cyclic interval. Each lifted residue moves by either zero or the extension length. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

def displaced (x y : ZMod s) (j : ℕ) : ℕ := if x.val+y.val < s then x.val else x.val+j

lemma displaced_bounds [NeZero s] (x y : ZMod s) (j : ℕ) :
    x.val ≤ displaced x y j ∧ displaced x y j ≤ x.val+j ∧ displaced x y j < s+j := by
  have := x.val_lt
  unfold displaced
  split <;> omega

lemma displaced_sum [NeZero s] (x y : ZMod s) (j : ℕ) {t : ℕ}
    (a : x+y = (t:ZMod s)) (b : t < s) :
    (displaced x y j : ZMod (s+j)) + y.val = t := by
  have e : (x+y).val = t := by rw [a,ZMod.val_natCast,Nat.mod_eq_of_lt b]
  rw [← Nat.cast_add]
  unfold displaced
  split
  · rename_i h
    rw [ZMod.val_add_of_lt h] at e
    rw [e]
  rename_i h
  have u := ZMod.val_add_val_of_le (a:=x) (b:=y) (le_of_not_gt h)
  rw [show x.val+j+y.val = t+(s+j) by omega,Nat.cast_add,ZMod.natCast_self,add_zero]

def increment (j : ℕ) (d : Axis) := if d = 2 then j else 0

def movePoint (q : Mesh 1) (x y : Site q.sides) (j : ℕ) : Site (stretch q j).sides :=
  fun d => (displaced (x d) (y d) (increment j d) : ℕ)

lemma movePoint_val (q : Mesh 1) (x y : Site q.sides) (j : ℕ) (d : Axis) :
    (movePoint q x y j d).val = displaced (x d) (y d) (increment j d) := by
  rw [movePoint,ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (displaced_bounds (x d) (y d) (increment j d)).2.2
end Unpaired

end YMCS.Marked.Shell
end
