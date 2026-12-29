import SixBases
/-!
# A two-site time cell on the periodic three-dimensional lattice
Each old site has an even and an odd lift. Spatial lengths are unchanged.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Decimation
open MeasureTheory
variable {M : Shape}

def size (i : Axis) : ℕ+ := if i = 2 then 2 else 1
def twice (M : Shape) : Shape := fun i => size i * M i
def digit (b : Bool) (i : Axis) : ℕ := if i = 2 ∧ b = true then 1 else 0

def lift (x : Site M) (b : Bool) : Site (twice M) :=
  fun i => ↑((size i).val * (x i).val + digit b i)

def parent (x : Site (twice M)) : Site M :=
  fun i => ↑((x i).val / (size i).val)

def odd (x : Site (twice M)) : Bool := decide ((x 2).val % 2 = 1)

lemma digit_lt (b : Bool) (i : Axis) : digit b i < (size i).val := by
  cases b <;> fin_cases i <;> decide

lemma lift_val (x : Site M) (b : Bool) (i : Axis) :
    (lift x b i).val = (size i).val * (x i).val + digit b i := by
  apply ZMod.val_natCast_of_lt
  change _ < (size i).val * (M i).val
  exact (Nat.add_lt_add_left (digit_lt b i) _).trans_le
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (ZMod.val_lt _))

lemma parent_lift (x : Site M) (b : Bool) : parent (lift x b) = x := by
  funext i
  rw [parent,lift_val,Nat.mul_add_div (size i).pos,Nat.div_eq_of_lt (digit_lt _ _),
    Nat.add_zero,ZMod.natCast_zmod_val]

lemma odd_lift (x : Site M) (b : Bool) : odd (lift x b) = b := by
  rw [odd,lift_val]
  change decide ((2*(x 2).val + digit b 2)%2 = 1) = b
  cases b
  · rw [decide_eq_false_iff_not,show digit false 2 = 0 by decide]; omega
  rw [decide_eq_true_eq,show digit true 2 = 1 by decide]; omega

lemma parent_val (x : Site (twice M)) (i : Axis) :
    (parent x i).val = (x i).val / (size i).val := by
  apply ZMod.val_natCast_of_lt
  rw [Nat.div_lt_iff_lt_mul (size i).pos,Nat.mul_comm]
  exact ZMod.val_lt _

lemma lift_parent (x : Site (twice M)) : lift (parent x) (odd x) = x := by
  funext i
  apply ZMod.val_injective
  rw [lift_val,parent_val]
  by_cases a : i = 2
  · subst i
    change 2*((x 2).val/2) + digit (odd x) 2 = _
    by_cases z : (x 2).val%2 = 1
    · rw [show odd x = true by simp [odd,z],show digit true 2 = 1 by decide]; omega
    rw [show odd x = false by simp [odd,z],show digit false 2 = 0 by decide]; omega
  simp [size,digit,a]

def splitSite (M : Shape) : Site (twice M) ≃ Site M × Bool where
  toFun x := (parent x,odd x)
  invFun p := lift p.1 p.2
  left_inv := lift_parent
  right_inv _ := Prod.ext (parent_lift ..) (odd_lift ..)

end Decimation

#print axioms Decimation.lift_val
#print axioms Decimation.parent_lift
#print axioms Decimation.odd_lift
#print axioms Decimation.parent_val
#print axioms Decimation.lift_parent

end FiveBox
end YMCS.Marked.FiniteLevel
