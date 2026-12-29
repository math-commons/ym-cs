import SignedFiveJoint
import CloverShellLayoutTerminal
/-! Distinct copies of every plaquette base point of a rectangular subcube. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


abbrev Slots (m : ℕ) := Axis → Fin m
def atSlot (N : Shape) (x : Slots m) : Site N := fun d => ((x d).val : ZMod (N d).val)
variable {i : ℕ}

def slotCopy (r : ℕ) (u : Slots i × Slots m) : Site (board r i) :=
  atSlot _ u.2 + repeatSite r _ u.1

lemma before_next (r j d : ℕ) (a : d ≤ r) :
    d + span r j < span r (j+1) := by
  unfold span
  rw [Nat.mul_add 2 j 1, Nat.add_mul, Nat.mul_one, Nat.mul_add 2 r 1]
  omega

lemma span_mono (r : ℕ) {j l : ℕ} (a : j ≤ l) : span r j ≤ span r l :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)

lemma slot_value (h : 0 < i) (a : m ≤ r + 1) (u : Slots i × Slots m) (e : Axis) :
    (slotCopy r u e).val = (u.2 e).val + span r (u.1 e).val := by
  have b := (before_next r (u.1 e).val (u.2 e).val (by omega)).trans_le
    (span_mono r (u.1 e).isLt)
  simp only [slotCopy,Pi.add_apply,atSlot,repeat_axis,← Nat.cast_add,ZMod.val_natCast,
    board_length r h,Nat.mod_eq_of_lt b]

lemma slot_inj (h : 0 < i) (a : m ≤ r + 1) :
    Function.Injective (slotCopy (i:=i) (m:=m) r) := by
  intro x y z
  have c (e : Axis) := congrArg ZMod.val (congrFun z e)
  simp only [slot_value h a] at c
  have l (e : Axis) : (x.1 e).val = (y.1 e).val := by
    rcases lt_trichotomy (x.1 e).val (y.1 e).val with b|b|b
    · have q := (before_next r (x.1 e).val (x.2 e).val (by omega)).trans_le (span_mono r b)
      have := c e
      omega
    · exact b
    have q := (before_next r (y.1 e).val (y.2 e).val (by omega)).trans_le (span_mono r b)
    have := c e
    omega
  refine Prod.ext (funext fun e => Fin.ext (l e)) (funext fun e => Fin.ext ?_)
  have v := c e
  rw [l e] at v
  exact Nat.add_right_cancel v

end YMCS.Marked.Shell.LocalPhase
end
