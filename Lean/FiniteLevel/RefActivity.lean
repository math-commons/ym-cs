import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Complex extension of ym-torus/verification/TwistAudit/SpliceCumulantGas.lean.
Use the deletion identity with the diagonal term included in the row budget.
The relative estimate retains the phase, without a branch of a logarithm. -/
noncomputable section
namespace YMCS.Wilson.Activity
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} [Fintype I]

abbrev Field (I : Type) := I → ℂ
def mask (K : I → I → ℂ) (i : I) (x : Field I) : Field I := fun j => K i j * x j

structure Rule (Z : Field I → ℂ) (K : I → I → ℂ) : Prop where
  empty : Z 0 = 1
  diag (i) : K i i = 0
  cap (i j) : ‖K i j‖ ≤ 1
  change (i) (x y : Field I) (agree : ∀ j, j ≠ i → y j = x j) :
    Z y = Z x + (y i - x i) * Z (mask K i x)

def Budget (K : I → I → ℂ) (b a : I → ℝ) : Prop :=
  ∀ i, ∑ j, ‖K i j-1‖ * b j * Real.exp (a j) ≤ a i

def Inside (b : I → ℝ) (s : Finset I) (x : Field I) :=
  ∀ i, ‖x i‖ ≤ b i ∧ (i ∉ s → x i = 0)

def cost (a : I → ℝ) (x y : Field I) (s : Finset I) :=
  ∑ j ∈ s, ‖y j-x j‖ * Real.exp (a j)

lemma one_move {X Y V v : ℂ} {u r : ℝ} (q : 0 < ‖V‖)
    (price : ‖V‖*Real.exp r ≤ Real.exp u*‖X‖) (c : ‖v‖ * Real.exp u ≤ r)
    (step : Y = X+v*V) : 0 < ‖Y‖ ∧ ‖V‖ ≤ Real.exp u * ‖Y‖ := by
  have z : 1 + ‖v‖*Real.exp u ≤ Real.exp r := by
    linarith only [c,Real.add_one_le_exp r]
  have g := (mul_le_mul_of_nonneg_left z q.le).trans price
  have t : ‖X‖ ≤ ‖Y‖ + ‖v‖*‖V‖ := by
    simpa only [step,add_sub_cancel_right,norm_mul] using norm_sub_le Y (v*V)
  have e : ‖V‖ ≤ Real.exp u * ‖Y‖ := by
    linarith only [g,mul_le_mul_of_nonneg_left t (Real.exp_pos u).le]
  exact ⟨pos_of_mul_pos_right (q.trans_le e) (Real.exp_pos _).le,e⟩

lemma absolute {X Y : ℂ} {a : ℝ} (e : ‖Y-X‖ ≤ ‖X‖*(Real.exp a-1)) :
    ‖Y‖ ≤ ‖X‖ * Real.exp a := by
  have t : ‖Y‖ ≤ ‖Y-X‖ + ‖X‖ := by simpa only [sub_add_cancel] using norm_add_le (Y-X) X
  linarith only [t,e]

lemma chain {X Y Z : ℂ} {a b : ℝ}
    (u : ‖Y-X‖ ≤ ‖X‖*(Real.exp a-1)) (v : ‖Z-Y‖ ≤ ‖Y‖*(Real.exp b-1)) (p : 0 ≤ b) :
    ‖Z-X‖ ≤ ‖X‖*(Real.exp (a+b)-1) := by
  have g : 0 ≤ Real.exp b - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr p)
  have t : ‖Z-X‖ ≤ ‖Z-Y‖ + ‖Y-X‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (Z-Y) (Y-X)
  rw [Real.exp_add]
  linarith only [t,u,v,mul_le_mul_of_nonneg_right (absolute u) g]

#print axioms one_move
#print axioms absolute
#print axioms chain

end YMCS.Wilson.Activity
