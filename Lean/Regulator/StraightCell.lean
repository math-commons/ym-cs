import AnchorBlock
import RetainedField
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

open Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained
open Schur.Estimate
variable (y : Site M) (a : State M) (V : Field M)

def along (l : ℕ+) (y : Site M) (i : Axis) (n : ℕ) : Site (fine l M) :=
  start l y + n • Prediction.d (fine l M) i

lemma along_zero (i : Axis) : along l y i 0 = start l y := by simp [along]

lemma along_step (i : Axis) (n : ℕ) :
    step (along l y i n) i = along l y i (n+1) := by
  rw [step,along,along,succ_nsmul,← add_assoc]
  rfl

lemma along_end (i : Axis) : along l y i l.val = start l (step y i) :=
  (aligned (l := l) y i).symm

lemma inside_val (i : Axis) {n : ℕ} (g : n < l.val) :
    (along l y i n i).val = l.val * (y i).val + n := by
  have lt : l.val * (y i).val + n < (fine l M i).val := by
    have e := Nat.mul_le_mul_left l.val (ZMod.val_lt (y i))
    rw [Nat.mul_succ] at e
    exact (Nat.add_lt_add_left g _).trans_le e
  simp only [along,Pi.add_apply,Pi.smul_apply,start,Prediction.d,Pi.single_eq_same]
  rw [nsmul_eq_mul,mul_one,← Nat.cast_add]
  exact ZMod.val_natCast_of_lt lt

lemma crossing_iff (i : Axis) {n : ℕ} (g : n < l.val) :
    crossing l M (along l y i n,i) ↔ n+1 = l.val := by
  change (along l y i n i).val % l.val + 1 = l.val ↔ _
  rw [inside_val y i g,Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt g]

lemma inside_parent (i : Axis) {n : ℕ} (g : n < l.val) :
    parent l M (along l y i n) = y := by
  induction n with
  | zero => rw [along_zero,parent_start]
  | succ n ih =>
    rw [← along_step,parent_crossing,if_neg ((crossing_iff y i (by omega : n < l.val)).not.mpr
      (by omega)),ih (by omega)]
end
end YMCS.Torus.WilsonFree.Layers
