import StraightCell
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

lemma short_sign (i : Axis) {n : ℕ} (h : n+1 < l.val) :
    seam (along l y i n) i = 1 := by
  have e := Nat.mul_le_mul_left l.val (ZMod.val_lt (y i))
  rw [Nat.mul_succ] at e
  rw [seam,inside_val y i (by omega : n < l.val),add_assoc,if_neg]
  exact ((Nat.add_lt_add_left h _).trans_le e).ne

lemma last_sign (i : Axis) {n : ℕ} (h : n+1 = l.val) :
    seam (along l y i n) i = seam y i := by
  rw [seam,seam,inside_val y i (by omega : n < l.val),add_assoc,h,← Nat.mul_succ]
  change (if l.val * _ = l.val * (M i).val then _ else _) = _
  simp only [Nat.mul_right_inj (show l.val ≠ 0 from l.property.ne')]

lemma short_link (i : Axis) {n : ℕ} (h : n+1 < l.val) :
    spread l V (along l y i n,i) = 1 := by
  rw [spread,if_neg]
  exact (crossing_iff y i (by omega : n < l.val)).not.mpr h.ne

lemma last_link (i : Axis) {n : ℕ} (h : n+1 = l.val) :
    spread l V (along l y i n,i) = V (y,i) := by
  have w : n < l.val := by omega
  rw [spread,if_pos ((crossing_iff y i w).mpr h),down,inside_parent y i w]

lemma at_flight (i : Axis) {n : ℕ} (h : n+1 < l.val) (b : State (fine l M)) :
    flight (spread l V) i (along l a.1 i n,a.2) b =
      if (along l a.1 i (n+1),a.2) = b then 1 else 0 := by
  obtain ⟨x,c,s⟩ := b
  obtain ⟨y,d,t⟩ := a
  simp only [flight,of_apply,shift,short_link y V i h,short_sign y i h,one_mul,
    along_step,show (1:SU).val = 1 from rfl,one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all
end
end YMCS.Torus.WilsonFree.Layers
