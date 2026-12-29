import StripBare
import SpinSigns
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open SpinSigns
abbrev Offset := Axis → ℤ
def e (i : Axis) : Offset := Pi.single i 1
def atOffset (x : Site M) (z : Offset) : Site M := fun i => x i + z i
def turn (x : Site M) (z : Offset) :=
  ∏ i, sign (R := ℂ) (M i).val ((x i).val + z i)

lemma at_zero (x : Site M) : atOffset x 0 = x := by funext i; simp [atOffset]

lemma at_next (x : Site M) (z : Offset) (i : Axis) :
    atOffset x (z+e i) = step (atOffset x z) i := by
  funext j
  by_cases h : j = i
  · subst j; simp [e,atOffset,step,add_assoc]
  · simp [e,atOffset,step,h]

lemma at_prev (x : Site M) (z : Offset) (i : Axis) :
    atOffset x (z-e i) = atOffset x z - Pi.single i 1 := by
  apply eq_sub_iff_add_eq.mpr
  exact (at_next x (z-e i) i).symm.trans (by rw [sub_add_cancel])

lemma simple {n a : ℕ} (p : a < n) : sign (R := ℂ) n a = 1 := by
  rw [sign,Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast p)]
  simp [χ]

lemma turn_zero (x : Site M) : turn x 0 = 1 := by
  unfold turn
  apply prod_eq_one
  intro i _
  simp only [Pi.zero_apply,add_zero]
  exact simple (ZMod.val_lt _)

lemma seam_turn (x : Site M) (i : Axis) :
    sign (R := ℂ) (M i).val ((x i).val+1) = seam x i := by
  unfold seam
  split
  next h =>
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,h,sign,Int.ediv_self (by positivity)]
    norm_num [χ]
  next h =>
    rw [← Nat.cast_succ]
    exact simple (by have := ZMod.val_lt (x i); omega)

lemma turn_next (x : Site M) (z : Offset) (i : Axis) :
    turn x (z+e i) = turn x z * seam (atOffset x z) i := by
  let a := (x i).val + z i
  have t : a % (M i).val = ((atOffset x z i).val:ℤ) := by
    rw [← ZMod.val_intCast]
    simp [a,atOffset]
  have w : sign (R := ℂ) (M i).val (a+1) =
      sign (R := ℂ) (M i).val a * seam (atOffset x z) i := by
    rw [SpinSigns.count (by positivity),t,seam_turn]
  unfold turn
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _
    (fun j => sign (R := ℂ) (M j).val ((x j).val + z j)) (mem_univ i),mul_assoc]
  refine congrArg₂ (· * ·) (prod_congr rfl fun j hj => ?_) ?_
  · simp [e,(mem_erase.mp hj).1]
  · simpa only [e,Pi.add_apply,Pi.single_eq_same,← add_assoc] using w

end Repeated

end
end YMCS.Torus.Vacuum.Forest
