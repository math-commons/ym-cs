import WalkEdge
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold

variable {m : ℕ} [NeZero m]

def front (K k : ℕ) := min k (2*K-k)
def back (K m k : ℕ) := front K (m-k)

def dirs (x : Site M) (K : ℕ) (y : Site M) : Pair :=
  (fun i => front K (y i - x i).val, fun i => back K (M i).val (y i - x i).val)

theorem bound (x y : Site M) (K : ℕ) : bounded K (dirs x K y) := by
  constructor <;> intro i <;> simp only [dirs,back,front] <;> omega

def roomier (M : Shape) (K : ℕ) := ∀ i, 4*K+2 ≤ (M i).val

lemma cycle (a : ZMod m) (w : 4*K+2 ≤ m) :
    (a+1).val = a.val + 1 ∨ (a+1).val = 0 ∧ a.val+1 = m := by
  have p := ZMod.val_lt a
  have j := ZMod.val_one'' (show m ≠ 1 by omega)
  rcases lt_or_ge (a.val + (1:ZMod m).val) m with h|h
  · rw [ZMod.val_add_of_lt h]; omega
  · rw [ZMod.val_add_of_le h]; omega

def changes (K m a b : ℕ) :=
    (front K b = front K a ∧ back K m b = back K m a) ∨
    (front K b = front K a+1 ∧ back K m b = back K m a) ∨
    (front K a = front K b+1 ∧ back K m b = back K m a) ∨
    (front K b = front K a ∧ back K m b = back K m a+1) ∨
    (front K b = front K a ∧ back K m a = back K m b+1)

lemma change (a : ZMod m) (w : 4*K+2 ≤ m) :
    changes K m a.val (a+1).val := by
  have v := ZMod.val_lt a
  have h := cycle a w
  unfold changes back front
  rcases h with h|⟨h,d⟩
  · by_cases u : a.val < 2*K
    · have b : 2*K ≤ m - (a+1).val := by omega
      have c : 2*K ≤ m - a.val := by omega
      simp only [Nat.sub_eq_zero_of_le b,Nat.sub_eq_zero_of_le c,_root_.min_zero,and_true]
      omega
    · have c : 2*K ≤ a.val := by omega
      have b : 2*K ≤ (a+1).val := by omega
      simp only [Nat.sub_eq_zero_of_le b,Nat.sub_eq_zero_of_le c,_root_.min_zero,true_and]
      omega
  · omega

lemma coord (x y : Site M) (i : Axis) : step y i i - x i = y i - x i + 1 := by
  simp [step,add_sub_right_comm]
end Fold

end
end YMCS.Torus.Vacuum.Forest
