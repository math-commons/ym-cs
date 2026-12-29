import AxialEdge
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold

variable {m : ℕ} [NeZero m]

def tent (K : ℕ) (a : ZMod m) : ℕ := min K (min a.val (m-a.val))

lemma adjacent (a : ZMod m) (K : ℕ) (w : 2 ≤ m) :
    tent K (a+1) ≤ tent K a + 1 ∧ tent K a ≤ tent K (a+1)+1 := by
  have p := ZMod.val_lt a
  have j := ZMod.val_one'' (show m ≠ 1 by omega)
  unfold tent
  rcases lt_or_ge (a.val + (1:ZMod m).val) m with h|h
  · rw [ZMod.val_add_of_lt h]; omega
  · rw [ZMod.val_add_of_le h]; omega

omit [NeZero m] in
lemma up (a : ZMod m) (h : a.val < K) (w : 2*K ≤ m) :
    tent K a = a.val ∧ tent K (a+1) = a.val+1 := by
  have j := ZMod.val_one'' (show m ≠ 1 by omega)
  unfold tent
  rw [ZMod.val_add_of_lt (show a.val + (1:ZMod m).val < m by omega)]
  omega

def atSite (x : Site M) (K : ℕ) (y : Site M) : Count := fun i => tent K (y i - x i)
def inside (x : Site M) (K : ℕ) (y : Site M) := ∀ i, (y i - x i).val < K

lemma clipped (x y : Site M) (K : ℕ) (i : Axis) : atSite x K y i ≤ K := min_le_left _ _

lemma reach (x y : Site M) (K : ℕ) (i : Axis) (w : Wide M) :
    atSite x K (step y i) = atSite x K y ∨
    atSite x K (step y i) = plus (atSite x K y) i ∨
    atSite x K y = plus (atSite x K (step y i)) i := by
  have d : step y i i - x i = y i - x i + 1 := by simp [step,add_sub_right_comm]
  have a := adjacent (y i - x i) K (w i)
  have t : tent K (y i - x i + 1) = tent K (y i - x i) ∨
      tent K (y i - x i + 1) = tent K (y i - x i)+1 ∨
      tent K (y i - x i) = tent K (y i - x i+1)+1 := by omega
  rcases t with j|j|j
  · left
    funext b
    by_cases m : i = b
    · subst b; simp [atSite,d,j]
    · simp [atSite,step_other _ m]
  · right; left
    funext b
    by_cases m : i = b
    · subst b; simp [atSite,d,j,plus]
    · simp [atSite,step_other _ m,plus,Pi.single_eq_of_ne (Ne.symm m)]
  · right; right
    funext b
    by_cases m : i = b
    · subst b; simp only [atSite,d,plus,Pi.add_apply,Pi.single_eq_same]; exact j
    · simp [atSite,step_other _ m,plus,Pi.single_eq_of_ne (Ne.symm m)]
end Fold

end
end YMCS.Torus.Vacuum.Forest
