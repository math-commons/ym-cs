import FoldChanges
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold

def inner (x : Site M) (j : ℕ) (y : Site M) :=
  ∀ i, (y i-x i).val < j ∨ (M i).val - (y i-x i).val ≤ j

variable {m : ℕ} [NeZero m] {x y : Site M} {i : Axis}

lemma true_count {a : ZMod m} (h : 4*K+2 ≤ m) (w : R ≤ K)
    (q : a.val ≤ R ∨ m-a.val ≤ R) :
    front K a.val ≤ R ∧ back K m a.val ≤ R ∧
    (front K a.val : ZMod m) - (back K m a.val : ZMod m) = a := by
  have t := ZMod.val_lt a
  unfold back front
  refine ⟨by omega,by omega,?_⟩
  rcases q with z|z
  · rw [min_eq_left (show a.val ≤ 2*K - a.val by omega),
      Nat.sub_eq_zero_of_le (show 2*K ≤ m-a.val by omega),_root_.min_zero,Nat.cast_zero,
      sub_zero,ZMod.natCast_zmod_val]
  · rw [min_eq_left (show m-a.val ≤ 2*K-(m-a.val) by omega),
      Nat.sub_eq_zero_of_le (show 2*K ≤ a.val by omega),_root_.min_zero,Nat.cast_zero,
      Nat.cast_sub t.le,ZMod.natCast_self,ZMod.natCast_zmod_val]
    abel

def spot (x : Site M) (R : ℕ) (y : Site M) :=
  ∀ i, (y i-x i).val ≤ R ∨ (M i).val - (y i-x i).val ≤ R

theorem adjacent_spots (q : inner x R y) (w : roomier M K) (i : Axis) :
    spot x R y ∧ spot x R (step y i) := by
  constructor
  · intro j
    specialize q j
    omega
  · intro j
    specialize q j
    by_cases t : i = j
    · subst j
      rw [coord]
      have := cycle (y i-x i) (w i)
      omega
    · rw [step_other _ t]
      omega

lemma site_read (a : roomier M K) (w : R ≤ K) (q : spot x R y) :
    bounded R (dirs x K y) ∧ finish x (dirs x K y) = y := by
  have e (i) := true_count (a := y i - x i) (a i) w (q i)
  refine ⟨⟨fun i => (e i).1,fun i => (e i).2.1⟩,?_⟩
  funext i
  simp only [finish,dirs,Pi.sub_apply,Pi.add_apply,add_sub_assoc,(e i).2.2]
  abel

lemma aligned (a : roomier M K) (w : R ≤ K) (q : inner x R y) (i : Axis) :
    dirs x K (step y i) = more (dirs x K y) i false ∨
      dirs x K y = more (dirs x K (step y i)) i true := by
  have h := a i
  have v := ZMod.val_lt (y i-x i)
  have e := cycle (y i-x i) (a i)
  rcases q i with j|j
  · left; apply rise <;> dsimp only [back,front] <;> omega
  · right; apply fall <;> dsimp only [back,front] <;> omega
end Fold

end
end YMCS.Torus.Vacuum.Forest
