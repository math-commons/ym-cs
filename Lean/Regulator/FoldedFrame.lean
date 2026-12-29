import FoldedCube
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold

def room (M : Shape) (K : ℕ) := ∀ i, 2*K ≤ (M i).val

def atCube (U : Field M) (x : Site M) (K : ℕ) : Frames M :=
  fun y => frame U x (atSite x K y)

lemma rises {x y : Site M} (i : Axis) (a : inside x K y) (w : room M K) :
    atSite x K (step y i) = plus (atSite x K y) i := by
  funext j
  by_cases b : i = j
  · subst j
    have d : step y i i - x i = y i - x i + 1 := by simp [step,add_sub_right_comm]
    have h := up _ (a i) (w i)
    simp only [atSite,d,plus,Pi.add_apply,Pi.single_eq_same,h.1,h.2]
  · simp [atSite,step_other _ b,plus,Pi.single_eq_of_ne (Ne.symm b)]

lemma recovered {x y : Site M} (a : inside x K y) (w : room M K) :
    pos x (atSite x K y) = y := by
  funext i
  have h := (up _ (a i) (w i)).1
  simp only [pos,Pi.add_apply,atSite,h,ZMod.natCast_zmod_val,add_sub_cancel]

lemma moved (g : Frames M) (U : Field M) (y : Site M) (i : Axis) :
    op.d (rotate g U (y,i)) 1 = op.d (g y * U (y,i)) (g (step y i)) := by
  rw [← op.right (g (step y i)) (rotate g U (y,i)) 1]
  simp [rotate,mul_assoc]

theorem patch {x y : Site M} (i : Axis) (a : inside x K y) (w : room M K)
    (e : 0 ≤ ε) (u : near U x (3*K+2) ε) :
    op.d (rotate (atCube U x K) U (y,i)) 1 ≤ (3*K:ℕ)*ε := by
  have h := edge i (clipped x y K) e u
  rw [recovered a w] at h
  rw [moved]
  unfold atCube
  rw [rises i a w]
  exact h

theorem global {x : Site M} (a : 0 < r) (m : Small r U) (w : Wide M)
    (e : 0 ≤ ε) (u : near U x (3*K+2) ε) :
    Small (2*r+(3*K:ℕ)*ε) (rotate (atCube U x K) U) := by
  rintro ⟨y,i⟩
  rw [moved]
  refine (op.triangle _ (atCube U x K y) _).trans_lt ?_
  rw [show 2*r+(3*K:ℕ)*ε = r + (r+(3*K:ℕ)*ε) by ring]
  refine add_lt_add ?_ ?_
  · simpa using (op.left (atCube U x K y) (U (y,i)) 1).trans_lt (m (y,i))
  unfold atCube
  rcases reach x y K i w with j|j|j
  · rw [j,op.zero]; positivity
  · rw [j]; exact frame_increment i (clipped _ _ _) e u m
  · rw [j,deq,dist_comm,← deq]; exact frame_increment i (clipped _ _ _) e u m
end Fold

end
end YMCS.Torus.Vacuum.Forest
