import SignedInterior
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold

def center (U : Field M) (x : Site M) (K : ℕ) : Frames M :=
  fun y => walk U x (dirs x K y)

theorem nested {x y : Site M} (i : Axis) (a : inner x R y) (w : roomier M K)
    (v : R ≤ K) (e : 0 ≤ ε) (u : near U x (6*R+2) ε) :
    op.d (rotate (center U x K) U (y,i)) 1 ≤ (6*R:ℕ)*ε := by
  have t := adjacent_spots a w i
  rw [moved]
  unfold center
  rcases aligned w v a i with b|b
  · have k := site_read w v t.1
    have h := walk_edge i false k.1 e u
    rw [k.2] at h
    rw [b]
    exact h
  · have k := site_read w v t.2
    have h := walk_edge i true k.1 e u
    rw [k.2] at h
    have p : (links U).U (step y i) (i,true) = (U (y,i))⁻¹ := by simp [links,step]
    rw [p] at h
    rw [b,← op.right (U (y,i))⁻¹, mul_assoc,mul_inv_cancel,mul_one,deq,dist_comm,← deq]
    exact h

theorem wide {x : Site M} (a : 0 < r) (m : Small r U) (w : roomier M K)
    (e : 0 ≤ ε) (u : near U x (6*K+2) ε) :
    Small (2*r+(6*K:ℕ)*ε) (rotate (center U x K) U) := by
  rintro ⟨y,i⟩
  rw [moved]
  refine (op.triangle _ (center U x K y) _).trans_lt ?_
  rw [show 2*r+(6*K:ℕ)*ε = r + (r+(6*K:ℕ)*ε) by ring]
  refine add_lt_add ?_ ?_
  · simpa using (op.left (center U x K y) (U (y,i)) 1).trans_lt (m (y,i))
  unfold center
  rcases next x y i w with j|⟨b,j⟩|⟨b,j⟩
  · rw [j,op.zero]; positivity
  · rw [j]; exact walk_increment i b (bound _ _ _) e u m
  · rw [j,deq,dist_comm,← deq]; exact walk_increment i b (bound _ _ _) e u m
end Fold

end
end YMCS.Torus.Vacuum.Forest
