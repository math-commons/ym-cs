import AxialOrder
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold

def frame (U : Field M) (x : Site M) (n : Count) := (links U).along x (row n)
def pos (x : Site M) (n : Count) := x + (fun i => (n i : ZMod (M i).val))

theorem edge {x : Site M} {n : Count} (i : Axis) (k : ∀ j, n j ≤ K)
    (a : 0 ≤ ε) (u : near U x (3*K+2) ε) :
    op.d (frame U x n * U (pos x n,i)) (frame U x (plus n i)) ≤ (3*K:ℕ)*ε := by
  obtain ⟨p,q,b,d⟩ := split n i
  have z := length k
  rw [b,List.length_append] at z
  have m : (links U).localBound op ((links U).endAt x p) q.length ε := by
    have j := local_squares U x (3*K) u
    intro v e f g
    have s := j (p ++ v) (by rw [List.length_append]; omega) f g
    simp only [Links.endAt,List.map_append,List.sum_append,add_assoc] at s ⊢
    exact s
  have h := (links U).move op ((links U).endAt x p) (i,false) q [] m
  have w : (links U).along x (row n ++ [(i,false)]) = frame U x n * U (pos x n,i) := by
    rw [Links.join,end_row,Links.along,Links.along,mul_one]; rfl
  rw [← w,frame,b,d,List.append_assoc,Links.join,Links.join _ x p,op.left]
  rw [List.append_nil] at h
  rw [deq,dist_comm,← deq]
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show q.length ≤ 3*K by omega)) a)

theorem frame_increment {x : Site M} {n : Count} (i : Axis) (k : ∀ j, n j ≤ K)
    (a : 0 ≤ ε) (u : near U x (3*K+2) ε) (b : Small r U) :
    op.d (frame U x n) (frame U x (plus n i)) < r + (3*K:ℕ)*ε := by
  refine (op.triangle _ (frame U x n * U (pos x n,i)) _).trans_lt
    (add_lt_add_of_lt_of_le ?_ (edge i k a u))
  rw [deq,dist_comm,← deq]
  simpa using (op.left (frame U x n) (U (pos x n,i)) 1).trans_lt (b (pos x n,i))
end Fold

end
end YMCS.Torus.Vacuum.Forest
