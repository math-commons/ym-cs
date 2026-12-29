import TwoSidedPath
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold

def walk (U : Field M) (x : Site M) (n : Pair) := (links U).along x (word n)

theorem walk_edge {x : Site M} {n : Pair} (i : Axis) (b : Bool) (k : bounded K n)
    (a : 0 ≤ ε) (u : near U x (6*K+2) ε) :
    op.d (walk U x n * (links U).U (finish x n) (i,b)) (walk U x (more n i b)) ≤ (6*K:ℕ)*ε := by
  obtain ⟨p,q,u₀,d⟩ := word_split n i b
  have z := word_length k
  rw [u₀,List.length_append] at z
  have m : (links U).localBound op ((links U).endAt x p) q.length ε := by
    have j := local_squares U x (6*K) u
    intro v e f g
    have s := j (p ++ v) (by rw [List.length_append]; omega) f g
    simp only [Links.endAt,List.map_append,List.sum_append,add_assoc] at s ⊢
    exact s
  have h := (links U).move op ((links U).endAt x p) (i,b) q [] m
  have w : (links U).along x (word n ++ [(i,b)]) = walk U x n * (links U).U (finish x n) (i,b) := by
    rw [Links.join,word_end,Links.along,Links.along,mul_one]; rfl
  rw [← w,walk,u₀,d,List.append_assoc,Links.join,Links.join _ x p,op.left]
  rw [List.append_nil] at h
  rw [deq,dist_comm,← deq]
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show q.length ≤ 6*K by omega)) a)

theorem walk_increment {x : Site M} {n : Pair} (i : Axis) (b : Bool) (k : bounded K n)
    (a : 0 ≤ ε) (u : near U x (6*K+2) ε) (z : Small r U) :
    op.d (walk U x n) (walk U x (more n i b)) < r + (6*K:ℕ)*ε := by
  refine (op.triangle _ (walk U x n * (links U).U (finish x n) (i,b)) _).trans_lt
    (add_lt_add_of_lt_of_le ?_ (walk_edge i b k a u))
  rw [deq,dist_comm,← deq]
  have h : op.d ((links U).U (finish x n) (i,b)) 1 < r := by
    cases b
    · exact z _
    · change op.d (U _)⁻¹ 1 < r
      have e (v : SU) : op.d v⁻¹ 1 = op.d v 1 := by
        rw [← op.left v v⁻¹ 1,mul_inv_cancel,mul_one,deq,dist_comm,← deq]
      rw [e]
      exact z _
  simpa using (op.left (walk U x n) ((links U).U (finish x n) (i,b)) 1).trans_lt h
end Fold

end
end YMCS.Torus.Vacuum.Forest
