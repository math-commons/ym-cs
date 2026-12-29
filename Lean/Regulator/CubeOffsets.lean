import NestedFrame
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold

def hop (a : Dir) (i : Axis) : ℤ := if i = a.1 then (if a.2 then -1 else 1) else 0

def lift (w : List Dir) (i : Axis) := (w.map (fun a => hop a i)).sum

theorem bounded_lift (w : List Dir) (i : Axis) : |lift w i| ≤ (w.length:ℤ) := by
  induction w with
  | nil => simp [lift]
  | cons a w ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,show lift (a::w) i =
      hop a i + lift w i by simp [lift]]
    have t : |hop a i| ≤ 1 := by unfold hop; split_ifs <;> norm_num
    linarith only [abs_add_le (hop a i) (lift w i),ih,t]

abbrev Code (m : ℕ) := Axis → Fin (2*m+1)
def delta (M : Shape) (z : Code K) : Site M := fun i =>
  ((z i).val : ZMod (M i).val) - ↑K

lemma coe_hop (U : Field M) (i : Axis) (a : Dir) :
    ((hop a i:ℤ) : ZMod (M i).val) = (links U).shift a i := by
  rcases a with ⟨j,b⟩
  by_cases e : i = j
  · subst j; cases b <;> simp [hop,links]
  · cases b <;> simp [hop,links,e]

theorem reach_code (U : Field M) (x : Site M) {w : List Dir} (a : w.length < K) :
    ∃ z : Code K, (links U).endAt x w = x + delta M z := by
  have b (i : Axis) := abs_le.mp (bounded_lift w i)
  let z : Code K := fun i => ⟨(lift w i + K).toNat, by have := b i; omega⟩
  refine ⟨z,?_⟩
  rw [Links.endAt]
  congr 1
  funext i
  have e : ((z i).val:ℤ) - ↑K = lift w i := by
    have := b i
    simp only [z]
    omega
  have p := congrArg (fun a : ℤ => (a:ZMod (M i).val)) e
  simp only [Int.cast_sub,Int.cast_natCast] at p
  rw [delta,p]
  suffices ∀ v : List Dir, (v.map (links U).shift).sum i =
      (lift v i : ZMod (M i).val) from this w
  intro v
  induction v with
  | nil => simp [lift]
  | cons a v ih =>
    rw [List.map_cons,List.sum_cons,Pi.add_apply,ih,show lift (a::v) i = hop a i + lift v i
      by simp [lift],Int.cast_add,coe_hop]
end Fold

end
end YMCS.Torus.Vacuum.Forest
