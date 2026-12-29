import FoldedFrame
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold

abbrev Pair := Count × Count
def word (n : Pair) := row n.1 ++ (row n.2).map (fun d => (d.1,true))
def more (n : Pair) (i : Axis) (b : Bool) : Pair :=
  if b then (n.1,plus n.2 i) else (plus n.1 i,n.2)
def bounded (K : ℕ) (n : Pair) := (∀ j, n.1 j ≤ K) ∧ (∀ j, n.2 j ≤ K)

lemma word_split (n : Pair) (i : Axis) (b : Bool) :
    ∃ p q : List Dir, word n = p ++ q ∧ word (more n i b) = p ++ (i,b) :: q := by
  cases b
  · obtain ⟨p,q,h,z⟩ := split n.1 i
    refine ⟨p,q ++ (row n.2).map (fun d => (d.1,true)),?_⟩
    simp [word,more,h,z]
  · obtain ⟨p,q,h,z⟩ := split n.2 i
    refine ⟨row n.1 ++ p.map (fun d => (d.1,true)),q.map (fun d => (d.1,true)),?_⟩
    simp [word,more,h,z]

lemma word_length {n : Pair} (h : bounded K n) : (word n).length ≤ 6*K := by
  rw [word,List.length_append,List.length_map]
  have := length h.1
  have := length h.2
  omega

def finish (x : Site M) (n : Pair) :=
  x + (fun i => (n.1 i : ZMod (M i).val)) - (fun i => (n.2 i : ZMod (M i).val))

lemma word_end (U : Field M) (x : Site M) (n : Pair) :
    (links U).endAt x (word n) = finish x n := by
  have e (m : Count) : ((row m).map (links U).shift).sum = (fun i => (m i : ZMod (M i).val)) :=
    add_left_cancel (end_row U x m)
  have s (m : Count) : (((row m).map (fun d => (d.1,true))).map (links U).shift).sum =
      - ((row m).map (links U).shift).sum := by
    simp [row,axis,links,List.map_replicate]
    abel
  rw [Links.endAt,word,List.map_append,List.sum_append,s,e,e,finish,sub_eq_add_neg,add_assoc]
end Fold

end
end YMCS.Torus.Vacuum.Forest
