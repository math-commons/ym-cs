import FlatControl
open Matrix Filter Finset
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold

abbrev Count := Axis → ℕ

def axis (i : Axis) (k : ℕ) : List Dir := List.replicate k (i,false)
def row (n : Count) := axis 0 (n 0) ++ (axis 1 (n 1) ++ axis 2 (n 2))
def plus (n : Count) (i : Axis) := n + Pi.single i 1

lemma split (n : Count) (i : Axis) :
    ∃ p q : List Dir, row n = p ++ q ∧ row (plus n i) = p ++ (i,false) :: q := by
  fin_cases i
  · refine ⟨[],row n,by simp,?_⟩
    simp [row,axis,plus,List.replicate_succ]
  · refine ⟨axis 0 (n 0),axis 1 (n 1) ++ axis 2 (n 2),rfl,?_⟩
    simp [row,axis,plus,List.replicate_succ]
  · refine ⟨axis 0 (n 0) ++ axis 1 (n 1),axis 2 (n 2),by simp [row],?_⟩
    simp [row,axis,plus,List.replicate_succ]

lemma length {n : Count} (k : ∀ j, n j ≤ K) : (row n).length ≤ 3*K := by
  simp [row,axis]
  have := k 0
  have := k 1
  have := k 2
  omega

lemma end_axis (i : Axis) (k : ℕ) :
    ((axis i k).map (links U).shift).sum = k • (Pi.single i (1:ZMod (M i).val) : Site M) := by
  simp [axis,links]

lemma end_row (U : Field M) (x : Site M) (n : Count) :
    (links U).endAt x (row n) = x + (fun i => (n i : ZMod (M i).val)) := by
  simp only [Links.endAt,row,List.map_append,List.sum_append,end_axis]
  congr 1
  funext i
  fin_cases i <;> simp <;> rfl
end Fold

end
end YMCS.Torus.Vacuum.Forest
