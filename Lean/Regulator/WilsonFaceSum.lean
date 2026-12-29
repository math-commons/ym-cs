import TileIntegral
import FacePrice
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Comparison
lemma db (g : SU) : 0 ≤ defect g := by unfold defect; linarith only [trace_le g]

lemma at_one : defect 1 = 0 := by
  simp [defect]

lemma exchanged (U : Field M) (x : Site M) (i j : Axis) :
    defect (face U x i j) = defect (face U x j i) := by
  have a : face U x i j = (face U x j i)⁻¹ := by
    simp [face,_root_.mul_inv_rev,mul_assoc]
  rw [a,inverse_charge]

lemma diagonal (U : Field M) (x : Site M) (i : Axis) :
    defect (face U x i i) = 0 := by simp [face,mul_assoc,at_one]

lemma three (g : Axis → ℝ) : (∑ i, g i) = g 0 + g 1 + g 2 := Fin.sum_univ_three g

lemma twice (U : Field M) (x : Site M) :
    (∑ i, ∑ j, defect (face U x i j)) =
      2 * ∑ i : Axis, defect (face U x (i+1) (i+2)) := by
  simp only [three,diagonal,show (0:Axis)+1 = 1 by decide,show (0:Axis)+2 = 2 by decide,
    show (1:Axis)+1 = 2 by decide,show (1:Axis)+2 = 0 by decide,
    show (2:Axis)+1 = 0 by decide,show (2:Axis)+2 = 1 by decide]
  rw [exchanged U x 1 0,exchanged U x 2 1,exchanged U x 2 0]
  ring

def allFaces (U : Field M) (x : Site M × Axis × Axis) :=
  defect (face U x.1 x.2.1 x.2.2)

theorem total (U : Field M) :
    (∑ x : Tile M, allFaces U (Tile.loc x)) ≤ 2 * energy U := by
  have e : (∑ x ∈ univ.image (Tile.loc (M := M)), allFaces U x) =
      ∑ x : Tile M, allFaces U (Tile.loc x) := sum_image Tile.inject.injOn
  rw [← e]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => db _)) (le_of_eq ?_)
  simp only [Fintype.sum_prod_type,allFaces,twice,← mul_sum]
  rfl

end
end YMCS.Torus.Vacuum.Forest
