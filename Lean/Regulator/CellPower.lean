import CornerDistance
import OrbitLaws

namespace YMCS.Ward.Path
open Torus Torus.Prediction
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

open Finset Torus.Cells Torus.Schur.Estimate
variable (l : ℕ+) {M : Shape}

open Real
theorem cube (y : Site M) :
    #(univ.filter (fun x => parent l M x = y)) ≤ l.val^3 := by
  have h : #(univ (α := Residue l)) = l.val ^ 3 := by simp [Residue,Axis]
  rw [← h]
  apply card_le_card_of_injOn (residue l M) (fun _ _ => mem_univ _)
  intro a ha b hb he
  exact cell_inj l M (Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))

theorem cancel_cube : (l.val:ℝ)^3 * ratio l ^ 4 = ratio l := by
  rw [ratio]
  have h : (l.val:ℝ) ≠ 0 := by positivity
  field_simp

variable {J : Type*} (p : J → Point M 1) {μ : ℝ} (hm : 0 ≤ μ)

theorem compare (y : Site M) (G : Series J) :
    cost (w p hm {locate y}) G =
    cost (w (corner l ∘ p) hm {corner l (locate y)}) G := by
  rw [cost,cost]
  apply tsum_congr
  intro m
  have e := (isometry l M).diam_image ({locate y} ∪ p '' (m.support : Set J))
  rw [Set.image_union,Set.image_singleton,Set.image_image] at e
  simp only [w,Function.comp_def,e]

theorem shiftCost (x : Site (fine l M)) (G : Series J) :
    cost (w p hm {locate (parent l M x)}) G ≤ exp (μ*3) *
      cost (w (corner l ∘ p) hm {resize (ratio l) (locate x)}) G := by
  rw [compare l]
  refine (moveCost _ _ _ (resize (ratio l) (locate x)) _).trans ?_
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (distance_corner _ _) hm)) (nonneg _ _)

lemma countSide (j : Axis) : 1 ≤ (↑(fine l M j).val : ℝ) * ratio l := by
  change 1 ≤ (↑(l.val*(M j).val):ℝ) * (l.val:ℝ)⁻¹
  rw [Nat.cast_mul,mul_comm (l.val : ℝ),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  exact_mod_cast (M j).property

end
end YMCS.Ward.Path
