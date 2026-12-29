import LetterBound

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

lemma bound_pos (x : Free l M) (a : RootIndex l M × Key l M J) :
    0 ≤ boundAt s q G x a :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (weightLoss_pos s).le
    (mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _)))

lemma batch (b : Anchors s q C G) (x : Free l M) (U : Finset (Key l M J)) :
    ∑ a ∈ univ ×ˢ U, boundAt s q G x a ≤ supportPrice s C := by
  rw [sum_product,supportPrice]
  have p := weightLoss_pos s
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (homes s x.val.1)
    (mul_nonneg p.le (le_max_of_le_left zero_le_one)))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  simp only [boundAt,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ p.le
  exact ((SpatialCost.converges (toll s q i) (G i)).sum_le_tsum U
    (fun _ _ => mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _))).trans
    ((b.price i).trans (le_max_right _ _))

/-- The external alphabet may grow with the history. The original
high-field tuning is unchanged. -/
theorem joint_row [LinearOrder (Free l M)] (b : Anchors s q C G) (a : Tuning s C P) :
    YMCS.CountableRows.Row (input s q G) P := by
  exact letter_row (input s q G) P Subtype.val Subtype.val_injective (boundAt s q G)
    (bound_pos s q G) (fun x T => (batch s q G b x T).trans a.price)
    (fun x y h => best s q G y x h a.radius)

end
end YMCS.Torus.Vacuum.Slice.TwoFields
