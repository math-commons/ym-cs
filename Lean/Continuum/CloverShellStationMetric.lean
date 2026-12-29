import CloverShellStationOrigin
/-! The row weight anchored on a fine link can be used with a gauge rooted at its coarse parent. -/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}


open scoped Matrix.Norms.L2Operator
open Forest (separation)
open Real
variable {V : Field M} {C₀ K S F P : ℝ}


lemma localized_dist (i : Slot l M) (j : AngleSlot M) :
    separation j.1.1 (parent l M i.1.val.1) ≤ dist (rawMark l M j) (loc i) + 3 := by
  let x := i.1.val.1
  let p := parent l M x
  have e := (ScoreRows.Propagation.iso l M).dist_eq (locate j.1.1) (locate p)
  rw [separation,← e]
  refine (dist_triangle _ (scaledSite l x) _).trans (add_le_add le_rfl ?_)
  rw [dist_comm]
  exact ScoreRows.Propagation.pin_bound x

lemma point_ctrl (v : Small 1 V) (k : 0 ≤ K) (w : 0 < S) (p : 0 ≤ r)
    (i : Slot l M) (a : ∀ x j, op.d (V (x,j)) 1 ≤
        K * exp (r*separation x (parent l M i.1.val.1))) (j : AngleSlot M) :
    |divide S (Vacuum.coord V) j| ≤
      (S⁻¹*(2*K*exp (3*r))) * exp (r*dist (rawMark l M j) (loc i)) := by
  have h := (Forest.chart_input v j.1 j.2).trans
    (mul_le_mul_of_nonneg_left (a j.1.1 j.1.2) (by norm_num))
  change |S⁻¹ * Vacuum.coord V j.1 j.2| ≤ _
  rw [abs_mul,abs_of_pos (inv_pos.mpr w)]
  apply (mul_le_mul_of_nonneg_left h (inv_pos.mpr w).le).trans
  have y : exp (r*separation j.1.1 (parent l M i.1.val.1)) ≤
      exp (3*r) * exp (r*dist (rawMark l M j) (loc i)) := by
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (localized_dist i j) p]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left y k) (by norm_num : (0:ℝ) ≤ 2))
    (inv_pos.mpr w).le).trans (by ring_nf; exact le_rfl)

end
end YMCS.Torus.Vacuum.Slice.Continuation

