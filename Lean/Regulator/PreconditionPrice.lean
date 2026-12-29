import InverseEntries

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)


open Real
lemma inverse_price (e : r ≤ α) (a : Moment (anchor l M) (inverse W) α D)
    (i : Slot l M) :
    (∑ j, exp (r * dist (loc i) (loc j)) * |basis W i j|) ≤ 3*D := by
  rw [Fintype.sum_prod_type,sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => D) ?_) (by simp [Axis])
  intro c _
  refine le_trans (sum_le_sum fun j _ => ?_) (signed_test W a i c)
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right e dist_nonneg)) (abs_nonneg _)

variable {Y : Type} (q : Y → Scaled l M)

def combine (G : Slot l M → Series Y) (i : Slot l M) : Series Y :=
  ∑ j, basis W i j • G j

lemma price {C : ℝ} (e : r ≤ α) (a : Moment (anchor l M) (inverse W) α D)
    (c : 0 ≤ C) {G : Slot l M → Series Y} (u : Rows loc q hr C G) :
    Rows loc q hr (3*D*C) (combine W G) := by
  intro i
  refine le_trans (sumCost _ _ _) (le_trans ?_ (mul_le_mul_of_nonneg_right
    (inverse_price W e a i) c))
  rw [sum_mul]
  refine sum_le_sum (fun j _ => ?_)
  rw [scaleCost,mul_comm _ |basis W i j|,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((ImplicitRows.shift q hr _ _ _).trans
    (mul_le_mul_of_nonneg_left (u j) (exp_pos _).le)) (abs_nonneg _)

lemma combine_real (G : Slot l M → Series Y) (u : Value (Y →₀ ℕ)) (v : Space2 l M)
    (b : ∀ j, evaluate u (G j) = (v j.1 j.2 : ℂ)) (i : Slot l M) :
    evaluate u (combine W G i) = (inverse W v i.1 i.2 : ℂ) := by
  simp only [combine,map_sum,map_smul,b,Complex.real_smul,apply_inverse,Complex.ofReal_sum,
    Complex.ofReal_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
