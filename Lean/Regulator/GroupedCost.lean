import StationarySubstitution
import BlockGrouping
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

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

def groupedCost (l : ℕ+) (r K : ℝ) := 3*((l.val:ℝ)^3+1) * (Real.exp (r*3) * K)

structure JointBound (hr : 0 ≤ r) (K b β τ : ℝ) (A : Field (fine l M) → ℝ)
    (F : Entries l M → Series (Letter l M)) : Prop where
  nn : 0 ≤ K
  value : Models F b β τ A
  point : ∀ i, cost (w (marks l M) (add_nonneg hr hr) {placeAt l M i}) (F i) ≤ K

variable {F : Entries l M → Series (Letter l M)}
  (f : JointBound hr K b β τ A F)
  (c : ScoreRows.Chart B hr σ (b/4) t X)
  (s₁ : 0 < σ) (s₂ : σ ≤ 1) (p : 0 < t) (a : t ≤ 1/2)
include f c s₁ s₂ p a
theorem grouped_cost : pays hr (groupedCost l r K) (block F X σ t) := by
  intro x
  rw [same_cost hr l,block]
  refine (sumCost _ _ _).trans (le_trans (sum_le_sum
    (g := fun _ => Real.exp (r*3)*K) ?_) ?_)
  · intro i hi
    rw [← (mem_filter.mp hi).2]
    have e := AbsoluteComposition.move (rawMark l M) hr (marks l M) (add_nonneg hr hr)
      {placeAt l M i} id (F i) (transmit X σ t)
      (fun _ _ => mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr) dist_nonneg)
      (transmit_price c s₁ s₂ p a)
    rw [Set.image_id] at e
    refine (ImplicitRows.shift _ _ _ (placeAt l M i) _).trans ?_
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (near_site i) hr))
      (e.trans (f.point i)) (SpatialCost.nonneg _ _) (Real.exp_pos _).le
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (count_site l x)
      (mul_nonneg (Real.exp_pos _).le f.nn)

theorem transport_action (o : 0 < σ*(b/4)*t) :
    Paid hr (groupedCost l r K) (σ*(b/4)*t) (β/l.val) (extended c o).output := by
  refine ⟨_,grouped_cost f c s₁ s₂ p a,fun v hv => ?_⟩
  rw [block_eval _ _ hv]
  exact read_out c s₁ s₂ p a hv o f.value

end
end YMCS.Torus.Vacuum.Slice.Continuation
