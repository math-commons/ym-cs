import TailDerivative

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

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {U : Joint l M} {a : ℝ}


def reduced (U : Joint l M) (x : Site M) := dilate (1/4) (U x)

theorem reduced_read (U : Joint l M) (u : Letter l M → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    (∑ x, evaluate (unitPoint u hu) (reduced U x)) =
      SeriesGradient.total U ((1/4:ℝ) • u) := by
  have p : (0:ℝ) ≤ 1/4 := by norm_num
  have t : (1:ℝ)/4 ≤ 1 := by norm_num
  have b := Degrees.inside u hu (x := 1/4) (by norm_num)
  refine sum_congr rfl fun x _ => ?_
  rw [reduced,dilate_read p t,on_ray u _ _ b,eval_eq _ _ b]

theorem extra_read (a : ℝ) (U : Joint l M) (u : Letter l M → ℝ)
    (hu : ∀ i, |u i| ≤ 1) (i : Slot l M) :
    evaluate (unitPoint u hu) (extra W a U i) =
      a • ∑ j, basis W i j • fderiv ℝ (SeriesGradient.total U) ((1/4:ℝ) • u)
        (Pi.single (Sum.inl j) 1) := by
  simp only [extra,combine,dot,map_smul,map_sum,marked_read _ _ _ hu]

lemma reduced_price (c : jointPays (add_nonneg hr hr) K U) : jointPays hr K (reduced U) := by
  intro x
  have e := dilate_cost (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (w (marks l M) hr {Slice.corner l M x}) (U x) 0
  rw [Degrees.whole,pow_zero,one_mul] at e
  refine e.trans (le_trans ?_ (c x))
  rw [cost,cost]
  refine (SpatialCost.converges _ _).tsum_le_tsum ?_ (SpatialCost.converges _ _)
  intro m
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hr) Metric.diam_nonneg)) (norm_nonneg _)

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
