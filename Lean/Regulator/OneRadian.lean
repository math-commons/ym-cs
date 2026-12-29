import CenterFactor
import FirstIntegral
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

open YMCS.MeanSeries YMCS.AbsoluteSeries YMCS.Evaluation YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.RootCount
open YMCS.Vertices YMCS.OutputRow
variable {m H τ t : ℝ} {U : Field (fine l M)} {V : Field M}
    (s : Scale l m H) (W : Form (Slice.bare l M τ energy V U))

theorem first_radius (h : Controls m H W) (u : Slot l M → ℝ) (a : ∀ i, |u i| ≤ 1)
    (j : Free l M) : ‖offset W (scaleHigh s) (wave u) j‖ ≤ 1 := by
  have d := length_bound W s h (first_range W) (allowed_pos s).le j
  have b := (contract (unitPoint u a) _).trans ((boundNorm _ _).trans d)
  change ‖evaluate (unitPoint u a) _‖ ≤ _ at b
  rw [length_eval,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] at b
  have e := pow_le_pow_left₀ (mul_nonneg (amp_pos s).le (allowed_pos s).le) (room s le_rfl) 2
  unfold scaleHigh
  nlinarith

theorem first_safe (h : Controls m H W) {C : ℝ} {P : Parameters}
    (z : Tuning s C P) : safe W P.t (P.δ/P.t) := by
  intro X a j
  rw [← atSource_back s P X,source_move _ _ _ P.tp]
  exact first_radius s W h _ (atSource_small s P X a z) j

theorem window_safe (h : Controls m H W) (k : ℤ) (p : 0 < t)
    (b : t < windowHigh s τ k) : safe W t (windowHigh s τ k / t) := by
  obtain ⟨P,d,e,y,_⟩ := tune s p b
  have q := first_safe s W h d
  rw [e,y] at q
  exact q

end
end YMCS.Torus.Vacuum.Comparison
