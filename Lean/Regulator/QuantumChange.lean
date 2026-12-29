import ClassicalCubic

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

variable {m H : ℝ} (s : Scale l m H) {U : Field (fine l M)} {V : Field M}
    {τ : ℝ} (W : Form (bare l M τ energy V U))

variable {z : ℝ} (u : Slot l M → ℝ) (h : ∀ j, |u j| ≤ 1)


section
variable {J I : Type*} [Fintype I]
theorem change_log (D : I → YMCS.AbsoluteComposition.Series J)
    (v : J → ℝ) (hv : ∀ j, |v j| ≤ 1) :
    Complex.exp (∑ i, evaluate (unitPoint v hv) (fromDegree 1 (D i))) =
      Complex.exp (∑ i, evaluate (unitPoint v hv) (D i)) /
        Complex.exp (∑ i, evaluate (unitPoint 0 (by simp)) (D i)) := by
  simp only [subtract_one v hv,sum_sub_distrib,Complex.exp_sub]
end

lemma shifted_zero {F : Space2 l M → ℝ} (B : Form F) (y : ℝ) :
    shifted B U y 0 = U := by
  rw [shifted,wave_zero,offset_zero,show (0 : Space2 l M).ofLp = 0 from rfl,still]

include h

theorem det_change {k : ℤ} {D : Site (fine l M) → HighSeries l M} (b : Relative W s U k z D) :
    Complex.exp (∑ i, evaluate (unitPoint u h) (fromDegree 1 (D i))) =
      determinant k (shifted W U (s.σ*z) u) / determinant k U := by
  obtain ⟨p,_,e⟩ := b.exact_value 0 (by simp)
  rw [shifted_zero,div_self p] at e
  rw [change_log,e,div_one]
  exact (b.exact_value u h).2.2

theorem jac_change (b : Controls m H W) (p : 0 ≤ z) (k : z ≤ allowed s) :
    Complex.exp (∑ i, evaluate (unitPoint u h) (fromDegree 1 (jacSeries W s z i))) =
      ↑(haarSin (offset W (s.σ*z) (wave u))) := by
  have f := (full_jacobian W s b (first_range W) p k).2
  rw [change_log,f,f,wave_zero,offset_zero]
  have t : haarSin (0 : Space2 l M) = 1 := by simp [haarSin]
  rw [t,Complex.ofReal_one,div_one]


end
end YMCS.Torus.Vacuum.Slice
