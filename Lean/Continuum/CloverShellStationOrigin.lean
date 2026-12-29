import CloverShellStationChord
/-! The constant term of the actual stationary map vanishes. The localized row cost therefore bounds its full value. -/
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


lemma origin_read (c : ScoreRows.Chart B hr σ b t X) (pos : 0 < σ*b)
    (h : ∀ j, |(0:AngleSlot M → ℝ) j| ≤ 1) (i : Slot l M) :
    evaluate (unitPoint 0 h) (X i) = 0 := by
  have y := (c.agrees.self_of_nhds h).2 i
  rw [recenter,map_smul,smul_zero,raw_vanish,Complex.real_smul] at y
  exact (mul_eq_zero.mp y).resolve_left (Complex.ofReal_ne_zero.mpr pos.ne')

lemma localized_out (c : ScoreRows.Chart B hr σ b t X) (pos : 0 < σ*b)
    (u : AngleSlot M → ℝ) (h : ∀ j, |u j| ≤ 1) (k : 0 ≤ K) (i : Slot l M)
    (p : ∀ j, |u j| ≤ K * exp (r*dist (rawMark l M j) (loc i))) :
    |out X u i| ≤ K * (1/2) := by
  have h₀ : ∀ j, |(0:AngleSlot M → ℝ) j| ≤ 1 := by simp
  have f := Forest.priced_evaluation u h h₀ hr k p (X i)
  rw [origin_read c pos h₀ i,sub_zero] at f
  rw [out_eq u h]
  have a : evaluate (unitPoint u h) (X i) = ((ScoreRows.value X u h i):ℂ) := c.real _ _ _
  rw [a,Complex.norm_real,Real.norm_eq_abs] at f
  exact f.trans (mul_le_mul_of_nonneg_left (c.rows i) k)

end
end YMCS.Torus.Vacuum.Slice.Continuation

