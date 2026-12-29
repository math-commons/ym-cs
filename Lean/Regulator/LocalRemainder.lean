import AnalyticTail

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost MeanSeries Evaluation
variable {J : Type*}


open scoped ContDiff

variable {I : Type} [Fintype I]

/-- A fixed finite alphabet. The radius is chosen after the
function and its weight. The remainder costs at most one unit of
the small radius even in the prescribed spatial norm. -/
theorem tail_small {f : (I → ℝ) → ℂ} (a : ContDiffAt ℝ ω f 0) (z : f 0 = 0)
    (w : Weight (I →₀ ℕ)) :
    ∃ q : ℝ, 0 < q ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ q →
      ∃ T : Series I, cost w T ≤ ρ ∧
        ∀ (v : I → ℝ) (h : ∀ j, |v j| ≤ 1),
          evaluate (unitPoint v h) T = f (ρ • v) - ρ • (fderiv ℝ f 0 v) := by
  obtain ⟨R,r,t⟩ := LocalTaylor.small_cube a z one_pos
  obtain ⟨F,_,fR⟩ := t R r.le le_rfl
  have n := SpatialCost.nonneg w F
  refine ⟨min R (R^2 / (cost w F+1)),lt_min r (by positivity),?_⟩
  intro ρ p e
  have j := div_nonneg p r.le
  have k := (div_le_one r).mpr (e.trans (min_le_left _ _))
  refine ⟨dilate (ρ/R) (fromDegree 2 F),?_,?_⟩
  · have h := (le_div_iff₀ (by positivity : 0 < cost w F+1)).mp (e.trans (min_le_right _ _))
    have g : ρ * cost w F ≤ R^2 := by linarith
    refine (dilate_cost j k w F 2).trans ?_
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left g p]
  · intro v h
    simpa only [div_mul_cancel₀ ρ r.ne'] using tail_read fR a z v h j k

end
end YMCS.Degrees
