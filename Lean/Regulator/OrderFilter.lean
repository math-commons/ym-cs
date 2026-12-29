import CommonResponse

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
variable {J : Type}

/-- Vanishing strictly below a given total degree. -/
def Starts (d : ℕ) (F : Series J) : Prop := ∀ m, deg m < d → entry m F = 0

variable {d e : ℕ} {F G : Series J}
theorem starts_iff : Starts d F ↔ fromDegree d F = F := by
  constructor
  · intro h
    apply same
    intro m
    by_cases b : deg m < d
    · rw [low_zero d F b,h m b]
    simp [fromDegree,select_entry,le_of_not_gt b]
  intro f m b
  exact (congrArg (entry m) f.symm).trans (low_zero d F b)

theorem Starts.smaller (a : Starts d F) (b : e ≤ d) : Starts e F :=
  fun m h => a m (lt_of_lt_of_le h b)

theorem Starts.plus (a : Starts d F) (b : Starts d G) : Starts d (F+G) := by
  intro m h
  rw [AbsoluteSeries.add,a m h,b m h,add_zero]

theorem Starts.times (a : Starts d F) (c : ℝ) : Starts d (c • F) := by
  intro m h
  rw [AbsoluteSeries.scale,a m h,smul_zero]

theorem starts_sum {I : Type} (s : Finset I) {T : I → Series J}
    (a : ∀ i ∈ s, Starts d (T i)) : Starts d (∑ i ∈ s, T i) := by
  intro m h
  change projection m _ = 0
  rw [map_sum]
  exact sum_eq_zero fun i hi => a i hi m h

theorem starts_limit {I : Type} {T : I → Series J} (b : HasSum T F)
    (a : ∀ i, Starts d (T i)) : Starts d F := by
  intro m h
  have e := (projection m).hasSum b
  rw [← show ∑' i, projection m (T i) = entry m F from e.tsum_eq]
  have g : ∀ i, projection m (T i) = 0 := fun i => a i m h
  simp [g]

end
end YMCS.Degrees
