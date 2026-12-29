import LinearRemoval
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.Vertices
open YMCS.Ward
variable {τ : ℝ} (W : Form (Slice.bare l M τ energy 1 1))

variable {z m H β : ℝ} (s : Scale l m H) {k : ℤ}
    {D : Site (fine l M) → HighSeries l M}

lemma entry_finite {I J : Type} [Fintype I] (A : I → Series J) (n : J →₀ ℕ) :
    entry n (∑ i, A i) = ∑ i, entry n (A i) := map_sum (projection n) A univ

lemma aggregate_degree {I J : Type} [Fintype I] (A : I → Series J)
    (h : fromDegree 2 (∑ i, fromDegree 1 (A i)) = ∑ i, fromDegree 1 (A i)) :
    (∑ i, fromDegree 2 (A i)) = ∑ i, fromDegree 1 (A i) := by
  refine Eq.trans ?_ h
  apply YMCS.Degrees.same
  intro n
  by_cases u : 2 ≤ deg n
  · have t : 1 ≤ deg n := by omega
    simp only [fromDegree,entry_finite,select_entry,u,t,if_true]
  · simp only [fromDegree,entry_finite,select_entry,u,if_false,sum_const_zero]

theorem det_cut (d : Relative W s 1 k z D) :
    (∑ i, fromDegree 2 (D i)) = ∑ i, fromDegree 1 (D i) := by
  apply aggregate_degree
  apply no_first
  · rw [entry_finite]
    exact sum_eq_zero fun i _ => low_zero 1 _ (by simp [deg,slots])
  · intro i t b
    have p : ∀ j, |Scalar.basis i j| ≤ 1 := fun _ => by unfold Scalar.basis; split <;> simp
    have n : ∀ j, |(-Scalar.basis i) j| ≤ 1 := fun j => by simpa using p j
    have g (v : Slot l M → ℝ) (h : ∀ j, |v j| ≤ 1) :
        Complex.exp (Scalar.value (∑ j, fromDegree 1 (D j)) v) =
          determinant k (shifted W 1 (s.σ*z) v) / determinant k (1 : Field (fine l M)) := by
      rw [← unit_reading _ _ h,map_sum,det_change s W v h d]
    rw [g _ (inside _ p b),g _ (inside _ n b),reverse_det]

/-- Global cancellation lets us discard the degree-one coefficients
root by root, without a global reallocation of their support. -/
theorem quadratic (d : Relative W s 1 k z D) :
    Relative W s 1 k z (fun i => fromDegree 2 (D i)) := by
  constructor
  · intro i
    exact (select_bound _ _ _).trans (d.bound i)
  · intro u h
    refine ⟨(d.exact_value u h).1,(d.exact_value u h).2.1,?_⟩
    rw [← map_sum,det_cut W s d,map_sum,det_change s W u h d]

theorem trivial_det {F : Space2 l M → ℝ} (T : Form F) (U : Field (fine l M)) (z : ℝ) :
    Relative T s U 0 z 0 := by
  constructor
  · intro i
    simp [BoundAt,sourceBound,zeroCost]
  · intro u h
    simp [determinant]

end
end YMCS.Torus.Vacuum.Comparison
