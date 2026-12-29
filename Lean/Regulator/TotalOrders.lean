import RayOrders
open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
variable {J : Type}

variable {I : Type} [Fintype I] {d : ℕ} {F : I → Series J}
    (v : J → ℝ) (h : ∀ i, |v i| ≤ 1)

lemma total_origin (a : ∀ i, Starts (d+1) (F i)) :
    SeriesGradient.total F 0 = 0 :=
  sum_eq_zero fun i _ => zero_origin (a i)

include h in
lemma total_error (a : ∀ i, Starts (d+1) (F i)) :
    Tendsto (fun t : ℝ => SeriesGradient.total F (t • v) / (t:ℂ)^d)
      (𝓝[≠] 0) (𝓝 0) := by
  simp only [SeriesGradient.total,Finset.sum_div]
  simpa only [sum_const_zero] using tendsto_finsetSum univ (fun i _ => ray_error v h (a i))

include h in
lemma total_homogeneous (a : ∀ i, degreePart d (F i) = F i) {s : ℝ} (e : |s| ≤ 1) :
    SeriesGradient.total F (s • v) = (s:ℂ)^d * SeriesGradient.total F v := by
  simp only [SeriesGradient.total,mul_sum]
  exact sum_congr rfl fun i _ => homogeneous_ray v h (a i) e

lemma exact_degree {U : Series J} (a : degreePart d U = U) : Starts d U := by
  intro m u
  have b := congrArg (entry m) a
  rw [degreePart,select_entry,if_neg u.ne] at b
  exact b.symm

end
end YMCS.Degrees
