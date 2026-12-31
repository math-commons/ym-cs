import HomogeneousTest
import CubicRay
/-!
# Homogeneity and continuity of a fixed degree at arbitrary velocity
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Degrees
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
variable {J : Type} (F : Series J) (v : J → ℝ)

theorem ray_unrestricted (t : ℝ) :
    ray v F t = evaluateReal F (t • v) := by
  unfold ray evaluateReal
  refine tsum_congr fun m => ?_
  rw [← mul_assoc,← value_scaled]
  simp only [SeriesGradient.term,slots,prod_sigma,prod_const,card_range,
    Occurrence.power,Finsupp.prod]
  exact mul_comm _ _

theorem at_degree (d : ℕ) (t : ℝ) :
    evaluateReal (degreePart d F) (t • v) = (t:ℂ)^d * evaluateReal (degreePart d F) v := by
  simpa only [ray_unrestricted,one_smul] using part_ray v F d t

variable [Fintype J]
theorem continuous_degree (d : ℕ) : Continuous (evaluateReal (degreePart d F)) := by
  have e : evaluateReal (degreePart d F) =
      fun u => ∑ m ∈ Ward.Scalar.pool J d, SeriesGradient.term (degreePart d F) m u := by
    funext u
    apply tsum_eq_sum
    intro m h
    have z : deg m ≠ d := fun e => h (e ▸ (show m ∈ Ward.Scalar.pool J (deg m)
      from Ward.Scalar.contains m))
    rw [SeriesGradient.term,degreePart,select_entry,if_neg z,zero_mul]
  rw [e]
  apply continuous_finsetSum
  intro m _
  unfold SeriesGradient.term
  fun_prop

#print axioms ray_unrestricted
#print axioms at_degree
#print axioms continuous_degree
end YMCS.Degrees
end
