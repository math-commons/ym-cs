import ParityResponseFields
import ParityRadialThird
/-!
# Cost of releasing the cutoff for the mean and the covariances
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset Metric
open scoped Classical RealInnerProductSpace ENNReal
namespace YMCS.Conditioned
open Triple Curvature.Jet.Response Curvature.Block.Matching
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type} [Fintype ι] {r : ℝ}
variable {f g : (ι → E) → ℝ} {A B : ℝ}

theorem Growth.mean_error (p : Growth f A 1)
    (hr : 0 < r) (small : radiusLoss E (Fintype.card ι) r ≤ 1) :
    |(∫ x, f x ∂product volume r) - ∫ x, f x ∂full ι E| ≤
      radiusLoss E (Fintype.card ι) r * A * ((Fintype.card ι:ℝ)*base E) := by
  have x := ((product_cut E ι hr small).compare (p.moment (by decide))).diff
  simpa only [mul_assoc,pow_one] using x

theorem Growth.cov_error (p : Growth f A 1) (q : Growth g B 1)
    (hr : 0 < r) (small : radiusLoss E (Fintype.card ι) r ≤ 1) :
    |cov (product volume r) f g - cov (full ι E) f g| ≤
      4 * radiusLoss E (Fintype.card ι) r * (A*B) * ((Fintype.card ι:ℝ)*base E)^2 := by
  have c := product_cut E ι hr small
  have a := (c.compare (p.moment (by decide))).two (c.compare (q.moment (by decide)))
  have b := (c.compare ((p.mul q).moment (by decide))).diff
  rw [cov,cov,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add b a).trans_eq (by ring))

#print axioms Growth.mean_error
#print axioms Growth.cov_error
end YMCS.Conditioned
end
