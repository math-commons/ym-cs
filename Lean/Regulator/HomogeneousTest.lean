import LeadingOrder
import RealTests
import Mathlib.Order.Interval.Set.Infinite

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly
variable {J : Type} [Fintype J] (F : Series J)

def degreePoly (d : ℕ) : MvPolynomial J ℂ :=
  ∑ n ∈ Ward.Scalar.pool J d, MvPolynomial.monomial n (entry n (degreePart d F))

lemma polynomial_entry (m : J →₀ ℕ) :
    MvPolynomial.coeff m (degreePoly F (deg m)) = entry m F := by
  rw [degreePoly,MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial,sum_ite_eq',if_pos (show m ∈ Ward.Scalar.pool J (deg m)
    from Ward.Scalar.contains m),degreePart,select_entry,if_true]

lemma polynomial_value (d : ℕ) (u : J → ℝ) :
    MvPolynomial.eval (Ward.Scalar.cast u) (degreePoly F d) = evaluateReal (degreePart d F) u := by
  rw [degreePoly,map_sum,evaluateReal,tsum_eq_sum (s := Ward.Scalar.pool J d)]
  · apply sum_congr rfl
    intro m _
    simp only [MvPolynomial.eval_monomial,Ward.Scalar.cast,SeriesGradient.term,slots,
      prod_sigma,prod_const,card_range,Finsupp.prod]
  intro m h
  have z : deg m ≠ d := fun e => h (e ▸ (show m ∈ Ward.Scalar.pool J (deg m)
    from Ward.Scalar.contains m))
  rw [SeriesGradient.term,degreePart,select_entry,if_neg z,zero_mul]

theorem polynomial_zero (d : ℕ)
    (a : ∀ u, Box u → evaluateReal (degreePart d F) u = 0) : degreePoly F d = 0 := by
  refine MvPolynomial.funext_set (fun _ => Complex.ofReal '' Set.Icc (-1) 1)
    (fun _ => (Set.Icc_infinite (by norm_num : (-1:ℝ) < 1)).image
      Complex.ofReal_injective.injOn) ?_
  intro x hx
  have hv (i) : ∃ y : ℝ, y ∈ Set.Icc (-1) 1 ∧ (y:ℂ) = x i := hx i (Set.mem_univ i)
  choose u hu e using hv
  rw [← show Ward.Scalar.cast u = x from funext e,polynomial_value,map_zero]
  exact a u (fun i => abs_le.mpr (hu i))

end
end YMCS.Degrees
