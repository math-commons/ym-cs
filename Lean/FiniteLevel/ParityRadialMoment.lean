import ParityEventThird
import Mathlib.Algebra.Order.Chebyshev
/-!
# Polynomial growth of the moments of the total squared high norm
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset Metric
open scoped Classical RealInnerProductSpace ENNReal
namespace YMCS.Conditioned
open Triple
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {ι : Type} [Fintype ι] {r : ℝ}

def radial {ι E : Type} [Fintype ι] [NormedAddCommGroup E] (X : ι → E) := ∑ i, ‖X i‖^2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma radial_nonneg (X : ι → E) : 0 ≤ radial X := sum_nonneg fun _ _ => sq_nonneg _

def onePower (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (n : ℕ) :=
  ∫ x, (‖x‖^2)^n ∂stdGaussian V

theorem onePower_pos (n : ℕ) : 0 ≤ onePower E n :=
  integral_nonneg fun _ => pow_nonneg (sq_nonneg _) _

variable (ι E) in
theorem radial_moment (n : ℕ) :
    Integrable (fun X => (radial X)^n) (full ι E) ∧
      (∫ X, (radial X)^n ∂full ι E) ≤ (Fintype.card ι:ℝ)^n * onePower E n := by
  cases n with
  | zero => simp [onePower]
  | succ k =>
    let f := fun x : E => (‖x‖ ^ 2) ^ (k+1)
    let U := fun X : ι → E => (Fintype.card ι:ℝ)^k * ∑ i, f (X i)
    have hi : Integrable f (stdGaussian E) := by
      simp only [f,← pow_mul]
      exact (IsGaussian.memLp_id _ (↑(2*(k+1) : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _)).integrable_norm_pow'
    have proj (i : ι) : MeasurePreserving (Function.eval i) (full ι E) (stdGaussian E) :=
      measurePreserving_eval (fun _ : ι => stdGaussian E) i
    have ok (i : ι) (_ : i ∈ univ) : Integrable (fun X => f (X i)) (full ι E) :=
      (proj i).integrable_comp_of_integrable hi
    have cost (X : ι → E) : (radial X)^(k+1) ≤ U X := by
      simpa only [card_univ,radial,U,f] using! pow_sum_le_card_mul_sum_pow
        (s:=univ) (f:=fun i => ‖X i‖^2) (fun _ _ => sq_nonneg _) k
    have u : Integrable U (full ι E) := (integrable_finsetSum _ ok).const_mul _
    have v : Integrable (fun X => (radial X)^(k+1)) (full ι E) := by
      have continuousPower : Continuous (fun X : ι → E => radial X^(k+1)) := by
        unfold radial
        fun_prop
      apply u.mono' continuousPower.aestronglyMeasurable
      exact Eventually.of_forall fun X => by
        rw [Real.norm_of_nonneg (pow_nonneg (radial_nonneg _) _)]
        exact cost X
    refine ⟨v,(integral_mono v u cost).trans_eq ?_⟩
    have eq (i : ι) : (∫ X, f (X i) ∂full ι E) = onePower E (k+1) := by
      have j := integral_map (μ:=full ι E) (f:=f) (proj i).measurable.aemeasurable
        (by rw [(proj i).map_eq]; exact hi.aestronglyMeasurable)
      rw [(proj i).map_eq] at j
      exact j.symm
    simp only [U,integral_const_mul,integral_finsetSum _ ok,eq,sum_const,card_univ,
      nsmul_eq_mul,pow_succ,mul_assoc]

#print axioms radial_moment
end YMCS.Conditioned
end
