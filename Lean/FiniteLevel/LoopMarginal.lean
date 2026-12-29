import LoopUncut
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
/-!
# A probability measure for the unrestricted spatial marginal on every even box
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut Wall
variable {d : ℕ} (e : (N 2).val = Wall.twice d + 1) (l : ℕ) (β : ℝ)


def weight (X : Plane.Links N) : ℝ := (fixed e l β 2 X).re / total e l β

lemma weight_nonneg (X : Plane.Links N) : 0 ≤ weight e l β X :=
  div_nonneg (fixed_real e l β 2 X).2 (integral_nonneg fun _ => (fixed_real e l β 2 _).2)

lemma weight_cont : Continuous (weight e l β) :=
  (Complex.continuous_re.comp (fixed_cont e l β 2)).div_const _

lemma weight_prob (a : EvenBox N) (b : 1 ≤ β) :
    IsProbabilityMeasure ((Plane.sides N).withDensity
      (fun X => ENNReal.ofReal (weight e l β X))) := by
  have h : Integrable (weight e l β) (Plane.sides N) :=
    (weight_cont e l β).integrable_of_hasCompactSupport (.of_compactSpace _)
  have z : (∫ X, weight e l β X ∂Plane.sides N) = 1 := by
    unfold weight
    rw [integral_div]
    exact div_self (total_pos e l β a b).ne'
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall (weight_nonneg e l β)),z,
    ENNReal.ofReal_one]

def marginal (a : EvenBox N) (b : 1 ≤ β) : ProbabilityMeasure (Plane.Links N) :=
  ⟨_,weight_prob e l β a b⟩

theorem marginal_eq (a : EvenBox N) (b : 1 ≤ β) {f : Plane.Links N → ℂ} (cf : Continuous f) :
    expectation β l (fun U => f (Plane.links e U 0)) =
      ∫ X, f X ∂(marginal e l β a b : Measure (Plane.Links N)) := by
  rw [unrestricted e l β cf,← integral_div]
  change _ = ∫ X, f X ∂(Plane.sides N).withDensity (fun X => ENNReal.ofReal (weight e l β X))
  rw [integral_withDensity_eq_integral_toReal_smul
    (weight_cont e l β).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [ENNReal.toReal_ofReal (weight_nonneg e l β X)]
  simp only [Complex.real_smul,weight,
    Complex.ofReal_div,← (fixed_real e l β 2 X).1]
  ring

#print axioms weight_nonneg
#print axioms weight_cont
#print axioms weight_prob
#print axioms marginal_eq

end YMCS.Torus.WilsonLoop
