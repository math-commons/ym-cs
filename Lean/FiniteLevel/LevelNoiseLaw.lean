import LevelActualCap
/-!
# The actual mismatch probability on the coarse links
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}
open MeasureTheory SiteCut.Positive
variable {M : Shape} {n : ℕ} {β y : ℝ} {S : Set (Field N)}

open YMCS.Contour Slice Cells Prediction Forest
open scoped ENNReal
namespace Noise
variable {t ρ : ℝ}


def pdf (t : ℝ) (Z : Field M) := std t Z / normal t ^ Fintype.card (Site M × Axis)
def law (M : Shape) (t : ℝ) :=
  (prior M).withDensity fun Z => ENNReal.ofReal (pdf t Z)

theorem cont (t : ℝ) : Continuous (pdf (M:=M) t) :=
  (cont_std t).div_const _

theorem nn (t : ℝ) (Z : Field M) : 0 ≤ pdf t Z :=
  div_nonneg (prod_nonneg fun _ _ => (Real.exp_pos _).le) (pow_nonneg (normal_pos t).le _)

theorem normalized (M : Shape) (t : ℝ) :
    (∫ Z, pdf t Z ∂prior M) = 1 := by
  unfold pdf
  have v : (∫ Z : Field M, std t Z ∂prior M) =
      normal t ^ Fintype.card (Site M × Axis) := integral_fintype_prod_eq_pow _
  rw [integral_div,v,div_self (pow_ne_zero _ (normal_pos t).ne')]

instance (M : Shape) (t : ℝ) : IsProbabilityMeasure (law M t) where
  measure_univ := by
    have i : Integrable (pdf t) (prior M) :=
      (cont t).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ (nn t)),normalized,ENNReal.ofReal_one]

theorem read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (f : Field M → E) :
    (∫ Z, f Z ∂law M t) = ∫ Z, pdf t Z • f Z ∂prior M := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul
    ((cont t).measurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (nn _ _)]

end Noise

#print axioms Noise.cont
#print axioms Noise.nn
#print axioms Noise.normalized
#print axioms Noise.read

end YMCS.Level
