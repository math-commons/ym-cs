import LinkHaar
import Mathlib.MeasureTheory.Integral.Pi
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Angular
open Colour
noncomputable section

open scoped ENNReal

variable {E : Type} [MeasurableSpace E] {ν : Measure E} {w : E → ℝ}
    (I : Type) [Fintype I] (c : ℝ≥0∞)

def weighted (c : ℝ≥0∞) (ν : Measure E) (w : E → ℝ) :=
  c • ν.withDensity (fun x => ENNReal.ofReal (w x))

lemma weighted_apply {S : Set E} (m : MeasurableSet S) :
    weighted c ν w S = c * ∫⁻ x in S, ENNReal.ofReal (w x) ∂ν := by
  rw [weighted,Measure.smul_apply,smul_eq_mul,withDensity_apply _ m]

theorem weighted_finite (p : c ≠ ∞) (h : Integrable w ν) (hw : ∀ x, 0 ≤ w x) :
    IsFiniteMeasure (weighted c ν w) := by
  constructor
  rw [weighted_apply c MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall hw)]
  exact ENNReal.mul_lt_top p.lt_top ENNReal.ofReal_lt_top

theorem weighted_pi [SigmaFinite ν] (p : c ≠ ∞) (h : Integrable w ν) (hw : ∀ x, 0 ≤ w x) :
    Measure.pi (fun _ : I => weighted c ν w) =
    weighted (c ^ Fintype.card I) (Measure.pi (fun _ : I => ν)) (fun x => ∏ i, w (x i)) := by
  letI := weighted_finite c p h hw
  refine Measure.pi_eq fun s hs => ?_
  rw [weighted_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi]
  have e (i : I) : Integrable w (ν.restrict (s i)) := h.restrict
  have b (i : I) : weighted c ν w (s i) =
      c * ENNReal.ofReal (∫ x, w x ∂ν.restrict (s i)) := by
    rw [weighted_apply c (hs i),ofReal_integral_eq_lintegral_ofReal (e i)
      (Eventually.of_forall hw)]
  simp_rw [b]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := fun _ : I => w) e)
    (Eventually.of_forall fun x => prod_nonneg fun i _ => hw (x i)),
    integral_fintype_prod_eq_prod (fun _ : I => w),prod_mul_distrib,
    prod_const,card_univ,ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      integral_nonneg fun _ => hw _)]

theorem evaluate_weighted (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) (f : E → ℂ) :
    (∫ x, f x ∂weighted c ν w) = c.toReal • (∫ x, w x • f x ∂ν) := by
  rw [weighted,integral_smul_measure,integral_withDensity_eq_integral_toReal_smul
    hw.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _)]

end
end YMCS.Torus.Vacuum.Angular
