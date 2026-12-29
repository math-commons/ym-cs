import LevelNoiseRead
/-!
# A measurable joint acceptance set gives a genuine cutoff operator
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


variable {A₀ : Set (Joint l M)}

def gate (a : MeasurableSet A₀) : Cut l M where
  accept U V := A₀.indicator (fun _ => (1:ℝ)) (drop l M (U,V))
  meas := (measurable_const.indicator a).comp (dropping l M)
  lo _ _ := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  hi _ _ := Set.indicator_le_self' (fun _ _ => zero_le_one) _

lemma accept (a : MeasurableSet A₀) (w : Field (fine l M) → ℂ) (z : Joint l M) :
    (gate a).accept z.1 (emit l M z) • w z.1 = A₀.indicator (Guard.base w) z := by
  simp only [gate,recover]
  by_cases h : z ∈ A₀ <;> simp [h,Guard.base]

theorem from_input (I : Laws (fine l M)) (a : MeasurableSet A₀) (h : 0 ≤ t)
    (p : UnitProbe (Field M)) :
    readout (asDensity (I.out (gate a) h)) p =
      ∫ z, A₀.indicator (Guard.base I.a) z * p.f (emit l M z)
        ∂(prior (fine l M)).prod (law M t) := by
  have v : Integrable (A₀.indicator (Guard.base I.a)) ((prior (fine l M)).prod (law M t)) :=
    (I.ia.comp_fst (law M t)).indicator a
  have y := v.mul_bdd (p.measurable.comp (emission l M)).aestronglyMeasurable
    (ae_of_all _ fun z => p.bounded (emit l M z))
  simp only [Function.comp_apply] at y
  rw [backward I (gate a) h p,integral_prod _ y]
  exact integral_congr_ae (ae_of_all _ fun U =>
    integral_congr_ae (ae_of_all _ fun Z =>
      congrArg (· * p.f (emit l M (U,Z))) (accept a I.a (U,Z))))

end Noise

#print axioms Noise.accept
#print axioms Noise.from_input

end YMCS.Level
