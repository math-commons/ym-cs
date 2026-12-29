import LevelNoiseDraw
/-!
# Fubini for every measurable probe of the exact cut Wilson law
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


theorem evaluate (I : Laws M) (p : UnitProbe (Field M)) :
    readout (asDensity I) p = ∫ V, I.a V * p.f V ∂prior M := by
  unfold readout asDensity
  refine integral_congr_ae ?_
  filter_upwards [I.ia.coeFn_toL1] with V h
  rw [h]

theorem forward (I : Laws (fine l M)) (c : Cut l M) (h : 0 ≤ t)
    (p : UnitProbe (Field M)) :
    readout (asDensity (I.out c h)) p =
      ∫ U, ∫ V, (c.K t U V • I.a U) * p.f V ∂prior M ∂prior (fine l M) := by
  rw [evaluate]
  have a : Integrable
      (Function.uncurry fun U V => (c.K t U V • I.a U) * p.f V)
      ((prior (fine l M)).prod (prior M)) :=
    (c.joint h I.ia).mul_bdd (p.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun z => p.bounded z.2)
  rw [integral_integral_swap a]
  exact integral_congr_ae (ae_of_all _ fun V => (integral_mul_const _ _).symm)

theorem backward (I : Laws (fine l M)) (c : Cut l M) (h : 0 ≤ t)
    (p : UnitProbe (Field M)) :
    readout (asDensity (I.out c h)) p =
      ∫ U, ∫ Z, (c.accept U (emit l M (U,Z)) • I.a U) * p.f (emit l M (U,Z))
        ∂law M t ∂prior (fine l M) := by
  rw [forward I c h p]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [draw t U (fun V => (c.accept U V • I.a U) * p.f V)]
  simp only [Cut.K,mul_smul,smul_mul_assoc]

end Noise

#print axioms Noise.evaluate
#print axioms Noise.forward
#print axioms Noise.backward

end YMCS.Level
