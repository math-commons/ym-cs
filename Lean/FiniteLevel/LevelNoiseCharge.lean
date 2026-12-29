import LevelNoisePrice
/-!
# Integrability for guards with genuine mismatch variables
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


abbrev Screen (l : ℕ+) (M : Shape) := Guard (Field (fine l M)) (Field M)

structure Regular (g : Screen l M) (ρ : ℝ) : Prop where
  lo : MeasurableSet g.small
  mid : MeasurableSet g.large
  hi : MeasurableSet g.beyond
  branch : MeasurableSet g.accept
  spike : g.fail ⊆ failure M ρ
  bad : MeasurableSet g.fail

variable {g : Screen l M} (w : Regular g ρ)
include w

theorem Regular.peak (I : Laws (fine l M)) :
    Integrable (g.peak I.a) (prior (fine l M)) :=
  I.ia.norm.indicator (w.hi.diff w.lo)

theorem Regular.charge (I : Laws (fine l M)) (t : ℝ) :
    Integrable (g.charge I.a) ((prior (fine l M)).prod (law M t)) := by
  let E : Set (Joint l M) := Prod.snd ⁻¹' g.fail
  have e : MeasurableSet E := measurable_snd w.bad
  have id : g.charge I.a = fun z => g.peak I.a z.1 +
      E.indicator (fun y => ‖I.a y.1‖) z := by
    funext z
    by_cases b : z.2 ∈ g.fail <;> simp [E,Guard.charge,b]
  rw [id]
  exact ((w.peak I).comp_fst _).add ((I.ia.norm.comp_fst _).indicator e)

theorem Regular.both (I : Laws (fine l M)) (t : ℝ) :
    Integrable (g.cap.indicator (Guard.base I.a)) ((prior (fine l M)).prod (law M t)) ∧
    Integrable (g.accept.indicator (Guard.base I.a)) ((prior (fine l M)).prod (law M t)) :=
  ⟨(I.ia.comp_fst (law M t)).indicator (cap_meas g w.mid),
    (I.ia.comp_fst (law M t)).indicator w.branch⟩

theorem Regular.cost (h : 0 ≤ t) :
    (law M t).real g.fail ≤ noiseCost M t ρ :=
  (measureReal_mono w.spike).trans (spikes M ρ h)

end Noise

#print axioms Noise.Regular.peak
#print axioms Noise.Regular.charge
#print axioms Noise.Regular.both
#print axioms Noise.Regular.cost

end YMCS.Level
