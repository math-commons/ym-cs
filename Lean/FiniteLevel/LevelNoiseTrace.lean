import LevelNoiseCharge
/-!
# The scalar readings are the traces of the two projected cutoff laws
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


def one (M : Shape) : UnitProbe (Field M) :=
  ⟨fun _ => 1,measurable_const,fun _ => (norm_one (α:=ℂ)).le⟩

theorem accepted {T : Set (Joint l M)} (b : MeasurableSet T)
    (I : Laws (fine l M)) (h : 0 ≤ t) :
    (∫ z, T.indicator (Guard.base I.a) z ∂(prior (fine l M)).prod (law M t)) =
      (I.out (gate b) h).trace := by
  have w := from_input I b h (one M)
  rw [evaluate] at w
  simpa only [one,mul_one,Laws.trace] using w.symm

theorem cap_integral (g : Screen l M) (m : MeasurableSet g.large)
    (I : Laws (fine l M)) (t : ℝ) :
    (∫ z, g.cap.indicator (Guard.base I.a) z ∂(prior (fine l M)).prod (law M t)) =
      (restrict I m).trace := by
  have u : g.cap.indicator (Guard.base I.a) = fun z => (restrict I m).a z.1 := by
    funext z
    by_cases v : z.1 ∈ g.large <;> simp [v,Guard.cap,Guard.base,restrict]
  rw [u,integral_prod _ ((restrict I m).ia.comp_fst _)]
  simp [Laws.trace]

theorem cap_norm (g : Screen l M) (m : MeasurableSet g.large)
    (I : Laws (fine l M)) (t : ℝ) :
    (∫ z, ‖g.cap.indicator (Guard.base I.a) z‖ ∂(prior (fine l M)).prod (law M t)) =
      (restrict I m).mass := by
  have u : g.cap.indicator (Guard.base I.a) = fun z => (restrict I m).a z.1 := by
    funext z
    by_cases v : z.1 ∈ g.large <;> simp [v,Guard.cap,Guard.base,restrict]
  rw [u,integral_prod _ ((restrict I m).ia.norm.comp_fst _)]
  simp [Laws.mass]

end Noise

#print axioms Noise.accepted
#print axioms Noise.cap_integral
#print axioms Noise.cap_norm

end YMCS.Level
