import LevelChannel
/-!
# The actual signed input restricted to a measurable bare cutoff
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


def clipped (k : ℕ) (β : ℝ) (h : MeasurableSet S) : Laws N :=
  ⟨S.indicator (density β k),S.indicator (Torus.gauge β),S.indicator (paired β k),
    (density_integrable β k).indicator h,(gauge_integrable β).indicator h,
    (paired_integrable β k).indicator h⟩

theorem clipped_trace (k : ℕ) (β : ℝ) (h : MeasurableSet S) :
    (clipped k β h).trace = cut β k S := integral_indicator h

theorem clipped_mass (k : ℕ) (β : ℝ) (h : MeasurableSet S) :
    (clipped k β h).mass = mass β k S := by
  rw [Laws.mass,mass,← integral_indicator h]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  by_cases u : U ∈ S <;> simp [clipped,u]

theorem clipped_loss (k : ℕ) (β : ℝ) (h : MeasurableSet S) :
    ‖asDensity (Laws.start N β k) - asDensity (clipped k β h)‖ =
      mass β k Sᶜ := by
  rw [← sub_density,density_mass,Laws.mass,mass,← integral_indicator h.compl]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  by_cases u : U ∈ S <;> simp [Laws.sub,Laws.start,clipped,u]

theorem actual_channel (e : B.ell = l.val) (j n : ℕ) (s : Shape3) :
    ∃ Q, Channel l n (betaAt B j) (site B s j) (site B s (n+j)) Q := by
  rw [← site_grid e]
  exact channel_grid _ _ _ _

#print axioms clipped_trace
#print axioms clipped_mass
#print axioms clipped_loss
#print axioms actual_channel

end YMCS.Level
