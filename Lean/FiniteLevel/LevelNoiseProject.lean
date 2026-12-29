import LevelNoiseGate
/-!
# Exact common projections for every measurable pair of Wilson cutoffs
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


variable {A₀ B₀ : Set (Joint l M)}

theorem pair (I : Laws (fine l M)) (a : MeasurableSet A₀)
    (b : MeasurableSet B₀) (h : 0 ≤ t) :
    Projection ((prior (fine l M)).prod (law M t))
      (A₀.indicator (Guard.base I.a)) (B₀.indicator (Guard.base I.a))
      (asDensity (I.out (gate a) h)) (asDensity (I.out (gate b) h)) :=
  Projection.direct (emit l M) (emission _ _) (from_input I a h) (from_input I b h)

def restrict (I : Laws N) (m : MeasurableSet S) : Laws N :=
  ⟨S.indicator I.a,S.indicator I.e,S.indicator I.p,
    I.ia.indicator m,I.ie.indicator m,I.ip.indicator m⟩

theorem density_eq {I J : Laws M} (a : I.a = J.a) : asDensity I = asDensity J := by
  unfold asDensity
  cases I
  cases J
  dsimp at a
  subst_vars
  rfl

variable (g : Guard (Field (fine l M)) (Field M))

lemma cap_meas (a : MeasurableSet g.large) : MeasurableSet g.cap :=
  measurable_fst a

theorem input (I : Laws (fine l M)) (a : MeasurableSet g.large) (h : 0 ≤ t) :
    asDensity (I.out (gate (cap_meas g a)) h) =
      asDensity ((restrict I a).out (Cut.whole l M) h) := by
  apply density_eq
  funext V
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  by_cases v : U ∈ g.large <;>
    simp [Cut.K,gate,drop,Guard.cap,v,restrict,Cut.whole]

theorem common (I : Laws (fine l M)) (a : MeasurableSet g.large)
    (b : MeasurableSet g.accept) (h : 0 ≤ t) :
    Projection ((prior (fine l M)).prod (law M t))
      (g.cap.indicator (Guard.base I.a)) (g.accept.indicator (Guard.base I.a))
      (asDensity ((restrict I a).out (Cut.whole l M) h))
      (asDensity (I.out (gate b) h)) := by
  rw [← input g I a h]
  exact pair I (cap_meas g a) b h

end Noise

#print axioms Noise.pair
#print axioms Noise.density_eq
#print axioms Noise.cap_meas
#print axioms Noise.input
#print axioms Noise.common

end YMCS.Level
