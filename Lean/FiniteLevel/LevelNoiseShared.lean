import LevelNoiseTrace
/-!
# The same accepted field and enlarged input pay both the scalar and observed errors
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


variable {D : Data} {i : ℕ} {g : Screen l M} {I : Laws (fine l M)}
  {P : ℝ} {f : Fiber}

structure Local (g : Screen l M) (ρ t P : ℝ) (I : Laws (fine l M))
    (D : Data) (i : ℕ) extends Regular g ρ where
  pos : 0 ≤ t
  peak : (∫ U, g.peak I.a U ∂prior (fine l M)) ≤ P * I.mass
  share : P + (law M t).real (failure M ρ) ≤ D.h i
  large : I.mass = D.M i

variable (e : Local g ρ t P I D i)

theorem Local.project {O : Shape} {m : ℕ} {F : ℝ} {Q : Laws M → Laws O}
    (q : Channel l m F O M Q) :
    Projected D i (asDensity (Q ((restrict I e.mid).out (Cut.whole l M) e.pos)))
      (asDensity (Q (I.out (gate e.branch) e.pos))) := by
  obtain ⟨a,b⟩ := e.toRegular.both I t
  exact .via e.bad I.ia (e.toRegular.peak I) (e.toRegular.charge I t) a b
    e.peak (measureReal_mono e.spike) e.share e.large
    (common g I e.mid e.branch e.pos) q rfl rfl

theorem Local.scalar
    (first : (restrict I e.mid).trace = D.Z i)
    (last : (I.out (gate e.branch) e.pos).trace = D.Z (i+1))
    (initial : (restrict I e.mid).mass = D.T i)
    (positive : (∫ z, ‖g.accept.indicator (Guard.base I.a) z‖
      ∂(prior (fine l M)).prod (law M t)) = f.positive) :
    Transition D i f := by
  obtain ⟨a,b⟩ := e.toRegular.both I t
  exact .from_guard e.bad I.ia (e.toRegular.peak I) (e.toRegular.charge I t) a b
    e.peak (measureReal_mono e.spike) e.share e.large
    ((cap_integral g e.mid I t).trans first) ((accepted e.branch I e.pos).trans last)
    ((cap_norm g e.mid I t).trans initial) positive

end Noise

#print axioms Noise.Local.project
#print axioms Noise.Local.scalar

end YMCS.Level
