import LevelPureSplit
/-!
# The unrestricted window event and the omitted absolute mass
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

def passSet (W : Comparison.Window l M) :=
  {z : Noise.Joint l M | W.cut.accept z.1 (emit l M z) = 1}

lemma pass_meas (W : Comparison.Window l M) : MeasurableSet (passSet W) :=
  measurableSet_eq_fun (W.cut.meas.comp (measurable_fst.prodMk (emission l M)))
    (measurable_const (a:=(1:ℝ)))

lemma cuts {c d : Cut l M} (e : ∀ U V, c.accept U V = d.accept U V) : c = d := by
  cases c
  cases d
  congr
  exact funext (fun U => funext (e U))

theorem pass_exact (W : Comparison.Window l M) : gate (pass_meas W) = W.cut := by
  refine cuts fun U V => ?_
  have d : drop l M (U,V) ∈ passSet W ↔ W.cut.accept U V = 1 := by
    simp only [passSet,Set.mem_setOf_eq,Noise.restore]
    rfl
  have w : W.cut.accept U V = 0 ∨ W.cut.accept U V = 1 := by
    simp only [Comparison.Window.cut,Set.indicator]
    split <;> simp
  rcases w with w|w <;> simp [gate,Set.indicator,d,w]

def outside (s : ℝ) (I : Laws M) := ‖asDensity I - asDensity (capLaw s I)‖

theorem outside_eq (s : ℝ) (I : Laws M) :
    outside s I =
    ∫ U, (Set.univ \ Noise.region M s).indicator (fun Y => ‖I.a Y‖) U ∂prior M := by
  rw [outside,← sub_density,density_mass,Laws.mass]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  by_cases u : U ∈ Noise.region M s <;> simp [Laws.sub,capLaw,Noise.restrict,u]

#print axioms pass_exact
#print axioms outside_eq

end YMCS.Level.PureGuard
