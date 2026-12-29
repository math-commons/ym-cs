import LevelGuardFlat
/-!
# The actual saturated window followed by the coarse face cap
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.Noise

open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation Slice.Continuation.Combined.Axial
variable {l : ℕ+} {M : Shape} {r ρ s b a u : ℝ}


def event (W : Comparison.Window l M) (s : ℝ) : Set (Joint l M) :=
  {z | W.cut.accept z.1 (emit l M z) = 1 ∧ flat s (emit l M z)}

lemma event_meas (W : Comparison.Window l M) (s : ℝ) : MeasurableSet (event W s) :=
  (measurableSet_eq_fun (W.cut.meas.comp (measurable_fst.prodMk (emission l M)))
    (measurable_const (a:=(1:ℝ)))).inter ((borel M s).preimage (emission l M))

theorem exact_gate (W : Comparison.Window l M) (s : ℝ) (U : Field (fine l M)) (V : Field M) :
    (gate (event_meas W s)).accept U V =
      (region M s).indicator (fun Y => W.cut.accept U Y) V := by
  have d : drop l M (U,V) ∈ event W s ↔ W.cut.accept U V = 1 ∧ flat s V := by
    simp only [event,Set.mem_setOf_eq,restore]
    rfl
  have w : W.cut.accept U V = 0 ∨ W.cut.accept U V = 1 := by
    simp only [Comparison.Window.cut,Set.indicator]
    split <;> simp
  rcases w with w|w <;> by_cases f : flat s V <;>
    simp [gate,Set.indicator,region,d,w,f]

#print axioms event_meas
#print axioms exact_gate

end YMCS.Level.Noise
