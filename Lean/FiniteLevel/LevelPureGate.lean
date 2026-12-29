import LevelPureRoom
/-!
# The event of acceptance measures exactly the cap of the next signed density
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

theorem gated {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Comparison.Window l M) (s t : ℝ) (f : Field (fine l M) → E) :
    (gate (event_meas W s)).applyK t f =
       (Noise.region M s).indicator (W.cut.applyK t f) := by
  funext V
  by_cases h : V ∈ Noise.region M s
  · simp only [Cut.applyK,Cut.K,exact_gate,Set.indicator_of_mem h]
  · simp only [Cut.applyK,Cut.K,exact_gate,Set.indicator_of_notMem h,
      mul_zero,zero_smul,integral_zero]

def capLaw {N : Shape} (s : ℝ) (I : Laws N) := Noise.restrict I (borel N s)

theorem cap_out (I : Laws (fine l M)) (ht : 0 ≤ t) (W : Comparison.Window l M) (s : ℝ) :
    I.out (gate (event_meas W s)) ht = capLaw s (I.out W.cut ht) := by
  unfold Laws.out capLaw Noise.restrict
  congr 1 <;> exact gated W s t _

theorem real_step {g : Screen l M} (reg : Regular g r)
    (a : g.accept = event W s) (b : g.large = Noise.region (fine l M) s)
    (I : Laws (fine l M)) (ht : 0 ≤ t) :
    Noise.restrict I reg.mid = capLaw s I ∧ I.out (gate reg.branch) ht = capLaw s (I.out W.cut ht) := by
  constructor
  · generalize_proofs u
    revert u
    rw [b]
    exact fun _ => rfl
  · generalize_proofs u
    revert u
    rw [a]
    exact fun _ => cap_out I ht W s

#print axioms gated
#print axioms cap_out
#print axioms real_step

end YMCS.Level.PureGuard
