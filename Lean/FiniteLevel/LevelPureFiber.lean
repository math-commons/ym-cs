import LevelGuardChart
/-!
# Recovering an admitted tree field in the exact whitened fiber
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

theorem recover (i : Identifies W Z t r) {T : Field (fine l M)}
    (tree : OnTree l M T) (a : (T,V) ∈ W.region) :
    ∃ X ∈ Comparison.Window.balls l M r, Comparison.displaced Z t X = T := by
  have e : restore l M (takeFree l M T) = T :=
    (restored l M T).trans (Comparison.Window.fixes tree)
  have k : takeFree l M T ∈ W.fiber V := by
    change (restore l M (takeFree l M T),V) ∈ W.region
    rwa [e]
  rw [i.same] at k
  obtain ⟨_,⟨X,x,rfl⟩,b⟩ := k
  exact ⟨X,x,by rw [← i.restore_eq,b,e]⟩

#print axioms recover

end YMCS.Level.PureGuard
