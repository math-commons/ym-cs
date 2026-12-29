import LevelPureBand
/-!
# Single step with explicit annular mass and no lower bound on the trace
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

def annulus (a r : ℝ) (I : Laws M) :=
  ∫ U, (Noise.region M ((4*a)^2/2) \ Noise.region M r).indicator
    (fun Y => ‖I.a Y‖) U ∂prior M

def loss (l : ℕ+) (M : Shape) (a r t : ℝ) (I : Laws (fine l M)) :=
  annulus a r I + (Noise.law M t).real (failure M r) * I.mass

theorem one_step (u : Guards W a s r) (I : Laws (fine l M)) (h : 0 ≤ t) :
    ‖asDensity ((capLaw s I).out (Cut.whole l M) h) -
      asDensity (capLaw s (I.out W.cut h))‖ ≤ loss l M a r t I := by
  obtain ⟨g,k,small,large,beyond,accept⟩ := u
  obtain ⟨e,f⟩ := k.both I t
  have d := (common g I k.mid k.branch h).pays e f (k.charge I t) (g.symmetric I.a)
  obtain ⟨x,y⟩ := real_step k accept large I h
  rw [x,y,g.payment I.a k.bad I.ia (k.peak I) (k.charge I t)] at d
  simp only [YMCS.Contour.Guard.peak,small,beyond] at d
  have nn : 0 ≤ I.mass := integral_nonneg fun _ => norm_nonneg _
  exact d.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (measureReal_mono k.spike) nn))

#print axioms one_step

end YMCS.Level.PureGuard
