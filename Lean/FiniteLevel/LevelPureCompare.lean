import LevelPureRun
/-!
# A telescoping L1 comparison with the genuine observed density at every depth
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
variable {P : Plan l 1} {m n : ℕ} {k : ℤ} {d b : ℝ}
  {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M} {I : Laws M}

theorem onward (hb : 0 < β) (J I : Laws (fine l M)) :
    ‖asDensity (J.out (Cut.whole l M) (show 0 ≤ max (β/1) 0 from le_max_right _ _)) -
      asDensity (I.out (Cut.whole l M) hb.le)‖ ≤ ‖asDensity J - asDensity I‖ := by
  have e : max (β/1) 0 = β := by rw [div_one,max_eq_left hb.le]
  have g := apply_ratio (l:=l) (M:=M) hb.le 1 1 J I
  simp only [one_smul] at g
  simpa only [e] using g

theorem History.compare (h : History P a δ p w s r k n M β C A₀ G I b d) :
    ‖asDensity (observed l 1 k n β M) - asDensity (capLaw s I)‖ ≤ b + d := by
  induction h with
  | bare N hb route => rw [add_zero]; exact le_rfl
  | @step N β C A n G F I b d old B route E W core fiber fit guard hb ih =>
    have e : (l.val:ℝ) * (β/l.val) = β :=
      mul_div_cancel₀ β (by exact_mod_cast l.ne_zero)
    rw [observed,e,← add_assoc]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
      ((onward hb _ (capLaw s I)).trans ih) (one_step guard I hb.le))

#print axioms onward
#print axioms History.compare

end YMCS.Level.PureGuard
