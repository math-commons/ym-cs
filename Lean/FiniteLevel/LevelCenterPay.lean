import LevelCenterReady
/-!
# A single signed lower bound prices all five or eight terminal traces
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
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}
variable {u₀ : ℝ} {b₁ : ℕ}
variable {B : Schedule} {F : Logs} {L H : ℝ}
variable {p₀ : PhaseConstants} {ρ J : ℝ} {ht : 0 < t} {Q : Shape3 → Prop}
variable {Y : Shape3 → ℕ → Record}

structure Centered (g : Grid D θ K₀ l.val) (Q : Shape3 → Prop) (s h σ : ℝ)
    (d n : ℕ) (Y : Shape3 → ℕ → Record) (F : Logs) (H : ℝ) : Prop where
  shapes : Standard Q
  row : ∀ R, Q R → BeforePrice g R s h σ d n (Y R)
  margin : Margin H (speed g σ)
  five : deficit F ≤ 0
  eight : coverCost F ≤ 0
  ceiling : ∀ R, Q R → capMass s (Y R n) ≤ exp (F R + H)
  center : exp (F big - H) ≤ ‖capTrace s (Y big n)‖

theorem Centered.floor (u : Centered g Q s h σ d n Y F H) (e : Q R) :
    F R - 79*(2*H) ≤ g.scheme.logs K₀ n R := by
  apply u.shapes.lower _ _ _ u.five u.eight _ e
  · intro S hs
    have high := u.margin.high (u.ceiling S hs) (cap_bound _ _) (u.row S hs).comparison
    rw [Level.logs,← exp_le_exp,Real.exp_log (norm_pos_iff.mpr (genuine_ne _ _ _ _))]
    exact high
  have eq := u.shapes.center
  have y₀ : F big - 159*H ≤ F big - 2*H := by linarith only [u.margin.one]
  rw [Level.logs,← exp_le_exp,Real.exp_log (norm_pos_iff.mpr (genuine_ne _ _ _ _))]
  exact u.margin.low (u.ceiling big eq) (u.row big eq).comparison y₀
    (by rw [show F big - 2*H + H = F big - H by ring]; exact u.center)

theorem Centered.checked (u : Centered g Q s h σ d n Y F H) (e : Q R) :
    Checked g R s h σ d n (Y R) := by
  have v := u.row R e
  have i₀ := exp_le_exp.mpr (u.floor e)
  rw [Level.logs,Real.exp_log (norm_pos_iff.mpr (genuine_ne _ _ _ _))] at i₀
  apply v.close
  rw [PriceAt,v.endGrid.2]
  exact u.margin.price (u.ceiling R e) v.comparison i₀

#print axioms Centered.floor
#print axioms Centered.checked

end YMCS.Level.PureGuard
