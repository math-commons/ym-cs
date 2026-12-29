import LevelCenterBudget
/-!
# One signed terminal estimate and identity field comparisons on the remaining boxes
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
variable {E : ℝ}

lemma Standard.size (hq : Standard Q) (e : Q R) : faces R ≤ 648 := by
  rcases hq with rfl|rfl
  · exact face_boxes e
  exact (eight_faces e).trans (by norm_num)

/-- L and b may depend on the common mesh. E is fixed before choosing the level. -/
structure CenterInput (g : Grid D θ K₀ l.val) (Q : Shape3 → Prop)
    (P : Plan l 1) (a h s δ p w r u₀ : ℝ) (d b₀ : ℕ)
    (ht : 0 < t) (J ρ q : ℝ) (p₀ : PhaseConstants) (E : ℝ)
    (n : ℕ) (Y : Shape3 → ℕ → Record) (L b : ℝ) : Prop where
  shapes : Standard Q
  depth : 0 < n
  history : ∀ R, Q R → ∃ I, Recorded P a h s δ p w r d n (site g.scheme R 0)
    (betaAt g.scheme 0) K₀ I (Y R)
  repair : ∀ R, Q R → LocalRepairs P ht J ρ h u₀ r b₀ K₀ q n (Y R)
  logs : ∀ R, Q R → LocalLogs p₀ K₀ P a h s δ p w r d n (Y R)
  vacuum : ∀ R, Q R → vacuumSize (Y R n) ≤ exp (baseline L b R + slackLog E K₀ / 2)
  signed : exp (baseline L b big - slackLog E K₀) ≤ ‖capTrace s (Y big n)‖

theorem CenterInput.price (c : Buffered P a h s δ p w r u₀ d m)
    (bill : Bill P h b₀ z q) (hJ : 0 ≤ J) (hy : 0 < ρ) (room : h ≤ ρ/2)
    (fund : InnerRates g s r σ u₀ d m b₀ z q (changeCost b₀ t J))
    (cost : p₀.Funded K₀ g.scheme s σ d) (budget : CenterBudget g σ E p₀)
    (data : CenterInput g Q P a h s δ p w r u₀ d b₀ ht J ρ q p₀ E n Y L b) :
    Centered g Q s h σ d n Y (baseline L b) (slackLog E K₀) := by
  refine ⟨data.shapes,?_,budget.room,(baseline_five L b).le,(baseline_eight L b).le,?_,data.signed⟩
  · intro R e
    obtain ⟨I,y₀⟩ := data.history R e
    exact y₀.before_price c bill hJ hy room fund cost (data.shapes.size e)
      (data.repair R e) (data.logs R e)
  intro R e
  obtain ⟨I,y₀⟩ := data.history R e
  have h₁ := y₀.ceiling cost (data.shapes.size e) (data.logs R e)
    (c.choice.inner.trans c.choice.nested) data.depth
  refine h₁.trans ((mul_le_mul_of_nonneg_right (data.vacuum R e) (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  linarith only [budget.overhead]

#print axioms Standard.size
#print axioms CenterInput.price

end YMCS.Level.PureGuard
