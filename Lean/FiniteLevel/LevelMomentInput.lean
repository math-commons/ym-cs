import LevelMomentCompare
/-!
# Central-cube comparison from one-sided growth and a disk test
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
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}
variable {m d n₀ j b₀ : ℕ} {v w p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

/-- L and b may depend on the common mesh. E is fixed before choosing the level. -/
structure LinkInput (γ : Grid D₀ θ k l.val) (Q : Shape3 → Prop)
    (P : Plan l 1) (a h s δ p w r u₀ : ℝ) (d b₀ : ℕ)
    (ht : 0 < t) (J ρ q : ℝ) (p₀ : PhaseConstants) (E : ℝ)
    (n : ℕ) (Y : Shape3 → ℕ → Record) (L b : ℝ) : Prop where
  shapes : Standard Q
  depth : 0 < n
  history : ∀ R, Q R → ∃ I, Recorded P a h s δ p w r d n (site γ.scheme R 0)
    (betaAt γ.scheme 0) k I (Y R)
  real : ∀ R, Q R → Outputs P ht J ρ h u₀ s r b₀ k q p₀.C n (Y R)
  logs : ∀ R, Q R → LocalDisks p₀ k P a h s δ p w r d n (Y R)
  vacuum : ∀ R, Q R → vacuumSize (Y R n) ≤ exp (baseline L b R + slackLog E k / 2)
  signed : exp (baseline L b big - slackLog E k) ≤ ‖capTrace s (Y big n)‖

theorem LinkInput.price (c : Buffered P a h s δ p w r u₀ d m)
    (bill : Bill P h b₀ z q) (rates : ComparisonRates P h ρ J η p₀) (ready : Ready γ h η p₀)
    (fund : InnerRates γ s r σ u₀ d m b₀ z q (changeCost b₀ t J))
    (cost : p₀.Funded k γ.scheme s σ d) (budget : CenterBudget γ σ E p₀)
    (data : LinkInput γ Q P a h s δ p w r u₀ d b₀ ht J ρ q p₀ E n Y L b) :
    Centered γ Q s h σ d n Y (baseline L b) (slackLog E k) := by
  refine ⟨data.shapes,?_,budget.room,(baseline_five L b).le,(baseline_eight L b).le,?_,data.signed⟩
  · intro R e
    obtain ⟨I,y₀⟩ := data.history R e
    exact (y₀.compare_outputs c bill rates ready fund cost (data.shapes.size e)
      (data.real R e) (data.logs R e)).1
  intro R e
  obtain ⟨I,y₀⟩ := data.history R e
  have h₁ := (y₀.compare_outputs c bill rates ready fund cost (data.shapes.size e)
    (data.real R e) (data.logs R e)).2 data.depth
  refine h₁.trans ((mul_le_mul_of_nonneg_right (data.vacuum R e) (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  linarith only [budget.overhead]

#print axioms LinkInput.price

end YMCS.Level.PureGuard
