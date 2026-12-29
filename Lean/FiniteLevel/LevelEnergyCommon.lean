import LevelEnergyBox
/-!
# Common thermal constants and the fine-to-terminal comparison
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

variable {w ξ D₁ τ : ℝ}
namespace Joint
open Tent
variable {L₀ : ℝ}
structure Setup (γ : Grid D₀ θ k l.val) (P : Plan l 1) (a h s δ p w r u₀ : ℝ)
    (d m : ℕ) (L z t J ρ η ξ σ : ℝ) (p₀ : PhaseConstants) (D₁ τ E : ℝ) : Prop where
  ratio : Ratio D₁
  slope : 0 < τ
  room : 8*τ^2 ≤ p₀.K
  moves : MovesAt P L h u₀ r
  wide : patchPeriod r L ≤ γ.scheme.H
  cuts : Buffered P a h s δ p w r u₀ d m
  nest : s ≤ outer u₀
  bill : Bill P h (patchCount r L) z (patchPrize r)
  rates : Rates P h ρ J t η ξ p₀
  ready : Ready γ h η p₀
  safe : Protected γ t
  funds : InnerRates γ s r σ u₀ d m (patchCount r L) z (patchPrize r)
    (changeCost (patchCount r L) t J)
  out : p₀.Funded k γ.scheme s σ d
  input : p₀.Funded k γ.scheme r σ (d+1)
  budget : CenterBudget γ σ E p₀

theorem Setup.one_shape (src : Setup γ P a h s δ p w r u₀ d m L₀ z t J ρ η ξ σ p₀ D₁ τ E)
    (data : Input γ Q P a h s δ p w r d ht J ρ p₀ D₁ τ E n Y L b)
    (init : Initial p₀ γ u₀ n) (R : Shape3) (ok : Q R) :
    BeforePrice γ R s h σ d n (Y R) ∧
      capMass s (Y R n) ≤ vacuumSize (Y R n) * exp (p₀.C * (216*(γ.scheme.H:ℝ)^3)) := by
  obtain ⟨I,f⟩ := data.history R ok
  have sz := data.shapes.size ok
  have rows := data.real R ok
  have out := (rows.anchors src.moves src.wide f).outputs src.cuts src.rates src.safe src.funds.height f
  have links (i) (hi : i < n) : Links p₀ (outer u₀) (Y R i) := by
    by_cases h₀ : i = 0
    · rw [h₀,f.1]
      exact init R sz
    exact input_links rows src.cuts src.nest src.rates src.safe src.ready src.funds.height
      src.out sz f (Nat.pos_of_ne_zero h₀) hi.le
  have ph := (data.lift R ok).phases src.ratio src.slope src.room src.cuts src.nest
    src.funds src.out src.input f sz links
  have e := compare src.cuts src.bill src.rates.base src.ready src.funds src.out sz f out ph
  exact ⟨e.1,e.2 data.depth⟩

#print axioms Setup.one_shape

end Joint

end YMCS.Level.PureGuard
