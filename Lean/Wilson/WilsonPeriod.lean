import WilsonUniform
/-!
# At every fixed integer level the area coefficient is uniform in all terminal grids
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Selection
open YMCS.Descent YMCS.Torus.Vacuum
open Slice Slice.Continuation Combined Combined.Axial RegularCover
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)

open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}


variable {z₀ : ℕ → Level} {book : Ledger z₀} {i : ℕ}
  {v : Level} {I J : Laws v.grid} {T' : Profile v.grid}


open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
open Stable
open Forest.Fold (roomier)
variable {ξ Z μ₁ H₁ r₀ t₀ : ℝ} {Y : Axis → Series Smoothing.Index}
    (ht : 0 < τ) (w₀ : WallDisk a Y) (z₁ : 0 ≤ Z)
    (space : StageRange l τ Z μ₁ a r₀ t₀) (x₀ : ξ ≤ 1/4)
    (h₁ : Offered l τ Z μ₁ H₁) {S : LadderScheme l τ k} {X : Companion}
    (f : X.ready S.setup.s₁ S.setup.s₂ S.setup.t a ξ r₀ t₀)
    (range : MarkedRange S X)


variable {B₀ H₂ β H₃ : ℝ}
    (room : Slot.Funds S.setup Z μ₁ H₂)
    (rt : rateOut S.setup.s₂ ≤ r₀)
    (env : Slot.Envelope S.setup.s₂ (rateOut S.setup.s₂) B₀
      (Slot.budget S.setup H₁ H₂))



variable {h : ℕ} {r η H₄ d₀ S₀ d₁ F₀ : ℝ} {bgt : Comparison.Budget}

open Slot.PairSum
variable {I₀ : ℕ} {d : ℕ+} {θ : ℝ}
    (w : WindowSetup S X ξ Z μ₁ H₁ H₂ η I₀ d)
    (m : CommonHistory S X M ξ Z μ₁ H₁ H₃ D β η n)


include w in
theorem WindowSetup.period :
    ∃ A : ℝ, 0 < A ∧ ∀ P : ℝ, ∀ᶠ h : ℕ in atTop, ∀ M : Shape, roomier M (2*h) →
      Forest.count M ≤ P*((2*h:ℕ):ℝ)^3 →
      ∃ H D, 0 < H ∧ ∀ ε : ℝ, 0 < ε → ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∀ᶠ β : ℝ in atTop, ∀ n : ℕ, 0 < n → I₀ ≤ n →
        ∃ m : CommonHistory S X M ξ Z μ₁ H₁ H D β η n, m.RegularSquares h A ε θ := by
  obtain ⟨L,L₀,p,q,u⟩ := ball_reps S.setup
  have bpos := budget_pos S.setup H₁ H₂
  refine ⟨2*areaCharge l (Slot.budget S.setup H₁ H₂) L,by unfold areaCharge; positivity,?_⟩
  intro P
  obtain ⟨j,w₀⟩ := eventually_atTop.1 (w.actual P)
  filter_upwards [u,eventually_ge_atTop j,eventually_ge_atTop 1] with h y hh one
  intro M m a
  obtain ⟨H,D,t,r⟩ := w₀ (2*h) (by omega) M m a
  refine ⟨H,D,t,?_⟩
  intro ε f θ g k
  let e := min 1 (ε/10)
  have pos : 0 < e := by unfold e; positivity
  have exp : 0 < Real.log (1+e) := Real.log_pos (by linarith)
  have hot : 0 < coldBand h L₀ := by unfold coldBand; positivity
  filter_upwards [r,w.late M g,w.late M exp,exit_small S.setup H w.rates pos,
    terminal_small S.setup M D H hot pos] with β z i c s f₀
  intro n pn hi
  obtain ⟨m₁⟩ := z n pn
  have le : e ≤ 1 := min_le_left _ _
  have ar := m₁.area w c hi (y M m) pos.le le (Real.exp_log (by positivity)).le s f₀
  refine ⟨m₁,m₁.regular w i hi k ?_ (s.trans le)⟩
  intro x j q a d a₀ j₀ q₀
  exact (ar x j q a d a₀ j₀ q₀).trans (add_le_add
    (by linarith only [show e ≤ ε/10 from min_le_right _ _]) le_rfl)

#print axioms WindowSetup.period
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
