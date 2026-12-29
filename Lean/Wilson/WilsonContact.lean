import WilsonLarge
/-!
# No time-contact mass at a common fixed grid for the actual tilted square pair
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
theorem WindowSetup.all_contact (h : 0 < θ) (lt : θ < 1) (P : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j → Forest.count M ≤ P*(j:ℝ)^3 →
    ∃ H D, 0 < H ∧ ∀ᶠ β : ℝ in atTop, ∀ n : ℕ, 0 < n → I₀ ≤ n →
      ∃ m : CommonHistory S X M ξ Z μ₁ H₁ H D β η n, m.UncutWindow θ := by
  filter_upwards [w.effective h zero_lt_one zero_lt_one P] with j e
  intro M a b
  obtain ⟨H,D,v,x⟩ := e M a b
  refine ⟨H,D,v,?_⟩
  filter_upwards [x] with β f
  intro n pn hi
  obtain ⟨m⟩ := f.2.2.2 n pn
  exact ⟨m,m.uncut_window w f.1 hi lt f.2.1⟩

theorem contact_vanishes {I : Type*} {f : Filter I}
    {L u : I → ℕ} (lt : θ < 1)
    (thin : Tendsto (fun i => (u i:ℝ) / L i) f (𝓝 0)) (c : I → ℕ → ℂ)
    (bound : ∀ᶠ i in f, (∑ j ∈ Finset.range (u i), ‖c i j‖) / L i ≤
      5 * Real.exp θ * tailMass θ (L i) (u i)) :
    Tendsto (fun i => (∑ j ∈ Finset.range (u i), ‖c i j‖) / L i) f (𝓝 0) := by
  have r := (tail_limit lt thin).const_mul (5 * Real.exp θ)
  rw [mul_zero] at r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
    (Eventually.of_forall fun i => div_nonneg (sum_nonneg fun j _ => norm_nonneg _)
      (Nat.cast_nonneg _)) bound

#print axioms WindowSetup.all_contact
#print axioms contact_vanishes
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
