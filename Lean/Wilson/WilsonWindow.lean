import WilsonObservation
/-!
# The common history serves every Wilson panel at the funded angular degree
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
structure WindowSetup (S : LadderScheme l τ k) (X : Companion)
    (ξ Z μ₁ H₁ H₂ η : ℝ) (I : ℕ) (d : ℕ+) : Prop where
  dilation : 2 ≤ l.val
  rates : 0 < η
  funds : Slot.Funds S.setup Z μ₁ H₂
  panels : Slot.Envelope S.setup.s₂ (rateOut S.setup.s₂) (Slot.Panel.tagCost d 4)
    (Slot.budget S.setup H₁ H₂)
  pool : ∀ᶠ β : ℝ in atTop, 1 ≤ β ∧ ∀ γ : ℝ, β ≤ γ → ∀ n : ℕ, I ≤ n →
    Slot.PairSum.Range S.setup.s₂ S.setup.ε (Slot.budget S.setup H₁ H₂) γ
      (rateOut S.setup.s₂) d n
  actual : ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j →
    Forest.count M ≤ P*(j:ℝ)^3 →
    ∃ H D, 0 < H ∧ ∀ᶠ β : ℝ in atTop,
      ∀ n : ℕ, 0 < n → Nonempty (CommonHistory S X M ξ Z μ₁ H₁ H D β η n)

def Active (p : Setup l τ k) (H₁ H₂ β : ℝ) (I : ℕ) (d : ℕ+) :=
  ∀ γ : ℝ, β ≤ γ → ∀ n : ℕ, I ≤ n →
    Slot.PairSum.Range p.s₂ p.ε (Slot.budget p H₁ H₂) γ (rateOut p.s₂) d n

variable {I₀ : ℕ} {d : ℕ+}
    (w : WindowSetup S X ξ Z μ₁ H₁ H₂ η I₀ d)
    (m : CommonHistory S X M ξ Z μ₁ H₁ H₃ D β η n)

include w in
lemma CommonHistory.available (op : Active S.setup H₁ H₂ β I₀ d) (hi : I₀ ≤ n) :
    Available m.path d 4 (Slot.budget S.setup H₁ H₂) := by
  intro j _ C ok u multi
  have r := op β le_rfl n hi
  have a : Slot.Ready S.setup.s₂ S.setup.ε (m.record.z n).coupling := by
    rw [m.record.scale]
    exact r.1
  exact Slot.Panel.all w.funds m.path rfl C ok d w.panels multi r.2.1.live a

include w in
theorem CommonHistory.samples (op : Active S.setup H₁ H₂ β I₀ d) (hi : I₀ ≤ n)
    {θ : ℝ} (lo : 0 ≤ θ) (small : θ < 1)
    (fr : Cold M S.setup.s₂ S.setup.ε (Slot.budget S.setup H₁ H₂) β (rateOut S.setup.s₂) d θ) :
    UniformSquares m.path θ m.record.normalization := by
  exact uniform_squares m.path (by rw [m.record.scale]; exact op β le_rfl n hi)
    (Slice.rate_pos _) (budget_pos _ _ _).le S.setup.room.live
    (YMCS.Marked.XJ.Match.Compatible.chart_small S.setup).le w.dilation (m.available w op hi)
    m.record.positive m.record.paid lo small
    (by rw [m.record.scale,m.record.last]; exact fr)

#print axioms WindowSetup
#print axioms Active
#print axioms CommonHistory.available
#print axioms CommonHistory.samples
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
