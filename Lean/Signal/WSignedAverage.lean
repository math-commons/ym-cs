import WSignedFour
import WSignalMean
/-! A trial source in the actual common history of the cube. -/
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

variable (op : Late S.setup M H₁ H₂ η β θ I₀ d)
    (hi : I₀ ≤ n) (x : Site (m.record.z 0).grid) (j q : Axis) (a : ℕ)
    (diff : j ≠ q) (size : 0 < a)
    (hj : 2*a ≤ ((m.record.z 0).grid j).val)
    (hq : 2*a ≤ ((m.record.z 0).grid q).val)


open Slot Slot.Signal
open YMCS.Torus.Bridge
open YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
variable {α δ Z₀ : ℝ} {L p₀ : ℕ} {f₁ : Bump}
    (dim : 9 * Fintype.card (Site M) < p₀)
    (shape : ∀ j, ((m.record.z 0).grid j).val = L)
    (small : 0 < δ) (thin : δ < 1/4) (above : 1 ≤ δ^2*L)
    (fraction₀ : 0 < α) (period : 0 < Z₀) (e : δ = cutoff ρ α Z₀)
    (scale : Real.sqrt δ ≤ α/2) (room₀ : 4*α*Z₀ ≤ ρ)
    (floor : α*L/2 ≤ a) (short : 8*a ≤ L) (packing : 3*a*p₀ < L)
    (coupling : (m.record.z 0).coupling ≤ L/Z₀)
    (positive : 0 < f₁.total (m.record.z 0).grid) (box : Signal.Support δ f₁)

include w op hi ht dim shape small thin above fraction₀ period e scale room₀ floor short packing
  coupling positive box in
lemma CommonHistory.source :
    ∃ y : Site (m.record.z 0).grid, signalFloor ρ p₀ ≤ avg2
      (sampleLaw f₁ (m.record.z 0).grid δ) (fun i j =>
        gramAt m.path (y+Signal.ground i) (y+Signal.ground j) 0 1 a) := by
  have plan := Signal.supply m.path (budget_pos S.setup H₁ H₂).le
    (m.active op _ le_rfl _ hi).1 (m.available w op.active hi)
  have v : 9 * Fintype.card (Site (m.record.z n).grid) < p₀ := by rwa [m.record.last]
  exact Signal.mean m.path v S.setup.room.scale (m.fine_pos op) ht S.setup.room.live.le
    plan shape small (by linarith) above fraction₀ period e scale room₀ floor (by omega)
    packing coupling positive box

#print axioms CommonHistory.source


end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
