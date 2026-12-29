import WilsonCharges
/-!
# The actual recorded history with both signed costs and all geometric witnesses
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

structure LedgerAt (S : LadderScheme l τ k) (X : Companion) (M : Shape)
    (ξ Z μ₁ H₁ H D β η : ℝ) (n : ℕ) where
  z : ℕ → Level
  u : Ledger z
  I : Laws (z n).grid
  J : Laws (z n).grid
  T : Profile (z n).grid
  plan : Schedule (Recorded S.setup.t S.setup.c S.setup.b k u)
    S.setup.s₁ S.setup.s₂ S.setup.R S.setup.K S.setup.t S.setup.c τ (fun _ => S.setup.ε)
    (z 0).grid (z 0).coupling k n (z n) I J T
  fine : (z 0).grid = inputGrid l n M
  last : (z n).grid = M
  scale : (z n).coupling = β
  prices : ∀ i ≤ n, (z i).coupling = β*l.val^(n-i)
  pre : markedData S.setup S.rate S.bound X n z
  balance : u.Balanced S.setup.s₂ S.setup.t S.setup.L S.setup.T n
  ret : CapReturn l S.setup.C₂ S.setup.C₃ H u k n J
  accepted : Schedule.admits S.setup.r₀ S.setup.r₀ plan
  balls : Schedule.every (BallTest S.setup.C S.setup.c₀ S.setup.t₀) plan
  energy : Schedule.every (Energy S.setup.C₃ S.setup.r S.setup.t S.setup.s₂.r) plan
  steps : WilsonSteps ξ Z μ₁ H₁ plan
  normalization : ℝ
  exactZ : Torus.Z (z 0).grid (z 0).coupling k = ↑normalization
  positive : 0 < normalization
  paid : J.mass / normalization ≤ 4
  exits : Door.AllFailures (unitPrice S.setup H * normalization) (lossRate l η) plan
  tail : ∀ S₀ : ℝ, Slot.PairSum.badMass (exceptional (z n).grid S₀) J.a / normalization ≤
    Real.exp (terminalLog S.setup M D H β S₀)

theorem LedgerAt.input_value (m : LedgerAt S X M ξ Z μ₁ H₁ H₃ D β η n) :
    Torus.Z (inputGrid l n M) (β*l.val^n) k = ↑m.normalization := by
  have a : (m.z 0).coupling = β*l.val^n := by simpa using m.prices 0 (Nat.zero_le _)
  rw [← m.fine,← a,m.exactZ]

#print axioms LedgerAt
#print axioms LedgerAt.input_value
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
