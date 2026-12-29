import WilsonSize
/-!
# Simultaneous contact and deterministic bounds for all squares on a selected history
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


def CommonHistory.AllSides (h : ℕ) (A ε : ℝ) : Prop :=
  ∀ (x : Site (m.record.z 0).grid) (j q : Axis) (a : ℕ), j ≠ q → 0 < a →
    2*a ≤ ((m.record.z 0).grid j).val → 2*a ≤ ((m.record.z 0).grid q).val →
    ‖m.tilted x j q a - 1‖ ≤ ε + A*sideRatio l h n a ^ 2

include w in
theorem CommonHistory.area (op : Late S.setup M H₁ H₂ η β θ I₀ d)
    (hi : I₀ ≤ n) {L ε : ℝ}
    (g : SmallReps S.setup.t S.setup.c (L/h) (exceptional M S₀))
    (s : 0 ≤ ε) (z : ε ≤ 1) (exp : Real.exp θ ≤ 1+ε)
    (e : exitPrice S.setup H₃ η β ≤ ε)
    (t : Real.exp (terminalLog S.setup M D H₃ β S₀) ≤ ε) :
    m.AllSides h (2*areaCharge l (Slot.budget S.setup H₁ H₂) L) (10*ε) := by
  intro x j q a diff size hj hq
  have r := m.from_reps w op hi x j q a diff size hj hq g
  rw [mul_add,area_scale _ _ _ _ _ _ (op.active β le_rfl n hi).2.1.live] at r
  exact r.trans ((by ring : _ = 4*(Real.exp θ-1) + (Real.exp θ+1) *
      (exitPrice S.setup H₃ η β + Real.exp (terminalLog S.setup M D H₃ β S₀)) +
      2*areaCharge l (Slot.budget S.setup H₁ H₂) L * sideRatio l h n a ^ 2).le.trans
        (add_le_add (local_cost s z exp e t) le_rfl))

#print axioms CommonHistory.AllSides
#print axioms CommonHistory.area
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
