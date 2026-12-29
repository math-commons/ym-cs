import WilsonIntrinsicBound
/-!
# Writing the fine shape and mean-normalized estimates without schedule data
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


def lattice (l : ℕ+) (M : Shape) (n : ℕ) : Shape := fun i => M i * l^n

lemma lattice_length (l : ℕ+) (M : Shape) (n : ℕ) (i : Axis) :
    (lattice l M n i).val = (M i).val * l.val^n := by simp [lattice]

theorem CommonHistory.shape :
    (m.record.z 0).grid = lattice l M n := by
  funext i
  apply Subtype.ext
  change ((m.record.z 0).grid i).val = (lattice l M n i).val
  rw [Slot.PairSum.steps m.path i,m.record.last,lattice_length]

theorem CommonHistory.base :
    (m.record.z 0).coupling = β * l.val ^ n := by
  rw [m.record.prices 0 (Nat.zero_le _),Nat.sub_zero]

def LagBound (β : ℝ) (k : ℤ) (x : Site N) (a : ℕ) (j q z : Axis) (θ : ℝ) :=
  shapeMean β k (squareLoop x j q a) ≠ 0 ∧
  ∀ (rev : Bool) (u : ℕ), 2*u ≤ (N z).val →
    ‖relative β k (squareLoop x j q a)
      (squareLoop (lagSite x z rev u) j q a)‖ ≤
      20*Real.exp θ * zoom (N z).val u ^ θ

def Raw (N : Shape) (β : ℝ) (k : ℤ) (a : ℕ) (θ : ℝ) :=
  ∀ (x : Site N) (j q : Axis), j ≠ q → 2*a ≤ (N j).val → 2*a ≤ (N q).val →
  ∀ z : Axis, z ≠ j → z ≠ q → LagBound β k x a j q z θ

theorem CommonHistory.raw {A ε : ℝ} (a : ℕ) (size : 0 < a)
    (reg : m.RegularSquares h A ε θ) (short : ε + A*sideRatio l h n a ^ 2 ≤ 1/2) :
    Raw (lattice l M n) (β * l.val ^ n) k a θ := by
  rw [← m.shape,← m.base]
  intro x j q diff hj hq z sj sq
  exact ⟨m.nonvanishing x j q a diff size hj hq reg short, fun rev u half =>
    m.relative_bound x j q a diff size hj hq z sj sq rev u half reg short⟩

#print axioms lattice_length
#print axioms CommonHistory.shape
#print axioms CommonHistory.base
#print axioms LagBound
#print axioms Raw
#print axioms CommonHistory.raw
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
