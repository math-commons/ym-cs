import WilsonThreshold
/-!
# A fixed terminal grid supporting all depths of the same unmarked calibration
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


structure Prepared (p : Setup l τ k) (M : Shape) (h : ℕ) (r η D F₀ β : ℝ)
    (q : Comparison.Budget) : Prop where
  tall : Tall h M
  price : Forest.Prices p.c₀ D
  periods : Periods p.C₃ p.r p.t p.s₂.r (1/8) M
  returns : ∀ B ≥ F₀, Forest.ReturnRange l τ r r k h (Forest.count M) η B
  above : F₀ ≤ β
  tuned : Tuned p M D η β q

def Tracked (S : LadderScheme l τ k) (X : Companion)
    (M : Shape) (H D β : ℝ) (n : ℕ) :=
  let p := S.setup
  ∃ (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))),
    (z n).grid = M ∧ (z n).coupling = β ∧
    (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
    Listed p S.rate S.bound X n z ∧
    MassAt p.s₁ p.s₂ p.R p.K p.t p.a p.b p.c p.r p.d τ p.L p.T p.C₂ p.C₃ k
      n z W (fun _ => p.ε) H p.C p.t₀ D

theorem Paired.ranges (u : Paired S X h r η) (hl : 2 ≤ l.val) (P : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j → Forest.count M ≤ P*(j:ℝ)^3 →
    ∃ H D F₀, 0 < H ∧ ∀ᶠ β : ℝ in atTop, ∃ q,
      Prepared S.setup M h r η D F₀ β q ∧
      ∀ n, Tracked S X M H D β n := by
  let p := S.setup
  filter_upwards [u.histories P, ready_shape P p.C₃ p.T p.r p.t p.s₂.disk.data.pos,
    eventually_ge_atTop h] with j histories cost a M wide bound
  obtain ⟨H,D,b,pr,t⟩ := histories M wide bound
  obtain ⟨F,o⟩ := eventually_atTop.1 (u.returns _ (Forest.count_pos M))
  have high : Tall h M := by
    intro i
    have e := wide i
    omega
  refine ⟨H,D,F,b,?_⟩
  filter_upwards [t,late_tuning p M hl u.price pr,eventually_ge_atTop F] with β actual tune above
  obtain ⟨q,y⟩ := tune
  exact ⟨q,⟨high,pr,(cost M wide bound).1,o,above,y⟩,actual.2⟩

#print axioms Prepared
#print axioms Tracked
#print axioms Paired.ranges
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
