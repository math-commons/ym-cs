import WilsonLagWindow
/-!
# Decay of normalized rejection and terminal tails at fixed grid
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


lemma exit_small (p : Setup l τ k) (H : ℝ) (h : 0 < η) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, exitPrice p H η β ≤ ε := by
  have r := loss_positive l h
  filter_upwards [eventually_ge_atTop ((offsetPrice p H - Real.log ε) / lossRate l η)] with β x
  rw [exitPrice,unitPrice,← Real.exp_add,← Real.le_log_iff_exp_le e]
  linarith only [(div_le_iff₀' r).mp x]

lemma scaled_term (B q : ℝ) (u : 1 ≤ β) : B * (q / β^3) * β ≤ |B*q| := by
  have x := zero_lt_one.trans_le u
  have h : 1 ≤ β^2 := one_le_pow₀ u
  have k : B * (q / β^3) * β = (B*q) / β^2 := by field_simp
  rw [k,div_le_iff₀ (by positivity)]
  exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h)

theorem terminal_small (p : Setup l τ k) (M : Shape) (D H : ℝ)
    (s : 0 < S₀) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, Real.exp (terminalLog p M D H β S₀) ≤ ε := by
  let X := gradient (response p) p.t₀ (grading p D)
  let N := Forest.count M
  let T := Forest.slope p.C 0 D
  let A := 2*offsetPrice p H + 2*|X*N| + T*N - 2*Real.log ε
  filter_upwards [Forest.log_threshold A (mul_pos p.power s),eventually_ge_atTop 1]
    with β y h
  rw [← Real.le_log_iff_exp_le e,terminalLog,Forest.treePrice]
  change offsetPrice p H + X * (N / β^3) * β -
    (p.t₀*β*S₀ - (T*N+9/2*Real.log β))/2 ≤ Real.log ε
  unfold A at y
  linarith only [y,scaled_term X N h,Real.log_nonneg h]

#print axioms exit_small
#print axioms scaled_term
#print axioms terminal_small
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
