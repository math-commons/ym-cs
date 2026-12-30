import WSignedData
import WilsonPeriod
/-! One real plan for the trial, every two-trace comparison and both one-trace means. -/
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

open YMCS.Torus.WilsonLoop.Profile (side ratio_le levelβ)
variable {α δ Z₀ : ℝ} {p₀ k₀ : ℕ} {f₁ : Bump}

variable (stage : ∀ ε : ℝ, 0 < ε → ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∀ᶠ β : ℝ in atTop, ∀ n : ℕ, 0 < n → I₀ ≤ n →
        ∃ m : CommonHistory S X M ξ Z μ₁ H₁ H₃ D β η n, m.RegularSquares h E ε θ)
    (area : 0 < E) (height : 0 < h) (wide : ∀ j, (M j).val = 10*h)
    (level : k = (k₀:ℤ)) (dim : 9 * Fintype.card (Site M) < p₀)

set_option maxHeartbeats 900000 in
include ht w stage area height wide level dim in
theorem WindowSetup.tested (u₀ : 0 < α) (b : 8*α ≤ 1) (e : 3*α*p₀ < 1)
    (p : 0 < ρ) (o : 0 < signalFloor ρ p₀) (a : signalFloor ρ p₀ ≤ 1)
    (c : 3*Signal.cost S.setup (Slot.budget S.setup H₁ H₂)*ρ ≤ 1)
    (q : coefficient d * (3*Signal.cost S.setup (Slot.budget S.setup H₁ H₂)*ρ) ≤ 1)
    (r : goodAngle S.setup (Slot.budget S.setup H₁ H₂)
      (3*Signal.cost S.setup (Slot.budget S.setup H₁ H₂)*ρ) (signalFloor ρ p₀) E d h α) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, Tested l M h k₀ α z := by
  subst k
  have g := coupling_grows height
  filter_upwards [payable d S.setup H₃ w.dilation w.rates height u₀ p o a c q r,
    layout_tail w.dilation height u₀ b e p, g.eventually
      (stage α u₀ (1/2) (by norm_num) (by norm_num)),
    g.eventually (w.late M (localPower_pos l w.rates height u₀ p))]
    with z costs fits plan ready
  obtain ⟨_,t,v⟩ := (fits.and costs).exists
  have thin : cutoff ρ α z < 1/2 := t.thin.trans (by norm_num)
  obtain ⟨f₀,mass,sup⟩ := Signal.window t.positive thin
  refine ⟨_,_,_,f₀,t.positive,thin,(v 1).light,(v 1).strong,mass,?_⟩
  filter_upwards [costs,fits,eventually_gt_atTop 0,eventually_ge_atTop I₀]
    with n fee₀ layout pn ni
  intro total
  obtain ⟨m₀,reg⟩ := plan n pn ni
  have v₀ := m₀.verified ht w ready ni dim wide (fee₀ _) layout reg.1 area height rfl total sup
  exact v₀.trial wide layout sup

#print axioms WindowSetup.tested

end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
