import LoopMarkedColdUniform
/-!
# Gauge-saturated Wilson time windows on the selected measured histories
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


open Slot.PairSum

def WindowHistory (S : LadderScheme l τ k) (X : Companion) (M : Shape)
    (ξ Z μ₁ H₁ H₂ H β : ℝ) (n : ℕ) (d : ℕ+) (θ : ℝ) :=
  let p := S.setup
  let Z₀ := Torus.Z (inputGrid l n M) (β*l.val^n) k
  Z₀ = ↑Z₀.re ∧ 0 < Z₀.re ∧
    ∃ (z : ℕ → Level) (u : Ledger z) (I J : Laws (z n).grid)
      (T : Profile (z n).grid) (plan : Schedule (Recorded p.t p.c p.b k u)
        p.s₁ p.s₂ p.R p.K p.t p.c τ (fun _ => p.ε)
        (z 0).grid (z 0).coupling k n (z n) I J T),
      (z 0).grid = inputGrid l n M ∧ (z n).grid = M ∧
      (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
      markedData p S.rate S.bound X n z ∧ u.Balanced p.s₂ p.t p.L p.T n ∧
      CapReturn l p.C₂ p.C₃ H u k n J ∧
      WilsonSteps ξ Z μ₁ H₁ plan ∧
      J.mass/4 ≤ Z₀.re ∧ Z₀.re ≤ 2*J.mass ∧ J.mass/Z₀.re ≤ 4 ∧
      ∃ π₁ : Slot.Plan p.s₁ p.s₂ p.R p.K p.t p.c τ p.ε ξ Z μ₁ H₁ (Slice.rate_pos p.s₂).le
        (z 0).grid (z 0).coupling k n (z n).grid (z n).coupling J.a (Slot.flow plan),
        Available π₁ d 4 (Slot.budget p H₁ H₂) ∧ Tests π₁ d (Slot.budget p H₁ H₂) ∧
        UniformSquares π₁ θ Z₀.re

theorem window_history (d : ℕ+) (h : 2 ≤ l.val)
    (u : Slot.PairSum.Range S.setup.s₂ S.setup.ε (Slot.budget S.setup H₁ H₂)
      β (rateOut S.setup.s₂) d n)
    {θ : ℝ} (lo : 0 < θ) (hi : θ < 1)
    (fr : Cold M S.setup.s₂ S.setup.ε (Slot.budget S.setup H₁ H₂) β (rateOut S.setup.s₂) d θ)
    (h₀ : PanelHistory S X M ξ Z μ₁ H₁ H₂ (Slot.Panel.tagCost d 4) H₃ β n) :
    WindowHistory S X M ξ Z μ₁ H₁ H₂ H₃ β n d θ := by
  obtain ⟨v,p,z,m,I,J,T,plan,e,g,prices,pre,bal,ret,steps,j₁,j₂,j₃,π₁,o⟩ := h₀
  have c : Available π₁ d 4 (Slot.budget S.setup H₁ H₂) :=
    fun j _ C ok u w => o j C ok d 4 (by norm_num) le_rfl u w
  have y : (z n).coupling = β := by simpa using prices n le_rfl
  refine ⟨v,p,z,m,I,J,T,plan,e,g,prices,pre,bal,ret,steps,j₁,j₂,j₃,π₁,c,?_,?_⟩
  · exact tests π₁ (by rw [y]; exact u) (Slice.rate_pos _) (budget_pos _ _ _).le
      S.setup.room.live (YMCS.Marked.XJ.Match.Compatible.chart_small S.setup).le h c
  exact uniform_squares π₁ (by rw [y]; exact u) (Slice.rate_pos _) (budget_pos _ _ _).le
    S.setup.room.live (YMCS.Marked.XJ.Match.Compatible.chart_small S.setup).le h c p j₃
    lo.le hi (by rw [y,g]; exact fr)

#print axioms WindowHistory
#print axioms window_history
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection

