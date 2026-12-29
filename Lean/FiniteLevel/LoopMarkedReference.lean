import LoopMarkedSteps
import CellReference
/-!
# Full signed reference and marked schedule on the very same terminal history

The trace estimates follow HistoryTrace and CellReference. Recover the marked
transitions before discarding any of the schedule witnesses.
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

def SharedHistory (S : LadderScheme l τ k) (X : Companion) (M : Shape)
    (ξ Z μ₁ H₁ H β : ℝ) (n : ℕ) :=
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
      J.mass/4 ≤ Z₀.re ∧ Z₀.re ≤ 2*J.mass ∧ J.mass/Z₀.re ≤ 4

include ht w₀ z₁ space x₀ h₁ f range in
theorem shared_histories :
    ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j →
    Forest.count M ≤ P*(j:ℝ)^3 →
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ β : ℝ in atTop, ∀ n : ℕ, SharedHistory S X M ξ Z μ₁ H₁ H β n := by
  intro P
  filter_upwards [range P] with j g M m d
  obtain ⟨H,_,pH,_,all⟩ := g M m d
  refine ⟨H,pH,?_⟩
  filter_upwards [all] with β h n
  obtain ⟨z,W,m₀,_,prices,pre,u,I,J,T,plan,_,bal,_,_,_,_,_,ret,_⟩ := h.2 n
  have b : (z 0).coupling = β*l.val^n := by simpa using prices 0 (Nat.zero_le _)
  have e : (z 0).grid = inputGrid l n M := by rw [plan.source_grid,m₀]
  have v := Companion.all_steps pre.1 bal ht w₀ z₁ space S.setup.pos x₀ f pre.2 h₁ plan le_rfl
  have s : 0 ≤ β*l.val^n := mul_nonneg h.1.le (by positivity)
  obtain ⟨eq,p⟩ := Torus.strict_trace (inputGrid l n M) s k
  refine ⟨eq,p,z,u,I,J,T,plan,e,m₀,prices,pre,bal,ret,v,?_⟩
  have r : ‖(original z k).trace‖ = (Torus.Z (inputGrid l n M) (β*l.val^n) k).re := by
    change ‖Torus.Z (z 0).grid (z 0).coupling k‖ = _
    conv_lhs => rw [e,b,eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  obtain ⟨_,j₁,j₂,_⟩ := ret.1
  rw [r] at j₁ j₂
  exact ⟨j₁,j₂,(div_le_iff₀ p).mpr (by linarith only [j₁])⟩

#print axioms shared_histories
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
