import WilsonLedger
/-!
# The common signed Wilson history produced by the recalibrated range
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


include ht w₀ z₁ space x₀ h₁ f in
theorem keep (hl : 2 ≤ l.val) (pair : Paired S X h r η)
    (op : Prepared S.setup M h r η D F₀ β bgt)
    (track : Tracked S X M H₃ D β n) (hi : 0 < n) :
    Nonempty (LedgerAt S X M ξ Z μ₁ H₁ H₃ D β η n) := by
  obtain ⟨z,W,m₀,be,prices,⟨pre,tests⟩,u,I,J,T,plan,_,bal,_,_,loc,en,_,ret,_⟩ := track
  have e : (z 0).grid = inputGrid l n M := by rw [plan.source_grid,m₀]
  have v := Companion.all_steps pre.1 bal ht w₀ z₁ space S.setup.pos x₀ f pre.2 h₁ plan le_rfl
  have tall : Tall S.setup.m (z n).grid := by
    rw [m₀]
    exact fun j => pair.high.trans (op.tall j)
  obtain ⟨admit₀,balls⟩ := tests tall u I J T plan bal loc
  have ball := balls _ le_rfl
  have q := op.tuned
  unfold Tuned at q
  have live (i : ℕ) (g : i ≤ n) : 0 ≤ (z i).coupling := by
    rw [prices i g]
    exact mul_nonneg q.admissible.low.le (by positivity)
  have op' : Prepared S.setup (z n).grid h r η D F₀ (z n).coupling bgt := by
    rw [m₀,be]
    exact op
  have paid := all_exits ht plan op' bal ret en ball hl pair.le pair.small pair.tunnel admit₀
    (fun i k => live i k.le)
  have last := terminal_normalized plan op' bal ret en ball hi
  obtain ⟨eq,p⟩ := Torus.strict_trace (z 0).grid (live 0 (Nat.zero_le _)) k
  let V := (Torus.Z (z 0).grid (z 0).coupling k).re
  have a : ‖(original z k).trace‖ = V := by
    change ‖Torus.Z (z 0).grid (z 0).coupling k‖ = V
    rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  rw [a] at paid last
  refine ⟨⟨z,u,I,J,T,plan,e,m₀,be,prices,pre,bal,ret,admit₀,ball,en,v,V,eq,p,?_,paid,?_⟩⟩
  · have b := ret.1.2.1
    rw [a] at b
    exact (div_le_iff₀ p).mpr (by change J.mass/4 ≤ V at b; change J.mass ≤ 4*V; linarith only [b])
  rw [← m₀,← be]
  exact last

#print axioms keep
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
