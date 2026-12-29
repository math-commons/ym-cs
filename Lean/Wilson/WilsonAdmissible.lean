import WilsonLengths
/-!
# A common late range for the discounted failure estimate and the contact test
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


structure Late (p : Setup l τ k) (M : Shape) (H₁ H₂ η β θ : ℝ) (I₀ : ℕ) (d : ℕ+) : Prop where
  live : 0 ≤ θ
  time : 1 ≤ β
  active : Active p H₁ H₂ β I₀ d
  whole : Slot.PairSum.Whole M p.s₂ p.ε (Slot.budget p H₁ H₂) β (rateOut p.s₂) d I₀ θ
  step : 1+θ ≤ lossRate l η * β

include w in
lemma WindowSetup.late (M : Shape) (u : 0 < θ) :
    ∀ᶠ β : ℝ in atTop, Late S.setup M H₁ H₂ η β θ I₀ d := by
  have y := loss_positive l w.rates
  filter_upwards [w.pool,late_whole M S.setup.s₂ S.setup.ε
    (Slot.budget S.setup H₁ H₂) (rateOut S.setup.s₂) d I₀ u,
    eventually_ge_atTop ((1+θ)/lossRate l η)] with β f b h
  exact ⟨u.le,f.1,f.2,b,(div_le_iff₀' y).mp h⟩

def exitPrice (p : Setup l τ k) (H η β : ℝ) :=
  unitPrice p H * Real.exp (-(lossRate l η * β))

lemma unitPrice_pos (p : Setup l τ k) (H : ℝ) : 0 < unitPrice p H := Real.exp_pos _

include w in
theorem CommonHistory.accrued_bound (op : Late S.setup M H₁ H₂ η β θ I₀ d)
    {s : ℝ} (u : s ≤ θ) :
    accrued s m.path / m.record.normalization ≤ exitPrice S.setup H₃ η β := by
  have p := m.record.positive
  have v : 0 < (m.record.z n).coupling := by rw [m.record.scale]; exact zero_lt_one.trans_le op.time
  have b : 1+s ≤ lossRate l η * (m.record.z n).coupling := by
    rw [m.record.scale]
    exact (add_le_add le_rfl u).trans op.step
  have r := cost_decay m.path (mul_nonneg (unitPrice_pos _ _).le p.le)
    (loss_positive _ w.rates).le w.dilation v b m.fails
  rw [div_le_iff₀ p,exitPrice]
  exact r.trans_eq (by rw [m.record.scale]; ring)

#print axioms WindowSetup.late
#print axioms exitPrice
#print axioms CommonHistory.accrued_bound
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
