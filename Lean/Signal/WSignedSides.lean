import WSignedSchedule
/-! A positive interval of square fractions at every eligible terminal size. -/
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

include ht w stage area height wide level in
lemma WindowSetup.test_sides :
    ∀ᶠ α : ℝ in 𝓝[>] 0, ∀ᶠ z : ℝ in 𝓝[>] 0, Tested l M h k₀ α z := by
  let p := 9 * Fintype.card (Site M) + 1
  let W := Slot.budget S.setup H₁ H₂
  have hp : 0 < p := Nat.succ_pos _
  obtain ⟨ρ,g,o,v,c,q,t⟩ := choose_strength d (Signal.cost S.setup W) hp
  filter_upwards [side_threshold W S.setup.c d E l h t,small_product 8 zero_lt_one,
    small_product (3*(p:ℝ)) zero_lt_one,self_mem_nhdsWithin] with α u a b e
  exact w.tested ht stage area height wide level (Nat.lt_succ_self _) e a.le
    (show 3*α*p < 1 by linarith only [b]) g o v c q u

include ht w level in
theorem WindowSetup.test_boxes (P : ℝ) :
    ∀ᶠ h : ℕ in atTop, ∀ M : Shape, roomier M (2*h) →
      Forest.count M ≤ P*((2*h:ℕ):ℝ)^3 → (∀ j, (M j).val = 10*h) →
      ∀ᶠ α : ℝ in 𝓝[>] 0, ∀ᶠ z : ℝ in 𝓝[>] 0, Tested l M h k₀ α z := by
  obtain ⟨E,a,range⟩ := w.period
  filter_upwards [range P,eventually_gt_atTop 0] with h v pos
  intro M g s size
  obtain ⟨_,_,_,stage⟩ := v M g s
  exact w.test_sides ht stage a pos size level

#print axioms WindowSetup.test_boxes

end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
