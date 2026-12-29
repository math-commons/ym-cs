import LoopMarkedInkColour
/-!
# Every retained contour in one four-entry expansion with a uniform error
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
    (env : Slot.Envelope S.setup.s₂ (rateOut S.setup.s₂) (4*B₀)
      (Slot.budget S.setup H₁ H₂))

include ht in
theorem colour_scheme :
    ∃ Z H₂ L : ℝ, 0 ≤ Z ∧ 0 ≤ H₂ ∧
    ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
    ∃ μ H₁ : ℝ, 0 < μ ∧ 0 ≤ H₁ ∧
    ∀ B₀ : ℝ, 0 ≤ B₀ → ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/4 →
    ∀ P₀ : ℝ → ℝ → Prop, NearZero P₀ →
    ∀ k : ℤ, ∃ (S : LadderScheme l τ k) (X : Companion), P₀ S.setup.s₂.r S.setup.t ∧
    ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j →
    Forest.count M ≤ P*(j:ℝ)^3 →
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ β : ℝ in atTop, ∀ n : ℕ, 0 < n →
      ColourHistory S X M ξ Z μ H₁ H₂ B₀ H β n := by
  obtain ⟨a,Y,w,Z,L,z,all⟩ := guarded_scheme ht
  obtain ⟨H₂,L₂,h₂,buy⟩ := Slot.prepare_funds ht z
  refine ⟨Z,H₂,max L L₂,z,h₂,?_⟩
  intro l o high large
  obtain ⟨u,v⟩ := max_lt_iff.mp large
  obtain ⟨μ,r₀,t₀,st,sl⟩ := all l o high u
  obtain ⟨H₁,pH,links⟩ := st.rows
  obtain ⟨Q,near,got⟩ := buy l o high v μ r₀ st.positive st.room.positive
  refine ⟨μ,H₁,st.positive,pH,?_⟩
  intro B₀ count ξ pos small P₀ cap k
  obtain ⟨S,X,_,_,⟨ok,prep⟩,ready,res,_,range⟩ :=
    sl ξ pos _ (YMCS.Marked.XJ.Match.Compatible.NearZero.both cap near) (Slot.guardBudget l (4*B₀) H₁ H₂)
      (fun _ _ => Slot.tolerance_pos _) k
  obtain ⟨room,c,r⟩ := got S.setup prep
  have en := Slot.funds_of_guard (p:=S.setup) res (mul_nonneg (by norm_num) count) (by omega) c
  refine ⟨S,X,ok,?_⟩
  intro P
  filter_upwards [shared_histories ht w z st small links ready range P] with j h M m b
  obtain ⟨H,ph,a⟩ := h M m b
  refine ⟨H,ph,?_⟩
  filter_upwards [a,late_coupling S.setup] with β y k n hi
  exact coloured ht st ready room r en hi k (y n)

#print axioms colour_scheme
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
