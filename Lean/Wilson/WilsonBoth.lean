import WilsonNarrow
/-!
# Joint calibration at a smaller threshold while retaining the original history tests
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




structure Paired (S : LadderScheme l τ k) (X : Companion) (h : ℕ) (r η : ℝ) : Prop where
  high : S.setup.m ≤ h
  small : 0 < r
  le : r ≤ S.setup.r₀
  price : 0 < η
  tunnel : Slot.PairSum.Tunnel l S.setup.t S.setup.c S.setup.r₀ r h
  returns : ∀ P : ℝ, 0 < P → ∀ᶠ β : ℝ in atTop,
    Forest.ReturnRange l τ r r k h P η β
  histories : ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j →
    Forest.count M ≤ P*(j:ℝ)^3 → FixedAlong S.setup (Listed S.setup S.rate S.bound X) M

include ht in
theorem paired {P : ℝ} {H₀ : ℕ} (hl : 32 ≤ l.val)
    (u : WithFibers X S.setup S.rate S.bound P H₀) :
    ∃ h r η, Paired S X h r η := by
  let p := S.setup
  obtain ⟨m,r,a,b,c⟩ := Slot.PairSum.tunnel l p.pos p.room.live p.small
  let h : ℕ+ := ⟨p.m + m + 58, by omega⟩
  have high : p.m ≤ h.val := by unfold h; simp; omega
  have v : 58 ≤ h.val := by unfold h; simp
  obtain ⟨K,μ,pay⟩ := S.budget
  obtain ⟨w,g⟩ := carry_tests a b u
  obtain ⟨η,y,t,_⟩ := g.calibrate (p:=lowerSetup p r a b) (m:=h) hl ht pay high v
  refine ⟨h.val,r,η,high,a,b,y,?_,t.2,t.mass_along (S₀:=lowerSetup p r a b) (by omega) ht y high w⟩
  exact fun M large => c M (fun i => (show m ≤ h.val by unfold h; simp; omega).trans (large i))

#print axioms Paired
#print axioms paired
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
