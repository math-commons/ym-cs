import WilsonLinear
/-!
# Producing the terminal ball for every sufficiently large bounded-aspect period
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


theorem ball_reps (p : Setup l τ k) :
    ∃ L L₀ : ℝ, 0 < L ∧ 0 < L₀ ∧ ∀ᶠ h : ℕ in atTop, ∀ M : Shape, roomier M (2*h) →
      SmallReps p.t p.c (L/h) (exceptional M (coldBand h L₀)) := by
  obtain ⟨K,r,a,b,op⟩ := small_angle_bound
  obtain ⟨L₀,C,c,d,f⟩ := GaugeCover.small_gauge
  let L := K*C/(p.t/2)
  have z := p.pos
  have v : 0 < L := by unfold L; positivity
  refine ⟨L,L₀,v,c,?_⟩
  have y := p.room.live
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (C/r)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (L/p.c))]
    with h u i j
  intro M m V _ e
  have h₀ : 0 < (h:ℝ) := by positivity
  have height : Forest.Tall (8*h) M := fun z => by have := m z; omega
  have cost : YMCS.Torus.energy V ≤ coldBand h L₀ := le_of_not_gt e
  obtain ⟨g,o⟩ := f h u M height _ (band_fits u c)
    V (face_small (mul_le_mul_of_nonneg_left cost zero_le_two))
  have s : C/h ≤ r := (div_le_iff₀ h₀).mpr (by rw [mul_comm]; exact (div_le_iff₀ b).mp i)
  have t : L/h ≤ p.c := (div_le_iff₀ h₀).mpr (by rw [mul_comm]; exact (div_le_iff₀ y).mp j)
  obtain ⟨v₀,o₁,o₂⟩ := linear_inscribed op a z s (by positivity) o
  have β : ‖v₀‖ ≤ L/h := o₁.trans_eq (by unfold L; ring)
  exact ⟨g,v₀,β.trans t,o₂.symm,β⟩

#print axioms ball_reps
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
