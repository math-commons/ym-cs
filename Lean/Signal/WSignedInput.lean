import WSignedAverage
import WSignedPack
/-! All inputs for the finite trial on the exact refinement lattice. -/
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

open YMCS.Torus.WilsonLoop.Profile (side ratio_le)
variable {α δ Z₀ : ℝ} {L p₀ : ℕ} {f₁ : Bump}
    (dim : 9 * Fintype.card (Site M) < p₀)
    (wide : ∀ j, (M j).val = 10*h)
    (bill : Prices S.setup (Slot.budget S.setup H₁ H₂) η H₃ β θ (tolerance E α) δ
      (signalFloor ρ p₀) B C d n (gridSize l h n) (side l h (10*α) n))
    (lay : Layout p₀ (side l h (10*α) n) (gridSize l h n) ρ α Z₀ δ)
    (single : m.AllSides h E α)
    (area : 0 < E) (height : 0 < h) (couple : β = 10*h/Z₀)

def Verified (N : Shape) (β : ℝ) (k : ℤ) (a : ℕ) (δ A B : ℝ) (f : Bump) :=
  ∃ (Q : Site N → Site N → ℝ) (o : Site N),
    PairTest N β k a δ A B Q ∧
    A ≤ avg2 (sampleLaw f N δ) (fun i j => Q (o+Signal.ground i) (o+Signal.ground j))

set_option maxHeartbeats 900000 in
include w op hi ht dim wide bill lay single area height couple in
lemma CommonHistory.verified (positive : 0 < f₁.total (lattice l M n)) (box : Signal.Support δ f₁) :
    Verified (lattice l M n) (β*l.val^n) k (side l h (10*α) n) δ (signalFloor ρ p₀) B f₁ := by
  have shape (i : Axis) : ((m.record.z 0).grid i).val = gridSize l h n := by
    rw [m.shape,lattice_length,wide,gridSize]
  have c : (m.record.z 0).coupling ≤ gridSize l h n / Z₀ := by rw [m.base,couple,grid_price]
  rw [← m.shape] at positive ⊢
  rw [← m.base]
  obtain ⟨o,b⟩ := m.source ht w op hi _ dim shape lay.positive lay.thin lay.above lay.fraction
    lay.period lay.model lay.scale lay.stack lay.floor lay.short lay.packing c positive box
  refine ⟨fun x y => gramAt m.path x y 0 1 (side l h (10*α) n),o,?_,b⟩
  have sh (j : Axis) : 2*side l h (10*α) n ≤ ((m.record.z 0).grid j).val := by
    rw [shape]
    have := lay.short
    omega
  refine m.four w op hi _ lay.size (ε:=tolerance E α) (C:=C) (by rw [shape];exact bill)
    ?_ (sh 0) (sh 1)
  intro x
  refine (single x 0 1 _ (by decide) lay.size (sh 0) (sh 1)).trans ?_
  have t := ratio_le l (mul_pos (show (0:ℝ) < 10 by norm_num) lay.fraction) height n
  have v : 0 ≤ sideRatio l h n (side l h (10*α) n) := by unfold sideRatio;positivity
  unfold Signal.tolerance
  gcongr

#print axioms CommonHistory.verified

end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
