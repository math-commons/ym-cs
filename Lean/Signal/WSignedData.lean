import WSignedInput
import WSignalTrial
import WModeVisible
/-! A usable sequence of finite certificates at a fixed, strictly positive circumference. -/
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

def Tested (l : ℕ+) (M : Shape) (h k : ℕ) (α z : ℝ) :=
  ∃ (δ A B : ℝ) (f : Bump), 0 < δ ∧ δ < 1/2 ∧ 0 ≤ B ∧ 128*B < A ∧ 0 < f.mass ∧
    ∀ᶠ n in atTop, 0 < f.total (lattice l M n) →
      ∃ Q, Momentum.Trial (lattice l M n) (levelβ l (10*h/z) n) k
        (side l h (10*α) n) f δ A B Q

lemma Verified.trial
    (v : Verified (lattice l M n) (levelβ l (10*h/Z₀) n) (k₀:ℤ) (side l h (10*α) n)
      δ A B f₁)
    (wide : ∀ j, (M j).val = 10*h)
    (lay : Layout p₀ (side l h (10*α) n) (gridSize l h n) ρ α Z₀ δ)
    (box : Signal.Support δ f₁) :
    ∃ Q, Momentum.Trial (lattice l M n) (levelβ l (10*h/Z₀) n) k₀
      (side l h (10*α) n) f₁ δ A B Q := by
  obtain ⟨Q,o,g,r⟩ := v
  exact ⟨_,assembleTrial o Q (fun i => by rw [lattice_length,wide,gridSize]) lay.short
    lay.positive lay.thin box r g⟩

#print axioms Verified.trial

end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
