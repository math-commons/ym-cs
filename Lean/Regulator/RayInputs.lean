import ShortAll
import MaskPressure
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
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
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

variable {ι : Type*} {L : Filter ι} {s : ι → ℝ} {depth : ι → ℕ} {h : ℕ}

open ShortTrace (Settles Below adjusted traceAt normalized)
variable {H₀ : ℝ → ℝ} {v r : ℕ}

/-- Select the prices before comparing any two grids. -/
def Charges (p : Setup l τ k) (γ D D' V d : ℝ) (H₀ : ℝ → ℝ) :=
  0 < V ∧ 0 < d ∧ Along p (p.dataAt γ D) ∧
  ∀ a : ℝ, 0 < a → ∃ σ : ℝ, 0 < σ ∧
    ∀ᶠ F : ℝ in atTop, ValidAt p γ D D' (H₀ a) V d a σ F

lemma CapControl.charges (c : CapControl p γ D D' V d) :
    ∃ H₀, Charges p γ D D' V d H₀ := by
  obtain ⟨v,d,b,x⟩ := c
  choose! H₀ h using x
  exact ⟨H₀,v,d,b,h⟩

def zoom (l : ℕ+) (s : ι → ℝ) (h : ℕ) := fun i => s i*l.val^h
def left (depth : ι → ℕ) (h : ℕ) := fun i => depth i-h
def initial (l : ℕ+) (s : ι → ℝ) (depth : ι → ℕ) := fun i => s i*l.val^(depth i)

def FitsAt (l : ℕ+) (B V : ℝ) (h : ℕ) (M : Shape) :=
  count M < V * (B*l.val^h)^3

def roomAt (l : ℕ+) (B : ℝ) (h : ℕ) := 1 / (2*(B*l.val^h))

/-- The remaining unmarked input for one sequence of mesh sizes.
Every integral in this test is on a fixed finite Haar space. -/
def FixedCaps (p : Setup l τ k) (γ D D' V d : ℝ) (H₀ : ℝ → ℝ)
    (s : ι → ℝ) (depth : ι → ℕ) (L : Filter ι) (B : ℝ) :=
  ∀ h M, FitsAt l B V h M → HasFixed p γ D D' (H₀ (roomAt l B h)) d M
    (zoom l s h) (left depth h) L

lemma left_grows (z : Tendsto depth L atTop) (h : ℕ) :
    Tendsto (left depth h) L atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [z.eventually (eventually_ge_atTop (b+h))] with i u
  unfold left
  omega

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
