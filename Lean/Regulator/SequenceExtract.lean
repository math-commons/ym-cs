import SequenceScalar
import SequenceBound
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

/-- No premise on the limits of the nonconstant interaction coefficients. -/
theorem Charges.extract (c : Charges p γ D D' V d H₀) (hl : 2 ≤ l.val)
    {s : ℕ → ℝ} {depth : ℕ → ℕ}
    (q : 0 < B) (f : Tendsto s atTop (𝓝 B)) (g : Tendsto depth atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      FixedCaps p γ D D' V d H₀ (s ∘ φ) (depth ∘ φ) atTop B := by
  let y (e : ℕ × Shape × ℕ) :=
    fixedAt p γ D D' (H₀ (roomAt l B e.1)) d e.2.1 (zoom l s e.1) (left depth e.1) e.2.2
  obtain ⟨φ,t,r⟩ := Torus.ObservationGrid.scalar_selection y
  refine ⟨φ,t,?_⟩
  intro h M x
  filter_upwards [c.bounded hl q f g x] with j v
  exact r (h,M,j) v

lemma FixedCaps.comp {ι' : Type*} {L' : Filter ι'} {u : ι' → ι}
    (v : FixedCaps p γ D D' V d H₀ s depth L B) (t : Tendsto u L' L) :
    FixedCaps p γ D D' V d H₀ (s ∘ u) (depth ∘ u) L' B := by
  intro h M g
  filter_upwards [v h M g] with j w
  obtain ⟨x,f⟩ := w
  exact ⟨x,f.comp t⟩

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
