import RayAlign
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

lemma Charges.seed [L.NeBot] (f : Charges p γ D D' V d H₀)
    (hl : 2 ≤ l.val) (u : Tendsto s L (𝓝 B)) (q : 0 < B) (z : Tendsto depth L atTop)
    (c : FixedCaps p γ D D' V d H₀ s depth L B)
    (y : FitsAt l B V j N) :
    Below l depth (adjusted (initial l s depth) k (actualAt l s k depth j N)) L (V*B^3) := by
  intro h M b
  have x : FitsAt l B V h M := by rw [FitsAt,mul_pow,← mul_assoc]; exact b
  have t := x.finer j
  have e := y.finer h
  rw [add_comm j] at e
  refine (f.comparable hl u q z c t e).change ?_
  filter_upwards [z.eventually (eventually_ge_atTop (h+j))] with i r
  dsimp only [traceAt,ShortTrace.adjusted,actualAt]
  rw [join l M r,add_comm h j,join l N (by omega : j+h ≤ depth i)]

theorem Charges.rectangles [L.NeBot] (f : Charges p γ D D' V d H₀)
    (hl : 9 ≤ l.val) (u : Tendsto s L (𝓝 B)) (q : 0 < B) (z : Tendsto depth L atTop)
    (c : FixedCaps p γ D D' V d H₀ s depth L B)
    (y : FitsAt l B V j N) (h : ℕ) (M : Shape) :
    Settles L (traceAt l depth (adjusted (initial l s depth) k (actualAt l s k depth j N)) h M) := by
  have a := f.1
  refine ShortTrace.wilson_all (f.seed (by omega) u q z c y) (by positivity) hl ?_ z h M
  filter_upwards [u.eventually (lt_mem_nhds q)] with i g
  unfold initial
  positivity

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
