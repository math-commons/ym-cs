import CoreSize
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

def CoreTest (X : ι → CoreRows M) (L : Filter ι) :=
  FixedSeries.Tested (fun i => (X i).classical) L ∧
    FixedSeries.Tested (fun i => (X i).quantum) L

lemma centered_price (X : CoreRows M) (t s : ℝ) (w : AngleSlot M → ℝ) :
    X.atAngle t s w-X.atAngle t s 0 =
      -(((Scalar.value X.classical (enter t w)-Scalar.value X.classical 0).re * t^2 * s : ℝ) : ℂ)
      + (Scalar.value X.quantum w - Scalar.value X.quantum 0) := by
  simp only [CoreRows.atAngle,gate_zero,Complex.sub_re,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem CoreTest.value [L.NeBot] {X : ι → CoreRows M} (a : CoreTest X L)
    (g : Gate p.t) (m : ∀ᶠ i in L, ‖(X i).classical‖ ≤ K)
    (h : ∀ᶠ i in L, ‖(X i).quantum‖ ≤ T) (f : Tendsto s L (𝓝 B))
    {w : AngleSlot M → ℝ} (v : ‖w‖ ≤ p.c) :
    ∃ y, Tendsto (fun i => (X i).atAngle p.t (s i) w - (X i).atAngle p.t (s i) 0) L (𝓝 y) := by
  have r := smaller p
  have b := (g.inside (v.trans r.le)).trans v
  obtain ⟨x,u⟩ := a.1.settle m p.room.live.le r (coord b)
  obtain ⟨y,w⟩ := a.2.settle h p.room.live.le r (coord v)
  simp_rw [centered_price]
  exact ⟨_,(Complex.continuous_ofReal.continuousAt.tendsto.comp
    (((Complex.continuous_re.continuousAt.tendsto.comp u).mul_const (p.t^2)).mul f)).neg.add w⟩

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
