import CorePoint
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

lemma Admits.uniform (ad : Admits p γ D D' A V d a σ M s depth L)
    (f : Tendsto s L (𝓝 B)) :
    ∃ R : ℝ, ∀ᶠ i in L, ∀ U, ‖coreAt p γ D D' A d M s depth i U‖ ≤ R := by
  obtain ⟨Y,y,j⟩ := cap_cost k M
  refine ⟨exp (2*fee p M D (|B|+1))*Y,?_⟩
  filter_upwards [ad,f.abs.eventually (gt_mem_nhds (show |B| < |B|+1 by linarith))]
    with i ⟨g,x,e⟩ r U
  exact g.ceiling x e r.le y j U

lemma Admits.bounded (ad : Admits p γ D D' A V d a σ M s depth L)
    (f : Tendsto s L (𝓝 B)) :
    ∃ R : ℝ, ∀ᶠ i in L, ‖capZ p γ D D' A d (s i) M (depth i)‖ ≤ R := by
  obtain ⟨R,v⟩ := ad.uniform f
  refine ⟨R,?_⟩
  filter_upwards [v] with i b
  have c := norm_integral_le_of_norm_le_const (μ := prior M) (ae_of_all _ b)
  simpa [capZ,coreAt,reducedZ] using c

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
