import LoopStepCanonicalTheory
/-!
# Retaining two arbitrary upper bounds on the unmarked real chart
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Canonical
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open Comparison Comparison.Window
open YMCS.HighForm
open Combined Combined.Axial Combined.Axial.RegularCover
open Forest.Repeated
open YMCS.AnalyticHistory YMCS.SeriesGradient Angular
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly
open ScoreRows.Propagation.Assembly.Moving


open YMCS.Torus.ObservationGrid YMCS.Depth
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge

open ScoreRows.Propagation.Assembly.Moving.Sequence
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.ClassicalTail
open YMCS.Ward YMCS.Vertices
open Retained
open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {l : ℕ+} {τ L₀ d₁ d₂ : ℝ} {k : ℤ}



theorem widen {t a b c a₀ r ε : ℝ} {s : Scale l 1 1}
    (h : Reserve t a₀ b c r s ε) (u : a₀ ≤ a) : Reserve t a b c r s ε :=
  ⟨{ h.room with cap := h.room.cap.trans (mul_le_mul_of_nonneg_right u h.room.pos.le) },
    h.patch,h.stays.trans u,h.live,h.strict,h.scale,h.cut⟩

def Narrow (d₁ d₂ : ℝ) (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∃ (s₁ s₂ : Scale l 1 1) (R K t a b c r d ε L T C₂ C₃ : ℝ)
    (γ D cost μ : ℝ) (m₀ : ℕ) (r₀ C₀ c₀ t₀ B₀ P : ℝ) (H₀ : ℕ),
    0 ≤ C₂ ∧ 0 ≤ C₃ ∧ Gate t ∧ a < d ∧ d < 1 ∧
    2 ≤ m₀ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧ 0 < c₀ ∧ 0 < t₀ ∧ t₀+2*c₀^2 ≤ 1 ∧ 1 ≤ B₀ ∧
    ε ≤ d₁ ∧ c*t ≤ d₂ ∧ Reserve t a b c r s₂ ε ∧
    FoldBudget l k t c (rateOut s₂) γ D cost μ ∧
    ∀ (n : ℕ) (M : Shape) (β : ℝ), B₀ ≤ β →
    ∃ (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))),
      (z n).grid = M ∧ (z n).coupling = β ∧
      (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
      (∀ i ≤ n, Inputs.Stage l τ i (z i).grid (z i).coupling (z i).cov (z i).action ∧
        Describes t (z i).coupling (z i).action (z i).rows ∧ ∀ j, ‖tail (z i).rows j‖ ≤ P) ∧
      (∀ N, RootGauge.ClassicalCube l τ t P N) ∧
      TrialEnergyRun s₁ s₂ R K t a b c r d τ L T C₂ C₃ k n H₀ z W (fun _ => ε) ∧
      PrefixBounds s₁ s₂ τ t b c R K ε γ D T k n z ∧
      HistoryTests s₁ s₂ R K t a b c d ε τ L T k n z m₀ r₀ C₀ c₀ t₀


end Canonical

end Step

#print axioms Step.Canonical.widen

end YMCS.Torus.WilsonLoop.Time
