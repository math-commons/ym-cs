import LevelZeroCap
/-!
# A cap test using no assumed logarithm
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}

namespace ZeroFree
open Metric
variable {R B : ℝ}
def Paid (p₀ : PhaseConstants) (k : ℕ) (W : Comparison.Window l M)
    (I : Laws (fine l M)) (s t : ℝ) :=
  ∃ R : ℝ, 1 < R ∧ ∀ V ∈ Noise.region M s, CostAt p₀ k W I t R V

theorem Paid.disk (p : Paid p₀ k W₀ I₀ s t) : Nonempty (PhaseDisk p₀ k W₀ I₀ s t) := by
  obtain ⟨R,hr,g⟩ := p
  choose! φ F b using fun V hV => (g V hV).read hr
  refine ⟨φ,F,fun V => Real.log (incoming W₀ t I₀ V),fun _ => 0,R,hr,
    fun V hV => (b V hV).1,fun V hV => (b V hV).2.1,?_,fun V hV => (b V hV).2.2.2⟩
  intro V hV z hz
  simpa only [Complex.ofReal_zero,mul_zero,add_zero] using (b V hV).2.2.1 z hz

#print axioms Paid.disk

end ZeroFree

end YMCS.Level.PureGuard
