import LevelJointLaw
/-!
# The variable logarithmic cost over physical Haar output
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

namespace Joint
open Metric ZeroFree
variable {R B v θ price : ℝ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g m b₀ : X → ℝ}
variable {m₀ : Field M → ℝ} {φ : Field M → Field (fine l M) → ℝ}
def scale (R : ℝ) := 4*(1/R)^2

lemma scale_small (h : 2 ≤ R) : scale R ≤ 1 := by
  unfold scale
  have h₀ : 0 < R := by linarith
  field_simp
  nlinarith

theorem Test.charged (f₀ : Test W₀ I₀ s t R v φ m₀) (hr : 2 ≤ R) (ht : 0 ≤ t) :
    let Y V := outgoing W₀ t I₀ V * exp (cost (incoming W₀ t I₀) m₀ V)
    IntegrableOn Y (Noise.region M s) (prior M) ∧
    (∫ V in Noise.region M s, Y V ∂prior M) ≤
      exp (2*v) * ∫ V in Noise.region M s, outgoing W₀ t I₀ V ∂prior M := by
  have ii : Integrable (incoming W₀ t I₀) (prior M) := W₀.cut.int_apply ht I₀.ia.norm
  have io : Integrable (outgoing W₀ t I₀) (prior M) := (W₀.cut.int_apply ht I₀.ia).norm
  have e := f₀.price
  rw [positive_cap W₀ s ht] at e
  apply transfer io.restrict f₀.integrable ii.restrict e
  filter_upwards [ae_restrict_mem (borel M s)] with V hV
  have p := f₀.point V hV
  obtain ⟨low,high,d⟩ := p.spends (by linarith)
  refine ⟨low,high,norm_nonneg _,domination _ _ _ _,?_⟩
  have k₀ := d.loss (by linarith) (kernel_meas _ _ _ _) (kernel_nn _ _ _ _)
    p.2.1 p.2.2.1
  rw [p.1.value,mul_right_comm 4] at k₀
  exact k₀.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_left d.pos.le (scale_small hr))) (norm_nonneg _))

#print axioms Test.charged

end Joint

end YMCS.Level.PureGuard
