import LevelZeroChain
/-!
# Integrated lower bound from the positive moment of the admitted law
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
lemma double {w d u : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (p : w^2 ≤ d*u) (v : ℝ) :
    2*w ≤ exp v*d + exp (-v)*u := by
  have q := sq_nonneg (exp v*d - exp (-v)*u)
  have y : exp v*d * (exp (-v)*u) = d*u := by
    rw [mul_mul_mul_comm,← exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  have e : (2*w)^2 ≤ (exp v*d + exp (-v)*u)^2 := by
    linarith only [q,y,p]
  exact le_of_sq_le_sq e (by positivity)

theorem lower (ig : Integrable g μ) (im : Integrable m μ)
    (hd : ∀ᵐ x ∂μ, 0 ≤ g x) (hu : ∀ᵐ x ∂μ, 0 ≤ m x)
    (hf : Integrable f μ) (price₀ : (∫ x, m x ∂μ) ≤ exp v * (∫ x, f x ∂μ))
    (p : ∀ᵐ x ∂μ, f x ^ 2 ≤ g x * m x) :
    (∫ x, f x ∂μ) ≤ exp v * (∫ x, g x ∂μ) := by
  have e := integral_mono_ae (hf.const_mul 2)
    ((ig.const_mul (exp v)).add (im.const_mul (exp (-v)))) (by
      filter_upwards [hd,hu,p] with x a₁ a₂ a₃
      exact double a₁ a₂ a₃ v)
  simp only [Pi.add_apply,integral_add (ig.const_mul (exp v)) (im.const_mul (exp (-v))),
    integral_const_mul] at e
  have y := mul_le_mul_of_nonneg_left price₀ (exp_pos (-v)).le
  rw [← mul_assoc,← exp_add,neg_add_cancel,Real.exp_zero,one_mul] at y
  linarith only [e,y]

#print axioms lower

end Joint

end YMCS.Level.PureGuard
