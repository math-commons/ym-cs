import LevelJointPhase
/-!
# Spending half the mismatch exponent inside the same retained window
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
variable {δ p w r₀ ρ₁ : ℝ} {d : ℕ} {U₁ : Field (fine l M)}
def noise (V : Field M) := ∑ e, defect (V e)
def ratioPrice (M : Shape) (t : ℝ) :=
  (normal (t/2) / normal t) ^ Fintype.card (Site M × Axis)

lemma ratio_pos (M : Shape) (t : ℝ) : 0 < ratioPrice M t :=
  pow_pos (div_pos (normal_pos _) (normal_pos _)) _

lemma std_sum (V : Field M) (t : ℝ) : std t V = exp (-(t*noise V)) := by
  rw [noise,mul_sum,← sum_neg_distrib,Real.exp_sum]
  rfl

lemma half_std (V : Field M) (t : ℝ) :
    std t V * exp ((t/2)*noise V) = std (t/2) V := by
  rw [std_sum,std_sum,← exp_add]
  congr 1
  ring

theorem half_kernel (W : Comparison.Window l M) (t : ℝ) (U : Field (fine l M)) (V : Field M) :
    W.cut.K t U V * exp ((t/2)*noise (V*(Vacuum.predict l M U)⁻¹)) =
      ratioPrice M t * W.cut.K (t/2) U V := by
  unfold Cut.K Slice.kernel ratioPrice
  rw [mul_right_comm,div_mul_eq_mul_div,half_std,div_pow]
  generalize std (t/2) (V*(Vacuum.predict l M U)⁻¹) = x
  have p := pow_pos (normal_pos (t/2)) (Fintype.card (Site M × Axis))
  have q := pow_pos (normal_pos t) (Fintype.card (Site M × Axis))
  field_simp

#print axioms half_std
#print axioms half_kernel

end Joint

end YMCS.Level.PureGuard
