import LevelJointWork
/-!
# A majorant with explicit slack from the weaker heat weight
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
variable {I₁ : Laws (fine l M)} {ψ : Field (fine l M) → ℝ} {a₀ b₁ : ℝ}
def bill (W : Comparison.Window l M) (I : Laws (fine l M)) (y t : ℝ) (V : Field M) :=
  2*((exp y * ratioPrice M t) * incoming W (t/2) I V)

theorem Work.billed (p₁ : Work W₀ I₀ I₁ t R y V ψ) (ht₀ : 0 ≤ t) (hr : 2 ≤ R) :
    At W₀ I₀ t R V ψ (bill W₀ I₁ y t V) := by
  have f : Integrable (weight W₀ (t/2) I₁ V) (prior (fine l M)) :=
    W₀.cut.fiber (div_nonneg ht₀ (by norm_num : (0:ℝ) ≤ 2)) I₁.ia.norm V
  have pos : 0 < incoming W₀ t I₀ V :=
    (tilt_origin (kernel_nn _ _ _ _) (p₁.nz 0 (mem_ball_self (by linarith)))).1
  have nn : ∀ U, 0 ≤ ZeroFree.moment (weight W₀ t I₀ V) ψ (2*R) U :=
    fun U => mul_nonneg (kernel_nn _ _ _ _ U) (exp_pos _).le
  have g₁ := f.const_mul (exp y * ratioPrice M t)
  have m := g₁.mono' (meas_cost p₁).aestronglyMeasurable (by
    filter_upwards with U
    rw [Real.norm_of_nonneg (nn U)]
    exact p₁.point U)
  refine ⟨p₁.phase,p₁.measurable,p₁.nz,m,?_⟩
  have x₀ := integral_mono m g₁ p₁.point
  rw [integral_const_mul] at x₀
  have u₀ := pos.trans_le (integral_mono
    (show Integrable (weight W₀ t I₀ V) (prior (fine l M)) from W₀.cut.fiber ht₀ I₀.ia.norm V)
    m (fun U => le_mul_of_one_le_right (kernel_nn _ _ _ _ U)
      (Real.one_le_exp (by have : 0 ≤ R := (by linarith); positivity))))
  exact x₀.trans_lt (lt_two_mul_self (u₀.trans_le x₀))

#print axioms Work.billed

end Joint

end YMCS.Level.PureGuard
