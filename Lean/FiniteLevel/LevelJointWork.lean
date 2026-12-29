import LevelJointHeat
/-!
# A real phase lift charged to the input density and mismatch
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
structure Work (W : Comparison.Window l M) (I J₀ : Laws (fine l M))
    (t R y : ℝ) (V : Field M) (ψ : Field (fine l M) → ℝ) : Prop where
  phase : LiftedAt W t I V ψ
  measurable : AEMeasurable ψ (prior (fine l M))
  nz : ∀ z ∈ ball (0:ℂ) (2*R), Contour.tilt (prior (fine l M)) (weight W t I V) ψ z ≠ 0
  compare : ∀ U, W.cut.K t U V ≠ 0 →
    ‖I.a U‖ * exp (2*R*|ψ U|) ≤
      exp y * ‖J₀.a U‖ * exp (t/2 * noise (V*(Vacuum.predict l M U)⁻¹))

theorem Work.point (p₁ : Work W₀ I₀ I₁ t R y V ψ) (U : Field (fine l M)) :
    moment (weight W₀ t I₀ V) ψ (2*R) U ≤
      (exp y * ratioPrice M t) * weight W₀ (t/2) I₁ V U := by
  unfold ZeroFree.moment weight
  rw [mul_assoc]
  by_cases z : W₀.cut.K t U V = 0
  · rw [z,zero_mul]
    exact mul_nonneg (mul_nonneg (exp_pos _).le (ratio_pos _ _).le)
      (mul_nonneg (W₀.cut.nn _ _ _) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left (p₁.compare U z) (W₀.cut.nn _ _ _)).trans_eq ?_
  rw [mul_left_comm (W₀.cut.K _ _ _),half_kernel]
  ring

lemma meas_cost (p₁ : Work W₀ I₀ I₁ t R y V ψ) :
    AEMeasurable (moment (weight W₀ t I₀ V) ψ (2*R)) (prior (fine l M)) :=
  (kernel_meas _ _ _ _).mul
    (Real.measurable_exp.comp_aemeasurable (aemeasurable_const.mul p₁.measurable.abs))

#print axioms Work.point
#print axioms meas_cost

end Joint

end YMCS.Level.PureGuard
