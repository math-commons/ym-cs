import LevelTiltProof
import FourColours
import PositiveInner
import FrameLower
/-!
# Four constant frame changes cancel projective coordinates exactly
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

lemma real_entry (g : SU) : (g.val 0 0).re = 1 - defect g := by
  rw [defect,Matrix.trace_fin_two,(quaternion g).1,Complex.add_re,Complex.conj_re]
  ring

lemma palette_sum (g : SU) (i : Axis) :
    ∑ p, (Vacuum.color (spinUp (palette p) g).val i).re = 0 := by
  have u (j : Fin 2) := congrArg (fun A : Block => A 0 j) (spin_sum g)
  simp only [Matrix.sum_apply,Matrix.sub_apply,Matrix.smul_apply] at u
  have h₀ := congrArg Complex.im (u 0)
  have h₁ := congrArg Complex.re (u 1)
  have h₂ := congrArg Complex.im (u 1)
  simp [Complex.re_sum,Complex.im_sum] at h₀ h₁ h₂
  fin_cases i
  · simpa [Vacuum.color] using h₀
  · simpa [Vacuum.color] using h₁
  · simpa [Vacuum.color] using h₂

theorem palette_get (g : SU) (i : Axis) :
    ∑ p, Angular.get (spinUp (palette p) g) i = 0 := by
  simp only [Angular.get,real_entry,spin_defect,← mul_sum,palette_sum, mul_zero]

#print axioms palette_sum
#print axioms palette_get

end YMCS.Level.PureGuard
