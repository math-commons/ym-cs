import LevelJointMean
/-!
# Turning the admitted-law moment into a signed-law moment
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
def cost (f m : X → ℝ) (x : X) := Real.log (m x / f x)

lemma reimburse (hf : 0 < a) (hm : a < B) : 0 < Real.log (B/a) ∧ a*exp (Real.log (B/a)) = B :=
  ⟨Real.log_pos ((one_lt_div hf).mpr hm),by
    rw [Real.exp_log (div_pos (hf.trans hm) hf),mul_div_cancel₀ _ hf.ne']⟩

theorem transfer (ig : Integrable g μ) (im : Integrable m μ)
    (hf : Integrable f μ) (price₀ : (∫ x, m x ∂μ) ≤ exp v * (∫ x, f x ∂μ))
    (p : ∀ᵐ x ∂μ, 0 < f x ∧ f x < m x ∧ 0 ≤ g x ∧ g x ≤ f x ∧
      f x ≤ g x * exp (cost f m x)) :
    Integrable (fun x => g x * exp (cost f m x)) μ ∧
    (∫ x, g x * exp (cost f m x) ∂μ) ≤ exp (2*v) * (∫ x, g x ∂μ) := by
  have small : ∀ᵐ x ∂μ, 0 ≤ g x * exp (cost f m x) ∧ g x * exp (cost f m x) ≤ m x := by
    filter_upwards [p] with x h₁
    obtain ⟨a₀,m₀,l₁,l₂,_⟩ := h₁
    exact ⟨mul_nonneg l₁ (exp_pos _).le,(mul_le_mul_of_nonneg_right l₂
      (exp_pos _).le).trans_eq (reimburse a₀ m₀).2⟩
  have measurable : AEMeasurable (cost f m) μ :=
    Real.measurable_log.comp_aemeasurable (im.aemeasurable.div hf.aemeasurable)
  have u : Integrable (fun x => g x * exp (cost f m x)) μ :=
    im.mono' (ig.aemeasurable.mul (Real.measurable_exp.comp_aemeasurable measurable)).aestronglyMeasurable
      (by filter_upwards [small] with x z; rw [Real.norm_of_nonneg z.1]; exact z.2)
  have y := lower ig im (p.mono fun _ h₀ => h₀.2.2.1)
    (p.mono fun _ h₀ => h₀.1.le.trans h₀.2.1.le) hf price₀ (by
      filter_upwards [p] with x h₀
      rw [sq]
      refine (mul_le_mul_of_nonneg_right h₀.2.2.2.2 h₀.1.le).trans_eq ?_
      rw [mul_assoc,mul_comm (exp _),(show f x * exp (cost f m x) = m x from
        (reimburse h₀.1 h₀.2.1).2)])
  refine ⟨u,(integral_mono_ae u im (small.mono fun _ h₀ => h₀.2)).trans (price₀.trans ?_)⟩
  rw [two_mul,exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left y (exp_pos _).le

#print axioms transfer

end Joint

end YMCS.Level.PureGuard
