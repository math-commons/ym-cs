import ProbeKernel
/-!
# Transfer of the difference estimate through the true unrestricted push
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

namespace Probe
variable {X : Type*} [Group X] {H : X → Prop} {A B : Set (X → ℝ)}
  {b d : ℝ} {i j n : ℕ}

variable {f : Field (fine l M) → ℂ}

lemma integrated (hβ : 0 ≤ β) (hf : Integrable f (prior (fine l M)))
    (L : List (Field M)) (V : Field M) :
    Integrable (fun U => delta L (Slice.kernel l M β U) V • f U) (prior (fine l M)) ∧
    delta L ((Cut.whole l M).applyK β f) V =
      ∫ U, delta L (Slice.kernel l M β U) V • f U ∂prior (fine l M) := by
  induction L generalizing V with
  | nil =>
    constructor
    · simpa only [delta, Cut.K, Cut.whole, mul_one] using (Cut.whole l M).fiber hβ hf V
    · simp only [delta, Cut.applyK, Cut.K, Cut.whole, mul_one]
  | cons g L ih =>
    have e := ih V
    have t := ih (V*g)
    simp only [delta, jump, sub_smul]
    exact ⟨e.1.sub t.1, by rw [integral_sub e.1 t.1,e.2,t.2]⟩

theorem push_difference (hβ : 0 ≤ β) (hh : 0 < h) (hf : Integrable f (prior (fine l M)))
    (L : List (Field M)) (hL : ∀ g ∈ L, Near h g) (V : Field M) :
    ‖delta L ((Cut.whole l M).applyK β f) V‖ ≤
      price M β h L.length * ∫ U, ‖f U‖ ∂prior (fine l M) := by
  obtain ⟨u,e⟩ := integrated hβ hf L V
  rw [e, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono u.norm (hf.norm.const_mul _) fun U => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (kernel_difference hβ hh L hL U V) (norm_nonneg _)

#print axioms push_difference

end Probe

end YMCS.Level.PureGuard
