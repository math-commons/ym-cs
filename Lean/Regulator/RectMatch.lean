import RectHessian
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover
variable {N : Shape} {t b c β ε δ : ℝ}
  {P : Field (fine l M) → ℝ} {E : Branch l M β τ P}
  {u : AngleSlot M → ℝ} {W₀ : Comparison.Window l M}
open YMCS.HighForm
variable (a₀ : Rect M N)
  {P' : Field (fine l N) → ℝ} {E' : Branch l N β τ P'}
  (baseReg : SmoothBranch E t c) (fullReg : SmoothBranch E' t c)


variable {W₁ : Comparison.Window l N}
  (win : Returns E W₀ t c ε δ) (wide : Returns E' W₁ t c ε δ)
  (pc : 0 < c)
  (ce : ∀ᶠ V in 𝓝 (1 : Field M), E'.center (a₀.copy V) = (a₀.finer l).copy (E.center V))
  (dc : (a₀.finer l).restricts P P') (dr : (a₀.finer l).periodic P')

include baseReg fullReg win wide pc ce dc dr in
lemma align_germ :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ),
      Aligned a₀ (localOp E t u) (localOp E' t (pulled a₀ u)) := by
  have g := exp_tends M t
  have v := (Slice.center_tends E).comp g
  have f : ∀ᶠ U in 𝓝 (1:Field (fine l M)),
      normalizedAction β P' ((a₀.finer l).copy U) = a₀.degree*normalizedAction β P U := by
    filter_upwards [dc] with U h
    rw [normalizedAction,h,normalizedAction,a₀.finer_degree,mul_div_assoc]
  have y : ∀ᶠ U in 𝓝 (1:Field (fine l N)),
      ∀ g : Translation a₀, normalizedAction β P' ((g.finer l).roll U) = normalizedAction β P' U := by
    apply eventually_all.mpr
    intro z
    filter_upwards [dr (z.finer l)] with U h
    rw [normalizedAction,h,normalizedAction]
  have m : ∀ᶠ u in 𝓝 (0:AngleSlot M → ℝ), ‖u‖ ≤ c :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (by simpa using pc))
  filter_upwards [m,g.eventually ce,v.eventually f.eventually_nhds,
    ((a₀.finer l).copy_limit.comp v).eventually y.eventually_nhds] with w h k b j
  have z := actual_op fullReg wide ((pull_norm a₀ w).trans h)
  rw [pull_exp,k] at z
  exact aligns a₀ (actual_op baseReg win h) z b j

include baseReg fullReg win wide pc ce dc dr in
/-- The restriction and the exchange identities on the whole closed
window are consequences of germ identities for the actions. -/
theorem align_window (b : ‖u‖ ≤ c) :
    E'.center (a₀.copy (expPoint t u)) = (a₀.finer l).copy (E.center (expPoint t u)) ∧
      Aligned a₀ (localOp E t u) (localOp E' t (pulled a₀ u)) := by
  have h := align_germ a₀ baseReg fullReg win wide pc ce dc dr
  exact ⟨centers_extend a₀ baseReg fullReg ((exp_tends M t).eventually ce) b,
    diagonal_extend a₀ baseReg fullReg (h.mono fun _ w => w.1) b,
    fun g => perm_extend a₀ fullReg g (h.mono fun _ w => w.2 g) b⟩

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
