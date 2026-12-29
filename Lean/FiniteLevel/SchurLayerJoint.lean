import SchurLayerAngle
import SchurLayerField
/-!
# The physical mixed ray reads exactly the Gaussian pair of linear maps
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace


open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Filter
open scoped Topology
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} {A P : YMCS.Torus.Field (fine l M) → ℝ}
variable {B : Branch l M β τ A} {E : Branch l M β τ P}
variable {t c b ε δ η γ D : ℝ} {J : Comparison.Laws (fine l M)} {U : Comparison.Window l M}
    {hs : 0 ≤ Comparison.heat τ ε} (h : LayerCut t c b ε δ η γ D B E J U hs)

open scoped ContDiff
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {m H R K : ℝ} {s₁ s₂ : Scale l m H}
  (motion : Move s₁ s₂ R K t c ε δ B E U)

theorem start_moving {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : Y → Z} (a : ContDiffAt ℝ ω g 0) (u : Y) :
    HasDerivAt (fun s : ℝ => s • g (s • u)) (g 0) 0 := by
  have d := (a.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (ray_linear u) (zero_smul _ u).symm
  simpa only [zero_smul,one_smul,zero_add,Function.comp_apply] using! (hasDerivAt_id' (0:ℝ)).smul d

theorem has_gate (v : Move s₁ s₂ R K t c ε δ B E U) : Gate t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,g,_⟩ := v.data
  exact g

include h motion in
theorem joint_ray (old : Solved τ (fine l M) β C A) (ht : 0 < τ) (hc : 0 < c)
    (W : CoreForm E t 0) (u : AngleSlot M → ℝ) (X : Modes l M) :
    ∃ V : ℝ → YMCS.Torus.Field (fine l M),
      atIdentity V (vel (fill (Slice.response B (atField (t/2) u))) +
        vel (fill (offset W ε X))) ∧
      ∀ᶠ s in 𝓝 (0:ℝ), ∀ A : CoreForm E t (s • u),
        V s = Comparison.displaced A ε (s • X) := by
  obtain ⟨g,r,e⟩ := moving_offset motion X
  have d := start_moving r u
  rw [e 0 (by simpa using hc.le) W] at d
  refine ⟨_,variable_perturb (chart_ray h old ht (has_gate motion) u)
    (Z:=fun s : ℝ => s • g (s • u)) (by simp) d,?_⟩
  have ray : Tendsto (fun s : ℝ => s • u) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear u).continuousAt.tendsto
  filter_upwards [ray.eventually (Metric.ball_mem_nhds 0 hc)] with s hs
  intro A
  have b : ‖s • u‖ ≤ c := (show ‖s • u‖ < c by simpa [Metric.mem_ball] using hs).le
  have id : s • offset A ε X = offset A ε (s • X) := by
    change s • (ε • YMCS.HighForm.root A.symm (WithLp.toLp 2 X : Space2 l M)) =
      ε • YMCS.HighForm.root A.symm (s • (WithLp.toLp 2 X : Space2 l M))
    rw [map_smul,smul_comm]
  rw [e _ b A,id]
  rfl

#print axioms start_moving
#print axioms has_gate
#print axioms joint_ray

end YMCS.Curvature.Block
