import SchurLayerMotion
/-!
# Low tangent in the actual physical exponential chart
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

theorem angle_velocity (p : 0 < t) (u : AngleSlot M → ℝ) :
    HasDerivAt (fun s : ℝ => angleInput t (s • u)) (atField (t/2) u) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have e : (fun s : ℝ => angleInput t (s • u) i) =
      fun s : ℝ => Angular.test (s • atField (t/2) u i) := by
    funext s
    rw [angleInput,enter_arg p,atField,map_smul,Pi.smul_apply,smul_comm,Pi.smul_apply]
  rw [e]
  exact Angular.ray _

include h in
theorem chart_ray (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (gate : Gate t) (u : AngleSlot M → ℝ) :
    atIdentity (fun s : ℝ => E.center (expPoint t (s • u)))
      (vel (fill (Slice.response B (atField (t/2) u)))) := by
  obtain ⟨o,r,m,_⟩ := Slice.data old
  have d := (stationary_branch B r o ht m).1.differentiableAt (by simp)
  let y (s : ℝ) := angleInput t (s • u)
  have zero : y 0 = 0 := by
    simp only [y,angleInput,zero_smul,gate_zero,atField,map_zero,smul_zero]
  have q : HasFDerivAt (selected B) (Slice.response B) (y 0) := by
    rw [zero]
    exact d.hasFDerivAt
  have v := angle_velocity gate.pos u
  have a := filled_jet (g := fun s => selected B (y s))
    (by rw [zero,selected_zero]) (q.comp_hasDerivAt 0 v)
  have lim : Tendsto y (𝓝 0) (𝓝 0) := zero ▸ (show Tendsto y (𝓝 0) (𝓝 (y 0)) from
    v.continuousAt.tendsto)
  have ray : Tendsto (fun s : ℝ => s • u) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear u).continuousAt.tendsto
  have e : ∀ᶠ s in 𝓝 (0:ℝ), rawPoint (selected B (y s)) =
      E.center (expPoint t (s • u)) := by
    filter_upwards [lim.eventually (selected_point B), ray.eventually Propagation.boxes,
      ray.eventually ((exp_tends M t).eventually h.centers)] with s es k ce
    rw [es,ce]
    unfold y angleInput
    rw [gate.reads k]
  intro j
  refine ⟨?_,fun i k => ((a j).2 i k).congr_of_eventuallyEq ?_⟩
  · simpa only [← e.self_of_nhds] using (a j).1
  filter_upwards [e] with s g using by rw [g]

#print axioms angle_velocity
#print axioms chart_ray

end YMCS.Curvature.Block
