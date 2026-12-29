import SchurLayerJoint
/-!
# Reading a quadratic invariant field on the joint ray of every accepted move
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

def TangentReading {N : Shape} (f : YMCS.Torus.Field N → ℂ) (Q : Tangent N → ℂ) :=
  ∀ {V : ℝ → YMCS.Torus.Field N} {v : Tangent N}, atIdentity V v →
    Tendsto (fun s : ℝ => (f (V s) - f 1) / (s:ℂ)^2) (𝓝[≠] 0) (𝓝 (Q v))

def lowAngle (B : Branch l M β τ A) (t : ℝ) (u : AngleSlot M → ℝ) :=
  vel (fill (Slice.response B (atField (t/2) u)))

def highAngle (W : CoreForm E t 0) (ε : ℝ) (X : Modes l M) :=
  vel (fill (offset W ε X))

include h motion in
theorem actual_quadratic (old : Solved τ (fine l M) β C A) (ht : 0 < τ) (hc : 0 < c)
    (W : CoreForm E t 0) (u : AngleSlot M → ℝ) (X : Modes l M)
    {f : YMCS.Torus.Field (fine l M) → ℂ} {Q : Tangent (fine l M) → ℂ} (q : TangentReading f Q)
    {r : ℝ → ℂ} (e : ∀ᶠ s in 𝓝 (0:ℝ), ∃ w : CoreForm E t (s • u),
      r s = f (Comparison.displaced w ε (s • X)) - f (E.center (expPoint t (s • u)))) :
    Tendsto (fun s : ℝ => r s / (s:ℂ)^2) (𝓝[≠] 0)
      (𝓝 (Q (lowAngle B t u + highAngle W ε X) - Q (lowAngle B t u))) := by
  obtain ⟨V,v,z⟩ := joint_ray h motion old ht hc W u X
  have d := chart_ray h old ht (has_gate motion) u
  refine ((q v).sub (q d)).congr' ?_
  filter_upwards [(z.and e).filter_mono nhdsWithin_le_nhds] with s p
  obtain ⟨w,rw⟩ := p.2
  rw [rw,p.1 w,← sub_div,sub_sub_sub_cancel_right]

#print axioms actual_quadratic

end YMCS.Curvature.Block
