import LoopMarkedHueSteps
/-!
# Absolute integrability of the retained linear source
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)

lemma free (l : ℕ+) (M : Shape) : Nonempty (Free l M) := by
  rcases free_cap (l:=l) (M:=M) 0 0 1 (by decide) with h|h
  · exact ⟨⟨_,h⟩⟩
  exact ⟨⟨_,h⟩⟩

open YMCS.Vertices YMCS.CountableRows High YMCS.Curvature.Jet
open YMCS.Marked.XJ.Match.Compatible
open scoped YMCS.AbsoluteSeries

lemma integral_grain {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (Q : Parameters) (e : ι)
    (rv : YMCS.CountableRows.Row V Q) (v : α → ℂ) (hv : ∀ j, ‖v j‖ ≤ 1) :
    Integrable (grain V Q v 1) (product ι (Q.δ/Q.t)) := by
  have live := (YMCS.CountableRows.ratio (label V) Q volume Slice.triple_dim
    (Occurrence.retain V Q rv) (mem_univ e)).1
  refine (sample_moment V Q v hv volume univ live 1 (grain V Q v 1) ?_).1
  intro X
  rw [exp_one _ _ (order_add V) (order_zero V) _
    (by rw [sample_band V Q v hv rv,High.band_zero]),sample_band V Q v hv rv,at_full]

include src in
theorem first_integrable : Integrable (O 0) (product (Free l M) (δ/ε)) := by
  obtain ⟨Q,r,F,rfl,rfl,u,v,rfl,_⟩ := src
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let p := TwoFields.corners l M
  have a := TwoFields.joint_row s p F v u.toTuning
  obtain ⟨e⟩ := free l M
  let y := ordinary s p F (Function.Embedding.refl _) (q:=TwoFields.whereAt p)
    (fun _ => rfl) (le_refl (rateOut s))
  have k := y.bound (rate_pos s).le 0 (by intro; simp)
  unfold y at k
  rw [ordinary_eval] at k
  exact integral_grain _ Q e a _ k

#print axioms free
#print axioms integral_grain
#print axioms first_integrable
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
