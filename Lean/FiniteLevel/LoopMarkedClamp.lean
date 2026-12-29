import LoopMarkedJetSolo
/-!
# Local continuity on the conditioned box suffices for all high derivatives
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
variable {r : ℝ} (hr : 0 < r)

def clip (r : ℝ) (X : Modes l M) := (r / max r ‖X‖) • X

include hr

lemma clip_cont : Continuous (clip (l:=l) (M:=M) r) := by
  have c : ∀ X : Modes l M, max r ‖X‖ ≠ 0 :=
    fun _ => (hr.trans_le (le_max_left _ _)).ne'
  unfold clip
  fun_prop

lemma clip_box (X : Modes l M) : clip r X ∈ Gibbs.box (Free l M) r := by
  have h : 0 < max r ‖X‖ := hr.trans_le (le_max_left _ _)
  rw [box_balls]
  intro i
  refine (norm_le_pi_norm (clip r X) i).trans ?_
  rw [clip,norm_smul,Real.norm_of_nonneg (div_nonneg hr.le h.le),div_mul_eq_mul_div,
    div_le_iff₀ h]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

lemma clip_eq (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) r) : clip r X = X := by
  rw [box_balls] at h
  rw [clip,max_eq_left ((pi_norm_le_iff_of_nonneg hr.le).mpr h),div_self hr.ne',one_smul]

lemma clip_local (X : Modes l M) :
    ∀ᶠ z : ℝ in 𝓝 0, clip r (z • X) = z • X := by
  have c : Continuous (fun z : ℝ => z • X) := by fun_prop
  have b := c.tendsto 0
  rw [zero_smul] at b
  filter_upwards [b.eventually (Metric.closedBall_mem_nhds 0 hr)] with z hz
  have k : ‖z • X‖ ≤ r := by simpa using hz
  rw [clip,max_eq_left k,div_self hr.ne',one_smul]

theorem extend_curve {D : Type} [TopologicalSpace D] {U : Modes l M → D}
    (h : ContinuousOn U (Gibbs.box (Free l M) r)) :
    ∃ V : Modes l M → D, Continuous V ∧
      (∀ X ∈ Gibbs.box (Free l M) r, V X = U X) ∧
      ∀ X, ∀ᶠ z : ℝ in 𝓝 0, V (z • X) = U (z • X) := by
  refine ⟨U ∘ clip r,h.comp_continuous (clip_cont hr) (clip_box hr),?_,?_⟩
  · intro X hX
    rw [Function.comp_apply, clip_eq hr X hX]
  intro X
  exact (clip_local hr X).mono (fun _ hz => congrArg U hz)

#print axioms clip_local
#print axioms clip_cont
#print axioms clip_box
#print axioms clip_eq
#print axioms extend_curve
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
