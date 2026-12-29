import LoopMarkedInkCollect
/-!
# Global fourth-order error and mixed price for the entire matrix-valued source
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

namespace Ink
variable {r : ℕ} {M : Shape}
    (F : Series (Fin r)) (X Y : Fin r → Series (Fin r))
    (T K : Series (Var M r))

lemma tag_projection (j : Fin r) :
    incident K j = touch {j} (frozen 0 K) := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with y hy
  have k := rc_unit hy
  have u : disk (Sum.elim (0 : AngleSlot M → ℂ) (rc y)) := by
    rintro (i|i); simp; exact k i
  have d : disk (0 : AngleSlot M → ℂ) := by intro; simp
  change ev (rc y) _ = ev (rc y) _
  rw [incident,freeze_ev _ d _ _ k,ev_touch _ _ u,ev_touch _ _ k,
    freeze_ev _ d _ _ k,freeze_ev _ d _ _ (mask_disk _ k)]
  have q : mask (labels M j) (Sum.elim 0 (rc y)) = Sum.elim (0 : AngleSlot M → ℂ) (mask {j} (rc y)) := by
    funext i
    cases i <;> simp [mask,labels,tagSet]
  rw [q]

lemma still {x : AngleSlot M → ℂ} (h : disk x) (b : Bare K) :
    frozen x K = frozen 0 K := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with y hy
  have k := rc_unit hy
  change ev (rc y) _ = ev (rc y) _
  rw [freeze_ev _ h _ _ k,freeze_ev _ (by intro; simp) _ _ k,
    ← show cut (angular M r) K = K from b,ev_cut,ev_cut,erase_low,erase_low]
  rfl

lemma all_tags (h : ev 0 K = 0) :
    assemble (incident K) = frozen 0 K := by
  have v : ev 0 (frozen 0 K) = 0 := by
    rw [freeze_ev _ (by intro; simp) _ _ (by intro; simp),
      show (Sum.elim (0 : AngleSlot M → ℂ) (0 : Fin r → ℂ)) = 0 by funext i; cases i <;> rfl]
    exact h
  have q := recover _ v
  simpa only [← tag_projection] using q

theorem total_error {x : AngleSlot M → ℂ} (u : disk x) {b : ℝ}
    (h : ev 0 K = 0) (g : Bare K) (p : ∀ i, ‖incident K i - X i‖ ≤ b) :
    ‖frozen x K - assemble X‖ ≤ r*b := by
  rw [still K u g,← all_tags K h]
  exact sum_error _ _ p

theorem all_mixed {l : ℕ+} {σ b : ℝ} {hσ : 0 ≤ σ} {q : Fin r → Site M}
    (g : MixedPrice l hσ q T b) : ‖T‖ ≤ r*b := by
  have t (i : Fin r) : ‖Parcel.part T i‖ ≤ b := by
    rw [Parcel.reduce]
    exact (retain_shrinks _ _).trans ((boundNorm _ _).trans (g.2 i))
  have k := norm_sum_le univ (Parcel.part T)
  rw [Parcel.merge T g.1.1] at k
  exact k.trans (by simpa using sum_le_sum (s:=univ) (fun i _ => t i))

#print axioms tag_projection
#print axioms still
#print axioms all_tags
#print axioms total_error
#print axioms all_mixed
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
