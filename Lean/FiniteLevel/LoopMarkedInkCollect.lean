import LoopMarkedInkPush
/-!
# Adding all incident predictions once, with no sum over color paths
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

def first (k : Fin r →₀ ℕ) (i : Fin r) :=
  i ∈ k.support ∧ ∀ j ∈ k.support, i ≤ j

def assemble := ∑ i, retain (fun k => first k i) (X i)

lemma constantTerm : ev 0 F = entry 0 F := by
  rw [← rc_zero]
  exact read_zero _ (by intro; simp)

lemma recover (h : ev 0 F = 0) :
    assemble (fun i => touch {i} F) = F := by
  apply YMCS.Degrees.same
  intro k
  unfold assemble
  rw [show entry k (∑ i, retain (fun a => first a i) (touch {i} F)) =
    ∑ i, entry k (retain (fun a => first a i) (touch {i} F)) from map_sum (projection k) _ _]
  simp only [retain_entry,touch_entry]
  by_cases z : k = 0
  · rw [constantTerm] at h
    simp [z,first,h]
  have y : k.support.Nonempty := Finsupp.support_nonempty_iff.mpr z
  let i := k.support.min' y
  have a : first k i := ⟨min'_mem _ y,fun j h => min'_le _ _ h⟩
  rw [sum_eq_single_of_mem i (mem_univ _) _,if_pos a,
    if_neg (show ¬ misses {i} k from fun t => t i a.1 rfl)]
  intro j _ g
  exact if_neg (fun v : first k j => g (le_antisymm (v.2 _ a.1) (a.2 _ v.1)))

lemma retain_shrinks {J : Type} (P : (J →₀ ℕ) → Prop) (F : Series J) :
    ‖retain P F‖ ≤ ‖F‖ := by
  have h := retain_price P (w (fun _ => ()) (le_refl (0:ℝ)) {()}) F
  rwa [YMCS.ImplicitRows.flat,YMCS.ImplicitRows.flat] at h

lemma retain_sub {J : Type} (P : (J →₀ ℕ) → Prop) (F G : Series J) :
    retain P (F-G) = retain P F - retain P G := by
  apply YMCS.Degrees.same
  intro i
  have a (Y Z : Series J) : entry i (Y-Z) = entry i Y - entry i Z :=
    map_sub (projection _) _ _
  rw [a,retain_entry,retain_entry,retain_entry,a]
  split <;> simp

theorem sum_error {b : ℝ} (h : ∀ i, ‖X i - Y i‖ ≤ b) :
    ‖assemble X - assemble Y‖ ≤ r*b := by
  rw [assemble,assemble,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s:=univ) fun i _ =>
    (show ‖retain (fun k => first k i) (X i) - retain (fun k => first k i) (Y i)‖ ≤ b by
      rw [← retain_sub]
      exact (retain_shrinks _ _).trans (h i))

#print axioms constantTerm
#print axioms recover
#print axioms retain_shrinks
#print axioms sum_error
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
