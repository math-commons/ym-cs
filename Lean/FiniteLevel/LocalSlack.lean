import LocalMeasures
/-!
# One extra integer of precision absorbs all weak inequalities from taking limits
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox
open Finset
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
open SiteCut

namespace LocalPair
variable {l n m r : ℕ} {c : Free.Span} {P : Plan m}
lemma slack_pos (n : ℕ) : 0 < slack n := by unfold slack; positivity

lemma slack_decrease (n : ℕ) : slack (n+1) < slack n := by
  unfold slack
  push_cast
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem passes.hit (v : Valid P) (f : Free.Fits P c) (q : passes l (n+1) c P) :
    ∃ H, hits l n c P H := by
  obtain ⟨t,u⟩ := q.limit v f
  rw [Nat.cast_succ] at t
  have a : 0 < target l c P := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have b := mul_pos (slack_pos n) a
  refine ⟨(1+slack n)*target l c P,?_,?_,?_,?_⟩
  · linarith
  · linarith only [mul_pos (sq_pos_of_pos (slack_pos n)) a]
  · linarith
  refine u.trans_lt (pow_lt_pow_left₀ ?_ ?_ (by decide : 8 ≠ 0))
  · exact mul_lt_mul_of_pos_right (by linarith [slack_decrease n]) a
  exact mul_nonneg (by linarith [slack_pos (n+1)]) a.le

variable {H : ℝ}
theorem hits.strict (q : hits l (n+1) c P H) :
    (n:ℝ) < target l c P ∧ copies l c P < ((1+slack n)*target l c P)^8 := by
  have i : 0 < 1 + slack n := by linarith [slack_pos n]
  have a : (1+slack n)*(1-slack (n+1)) = 1 := by
    unfold slack
    push_cast
    field_simp
    ring
  have e := mul_lt_mul_of_pos_left q.2.1 i
  rw [← mul_assoc,a,one_mul] at e
  have b : (1+slack n)*(n:ℝ) < ((n+1:ℕ):ℝ) := by
    unfold slack
    push_cast
    field_simp
    linarith
  exact ⟨lt_of_mul_lt_mul_left ((b.trans q.1).trans e) i.le,
    q.2.2.2.trans (pow_lt_pow_left₀ e q.pos.le (by decide))⟩

theorem hits.passes (v : Valid P) (f : Free.Fits P c) (q : hits l (n+1) c P H) :
    passes l n c P := by
  obtain ⟨O,h,a⟩ := MomentCap.exists_even one_pos (separated_all v f)
  have t : CapSignal.tracks (points P c) O := ⟨h,a⟩
  have u := one_limit l v f t
  exact ⟨O,t,((u.eventually (lt_mem_nhds q.strict.1)).and
      ((eight_limit l v f t).eventually_lt ((u.const_mul (1+slack n)).pow 8)
        q.strict.2)).frequently⟩

#print axioms slack_pos
#print axioms slack_decrease
#print axioms passes.hit
#print axioms hits.strict
#print axioms hits.passes

end LocalPair
end FiveBox
end YMCS.Marked.FiniteLevel
