import GibbsDifference
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Conditioning Function
variable {I J E : Type} [DecidableEq I] [NormedAddCommGroup E] {R b N : ℝ}
    {P h : (I → E) → ℝ} {H : I → I → ℝ} {a : I → ℝ}

variable {proj : I → J}

def pull (proj : I → J) (y : J → E) : I → E := fun i => y (proj i)
def lower (proj : I → J) (P : (I → E) → ℝ) (y : J → E) := P (pull proj y) / 2
def traceTest (proj : I → J) (h : (I → E) → ℝ) (y : J → E) := h (pull proj y)

omit [DecidableEq I] in
lemma pull_in {y : J → E} (hy : y ∈ box J R) (proj : I → J) :
    pull proj y ∈ box I R := fun i => hy (proj i)
omit [DecidableEq I] in
lemma pull_cont (proj : I → J) : Continuous (pull proj (E := E)) :=
  continuous_pi fun i => continuous_apply (proj i)
omit [DecidableEq I] in
lemma trace_cont (proj : I → J) (d : Continuous h) : Continuous (traceTest proj h) :=
  d.comp (pull_cont proj)
omit [DecidableEq I] in
lemma lower_cont (proj : I → J) (c : Continuous P) : Continuous (lower proj P) :=
  (c.comp (pull_cont proj)).div_const _

structure Pairing (proj : I → J) where
  swap : I → I
  onto : Surjective proj
  other : ∀ i, swap i ≠ i
  fiber : ∀ i j, proj i = proj j ↔ i = j ∨ i = swap j

namespace Pairing
variable (s : Pairing proj)

omit [DecidableEq I] in
lemma same (i : I) : proj (s.swap i) = proj i := (s.fiber _ _).mpr (.inr rfl)

omit [DecidableEq I] in
lemma twice (i : I) : s.swap (s.swap i) = i := by
  have e := (s.fiber i (s.swap i)).mp (s.same i).symm
  exact (e.resolve_left (Ne.symm (s.other i))).symm

def Symmetric (R : ℝ) (P : (I → E) → ℝ) : Prop :=
  ∀ x ∈ box I R, P (x ∘ s.swap) = P x

omit [NormedAddCommGroup E] in
lemma exchange (y : J → E) (i : I) (z : E) :
    (update (pull proj y) i z) ∘ s.swap = update (pull proj y) (s.swap i) z := by
  funext j
  by_cases e : j = s.swap i
  · subst j; simp [s.twice]
  have n : s.swap j ≠ i := by
    intro h
    exact e (by rw [← h,s.twice])
  simp [pull,e,n,s.same]

variable [DecidableEq J]

omit [NormedAddCommGroup E] in
lemma both (y : J → E) (i : I) (z : E) :
    pull proj (update y (proj i) z) =
      update (update (pull proj y) i z) (s.swap i) z := by
  funext j
  by_cases e : j = s.swap i
  · subst j; simp [pull,s.same]
  by_cases n : j = i
  · subst j; simp [pull,e]
  have m : proj j ≠ proj i := mt (s.fiber j i).mp (not_or.mpr ⟨n,e⟩)
  simp [pull,m,n,e]

/-- A diagonal displacement minus two single displacements is exactly
a mixed difference. No derivative estimate for the folded law is needed. -/
lemma diagonal (b : s.Symmetric R P) (q : Mixed R P H) (i : I)
    {y : J → E} (hy : y ∈ box J R) {z : E} (hz : z ∈ closedBall (0:E) R) :
    |(sectionAt (lower proj P) (proj i) y z - sectionAt P i (pull proj y) z) -
      (lower proj P y - P (pull proj y))| ≤
      H (s.swap i) i * dist z (y (proj i)) * dist z (y (proj i)) / 2 := by
  have e := b _ (inside (pull_in hy proj) i hz)
  rw [s.exchange] at e
  have f := q _ (pull_in hy proj) _ _ (s.other i) z hz z hz
  rw [e,show pull proj y (s.swap i) = y (proj i) by simp [pull,s.same]] at f
  unfold sectionAt lower
  rw [s.both]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right f (by norm_num : (0:ℝ) ≤ 2))
  rw [show (2:ℝ) = |2| from (abs_of_pos (by norm_num : (0:ℝ) < 2)).symm,← abs_div]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  congr 1
  ring
end Pairing

end YMCS.Gibbs
end
