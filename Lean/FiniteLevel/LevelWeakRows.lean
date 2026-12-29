import LevelWeakData
/-!
# Charging the owner and the rooted support to the same quadratic row
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Weak
open YMCS.Contour YMCS.Assignment YMCS.Monomials
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    {r : ℝ}
variable (T : Terms ι α E r)
def bill (S : Finset ι) (b : ℝ) := ((S.card : ℝ)^2)*(4^S.card*b)

variable [Fintype α]

def row (e : ι) := ∑ a, if e ∈ T.S a then bill (T.S a) (T.B a) else 0

def cost (w : Owners T) := 1048576 * (4^(T.S w.1).card * T.B w.1)

omit [Fintype α] in
lemma cost_nn (w : Owners T) : 0 ≤ cost T w := by
  have := T.nn w.1
  unfold cost
  positivity

lemma count (e : ι) :
    (∑ w : Owners T, if e ∈ T.S w.1 then
      ((T.S w.1).card : ℝ) * cost T w else 0) = 1048576 * row T e := by
  unfold row
  rw [Fintype.sum_sigma,mul_sum]
  apply sum_congr rfl
  intro a _
  by_cases h : e ∈ T.S a
  · simp [h,cost,bill]
    ring
  · simp [h]

lemma rows (small : ∀ i, row T i ≤ 1/1048576) (G : Finset (Owners T)) (e : ι) :
    (∑ w ∈ G with e ∈ T.S w.1, ((T.S w.1).card : ℝ)*cost T w) ≤ 1 := by
  rw [sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ G) ?_) ?_
  · intro w _ _
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (cost_nn T w)
    · exact le_rfl
  rw [count]
  linarith [small e]

#print axioms count
#print axioms rows

end Weak

end YMCS.Level.PureGuard
