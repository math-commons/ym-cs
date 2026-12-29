import GibbsDifference
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Conditioning Function
variable {I J E : Type} [DecidableEq I] [NormedAddCommGroup E] {R b N : ℝ}
    {P h : (I → E) → ℝ} {H : I → I → ℝ} {a : I → ℝ}

def mask (s : Finset I) (x : I → E) (i : I) := if i ∈ s then x i else 0

lemma mask_in {x : I → E} (hx : x ∈ box I R) (r : 0 ≤ R) (s : Finset I) :
    mask s x ∈ box I R := by
  intro i
  unfold mask
  split
  · exact hx i
  · exact mem_closedBall_self r

lemma mask_cont (s : Finset I) : Continuous (mask (E := E) s) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ s
  · simp only [mask,if_pos h]
    exact continuous_apply i
  · simp only [mask,if_neg h]
    exact continuous_const

lemma mask_add (s : Finset I) (i : I) (x : I → E) :
    mask (insert i s) x = update (mask s x) i (x i) := by
  funext j
  by_cases h : j = i
  · subst j; simp [mask]
  · simp [mask,h]

lemma mask_update (s : Finset I) (i : I) (x : I → E) (z : E) :
    mask s (update x i z) = if i ∈ s then update (mask s x) i z else mask s x := by
  funext j
  by_cases h : j = i
  · subst j; split <;> simp_all [mask]
  · split <;> simp [mask,h]

lemma mask_bound (l : Lip R h a) (p : ∀ i, 0 ≤ a i) (r : 0 ≤ R)
    {x : I → E} (hx : x ∈ box I R) (s : Finset I) :
    |h (mask s x)-h 0| ≤ R*∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty =>
    have e : mask ∅ x = 0 := by funext; simp [mask]
    simp [e]
  | @insert i s n ih =>
    rw [mask_add,sum_insert n,mul_add]
    refine (abs_sub_le _ _ _).trans (add_le_add ?_ ih)
    refine (l _ (mask_in hx r s) _ _ (hx i)).trans ?_
    rw [show mask s x i = 0 by simp [mask,n],mul_comm R]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp (hx i)) (p i)

variable [Fintype I]
lemma all_on (x : I → E) : mask univ x = x := by funext; simp [mask]

theorem Lip.bound (l : Lip R h a) (p : ∀ i, 0 ≤ a i) (r : 0 ≤ R)
    {x : I → E} (hx : x ∈ box I R) {δ : ℝ} (W : Cell I J δ) :
    |h x-h 0| ≤ R*cost W a := by
  have e := mask_bound l p r hx univ
  rw [all_on] at e
  exact e.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    le_mul_of_one_le_left (p i) (W.floor i)) r)

end YMCS.Gibbs
end
