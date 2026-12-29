import ExteriorNewton
/-! Positivity, tail estimates and time doubling for finite thermal lists. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {w : ℕ → ℝ} {s : Finset ℕ} {i m : ℕ}

lemma elem_square (hw : ∀ i, 0 ≤ w i) (s : Finset ℕ) (p : ℕ) :
    elem (fun i => w i ^ 2) p s ≤ elem w p s ^ 2 := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    cases p <;> simp [elem]
  | @insert i s hi ih =>
    cases p with
    | zero => simp [elem]
    | succ p =>
      rw [elem_insert _ _ hi,elem_insert _ _ hi]
      have e := add_le_add (ih (p+1)) (mul_le_mul_of_nonneg_left (ih p) (sq_nonneg (w i)))
      exact e.trans (by
        rw [← mul_pow]
        nlinarith only [mul_nonneg (elem_nn hw (p+1) s)
          (mul_nonneg (hw i) (elem_nn hw p s))])

lemma growing (hw : ∀ i, 0 ≤ w i) (p : ℕ) : Monotone (fun n => elem w p (range n)) := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  cases p with
  | zero => exact le_rfl
  | succ p =>
    rw [range_add_one,elem_insert _ _ notMem_range_self]
    exact le_add_of_nonneg_right (mul_nonneg (hw n) (elem_nn hw _ _))

lemma starts (hw : ∀ i, 0 ≤ w i) (p : ℕ) :
    (∏ i ∈ range p, w i) ≤ elem w p (range p) := by
  induction p with
  | zero => simp [elem]
  | succ p ih =>
    rw [prod_range_succ,range_add_one,elem_insert _ _ notMem_range_self,mul_comm]
    exact (mul_le_mul_of_nonneg_left ih (hw p)).trans (le_add_of_nonneg_left (elem_nn hw _ _))

lemma truncation (hw : ∀ i, 0 ≤ w i) (r n : ℕ) :
    (∑ i ∈ range n, w (i+r)) * (∏ i ∈ range r, w i) ≤ elem w (r+1) (range (r+n)) := by
  induction n with
  | zero => simpa using elem_nn hw (r+1) (range r)
  | succ n ih =>
    rw [sum_range_succ,add_mul,add_comm n r,← Nat.add_assoc r n 1,range_add_one,
      elem_insert _ _ notMem_range_self]
    exact add_le_add ih (mul_le_mul_of_nonneg_left
      ((starts hw r).trans (growing hw r (Nat.le_add_right r n))) (hw _))

lemma finite_tail_power (hw : ∀ i, 0 ≤ w i) (ord : Antitone w) (r n : ℕ) :
    (∑ i ∈ range n, w (i+r) ^ (r+1)) ≤ elem w (r+1) (range (r+n)) := by
  refine le_trans ?_ (truncation hw r n)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [pow_succ']
  apply mul_le_mul_of_nonneg_left _ (hw _)
  have u : w (i+r) ^ r = ∏ _ ∈ range r, w (i+r) := by simp
  rw [u]
  exact prod_le_prod (fun _ _ => hw _) fun j h => ord (by have := mem_range.mp h; omega)

lemma mass_lower (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ 1)
    (a : 1 ≤ δ) (h : (p:ℝ)*δ ≤ ∑ i ∈ s, w i) : δ^p ≤ elem w p s := by
  induction p generalizing s with
  | zero => simp [elem]
  | succ p ih =>
    have v (i : ℕ) (hi : i ∈ s) : δ^p ≤ elem w p (s.erase i) := by
      apply ih
      push_cast at h
      linarith [hu i,add_sum_erase s w hi]
    rw [elem,le_div_iff₀ (by positivity)]
    refine le_trans ?_ (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (v i hi) (hw i)))
    rw [← sum_mul,pow_succ]
    push_cast at h
    have d : 0 ≤ δ := by linarith
    linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg d p)]

end Exterior
end YMCS.Five
end
