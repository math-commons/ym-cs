import ExteriorList
/-! Removing any r indices costs at most the first r weights. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {w : ℕ → ℝ} {s : Finset ℕ} {i m : ℕ}

lemma top_sum (h : UnitList w) (s : Finset ℕ) :
    ∑ i ∈ s, w i ≤ ∑ i ∈ range s.card, w i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s a ih =>
    have b : i ∉ s := fun u => lt_irrefl _ (a i u)
    have d : s.card ≤ i := by
      have v : s ⊆ range i := fun j hj => mem_range.mpr (a j hj)
      simpa using card_le_card v
    rw [sum_insert b,card_insert_of_notMem b,sum_range_succ,add_comm]
    exact add_le_add ih (h.order d)

lemma retained (h : UnitList w) (hs : s ⊆ range (r+n)) (hc : n ≤ s.card) :
    (∑ i ∈ range n, w (i+r)) ≤ ∑ i ∈ s, w i := by
  have a : (range (r+n) \ s).card ≤ r := by rw [card_sdiff_of_subset hs,card_range]; omega
  have v := (top_sum h _).trans (sum_le_sum_of_subset_of_nonneg (range_mono a)
    fun i _ _ => h.nn i)
  have e := sum_sdiff hs (f := w)
  rw [sum_range_add] at e
  simp_rw [add_comm r] at e v
  linarith

lemma drawn (h : UnitList w) (hs : s ⊆ range (r+n)) (hc : n+p ≤ s.card+1) :
    (∑ i ∈ range n, w (i+r))^p ≤ (p.factorial:ℝ) * elem w p s := by
  induction p generalizing s with
  | zero => simp [elem]
  | succ p ih =>
    have b := retained h hs (show n ≤ s.card by omega)
    have u (i : ℕ) (hi : i ∈ s) : (∑ j ∈ range n, w (j+r))^p ≤
        (p.factorial:ℝ) * elem w p (s.erase i) :=
      ih ((erase_subset i s).trans hs) (by rw [card_erase_of_mem hi]; omega)
    have v := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (u i hi) (h.nn i))
    simp only [mul_left_comm (w _) (p.factorial:ℝ)] at v
    rw [← sum_mul,← mul_sum,unroll] at v
    rw [pow_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    refine (mul_le_mul_of_nonneg_right b (pow_nonneg
      (sum_nonneg fun _ _ => h.nn _) p)).trans (v.trans ?_)
    exact le_of_eq (by ring)

theorem tail_factorial (h : UnitList w) (r : ℕ) :
    (∑' i, w (i+r))^r ≤ (r.factorial:ℝ) * u w (r+1) := by
  have v := (summable_nat_add_iff r).mpr h.sum
  apply le_of_tendsto' (v.hasSum.tendsto_sum_nat.pow r)
  intro n
  by_cases z : r+n = 0
  · have e : r = 0 := by omega
    subst r
    have t := u_top h 0
    simpa using t
  let s := (range (r+n)).erase 0
  have i : 0 ∈ range (r+n) := mem_range.mpr (by omega)
  have a : n+r ≤ s.card+1 := by unfold s; rw [card_erase_of_mem i,card_range]; omega
  have b := drawn h (erase_subset _ _) a
  have c : elem w r s ≤ elem w (r+1) (range (r+n)) := by
    have d := elem_insert r w (notMem_erase 0 (range (r+n)))
    rw [insert_erase i,h.first,one_mul] at d
    rw [d]
    exact le_add_of_nonneg_left (elem_nn h.nn _ _)
  exact b.trans (mul_le_mul_of_nonneg_left (c.trans (elem_le h _ _)) (by positivity))

end Exterior
end YMCS.Five
end
