import SingleBare

/-!
# Bounds on the probability of distinct draws in terms of the entire omitted mass
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

open Slab
variable {w : ℕ → ℝ} {I : Finset ℕ}

lemma all_distinct (a : UnitList w) (r : ℕ) (I : Finset ℕ) :
    (r.factorial:ℝ) * elem w r I ≤ mass w ^ r := by
  induction r generalizing I with
  | zero => simp [elem]
  | succ r ih =>
    have b := sum_le_sum (s:=I) (fun i _ => mul_le_mul_of_nonneg_left
      (ih (I.erase i)) (a.nn i))
    simp only [mul_left_comm (w _) (r.factorial:ℝ)] at b
    rw [← sum_mul,← mul_sum,unroll] at b
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ']
    have d : (∑ i ∈ I, w i) ≤ mass w := a.sum.sum_le_tsum _ (fun i _ => a.nn i)
    refine le_trans (le_of_eq ?_) (b.trans
      (mul_le_mul_of_nonneg_right d (pow_nonneg (zero_le_one.trans (mass_one a)) r)))
    ring

lemma last_outside (a : UnitList w) (r n : ℕ) :
    (r.factorial:ℝ) * elem w (r+1) (range (r+n)) ≤
      (∑ i ∈ range n, w (i+r)) * mass w ^ r := by
  induction n with
  | zero => simp [Slab.elem_short w r (r+1) (by omega)]
  | succ n ih =>
    rw [← Nat.add_assoc r n 1,range_add_one,elem_insert _ _ notMem_range_self,
      sum_range_succ,add_mul,add_comm n r,mul_add,mul_left_comm _ (w _)]
    exact add_le_add ih (mul_le_mul_of_nonneg_left (all_distinct a r _) (a.nn _))

theorem upper_draw (a : UnitList w) (r : ℕ) :
    (r.factorial:ℝ) * u w (r+1) ≤ (∑' i, w (i+r)) * mass w ^ r := by
  apply le_of_tendsto' ((u_limit a _).const_mul _)
  intro n
  have h : Summable (fun i => w (i+r)) := (summable_nat_add_iff r).mpr a.sum
  exact (mul_le_mul_of_nonneg_left (growing a.nn _ (Nat.le_add_left n r))
    (by positivity : (0:ℝ) ≤ r.factorial)).trans ((last_outside a r n).trans
      (mul_le_mul_of_nonneg_right (h.sum_le_tsum _ (fun i _ => a.nn _))
        (pow_nonneg (one_pos.trans_le (mass_one a)).le _)))

lemma after_first (a : UnitList w) (r n : ℕ) :
    (∑ i ∈ range (r+n), w i) * (∑ i ∈ range n, w (i+r))^r ≤
      ((r+1).factorial:ℝ) * elem w (r+1) (range (r+n)) := by
  have h (i) (e : i ∈ range (r+n)) :
      (∑ j ∈ range n, w (j+r))^r ≤ (r.factorial:ℝ) * elem w r ((range (r+n)).erase i) :=
    drawn a (erase_subset i _) (by rw [card_erase_of_mem e,card_range]; omega)
  have v := sum_le_sum fun i e => mul_le_mul_of_nonneg_left (h i e) (a.nn i)
  simp only [mul_left_comm (w _) (r.factorial:ℝ)] at v
  rw [← sum_mul,← mul_sum,unroll] at v
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact v.trans_eq (by ring)

theorem lower_draw (a : UnitList w) (r : ℕ) :
    mass w * (∑' i, w (i+r))^r ≤ ((r+1).factorial:ℝ) * u w (r+1) := by
  have h : Summable (fun i => w (i+r)) := (summable_nat_add_iff r).mpr a.sum
  have b : Tendsto (fun n => r+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n r) tendsto_id
  exact le_of_tendsto_of_tendsto'
    ((a.sum.hasSum.tendsto_sum_nat.comp b).mul (h.hasSum.tendsto_sum_nat.pow r))
    (((u_limit a (r+1)).comp b).const_mul _) (after_first a r)

#print axioms all_distinct
#print axioms last_outside
#print axioms upper_draw
#print axioms after_first
#print axioms lower_draw

end YMCS.Five.Exterior.OneSquare
