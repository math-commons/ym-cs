import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# How many lists can touch a fixed index?

We count ordered words with repetitions and sum over possible owners.
No lattice volume, summation of spatial tails or growth assumption on
the set of sites occurs. The support-size cost is explicit.
-/

open Finset

namespace YMCS.ListRow

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- All words of a prescribed length allowed by a finite alphabet. -/
def words (F : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => (F ×ˢ words F n).image (fun u => u.1 :: u.2)

theorem mem_words {F : Finset α} {n : ℕ} {l : List α} :
    l ∈ words F n ↔ l.length = n ∧ ∀ a ∈ l, a ∈ F := by
  induction n generalizing l with
  | zero => simp [words]; exact fun h => by simp [h]
  | succ n ih =>
    cases l with
    | nil => simp [words]
    | cons a l =>
      simp [words, ih]
      tauto

theorem cons_sum (F : Finset α) (n : ℕ) {R : Type*} [AddCommMonoid R]
    (f : List α → R) :
    (∑ l ∈ words F (n+1), f l) = ∑ a ∈ F, ∑ l ∈ words F n, f (a :: l) := by
  have hi : Function.Injective (fun u : α × List α => u.1 :: u.2) := by
    rintro ⟨a,l⟩ ⟨b,t⟩ h
    simpa using h
  rw [words, sum_image hi.injOn, sum_product]

def mass (v : α → ℝ) (l : List α) := (l.map v).prod

theorem all_words (F : Finset α) (v : α → ℝ) (n : ℕ) :
    ∑ l ∈ words F n, mass v l = (∑ a ∈ F, v a)^n := by
  induction n with
  | zero => simp [words, mass]
  | succ n ih =>
    rw [cons_sum, pow_succ', ← ih, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    simp [mass]

omit [DecidableEq α] in
lemma mass_nonneg {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) (l : List α) : 0 ≤ mass v l := by
  induction l with
  | nil => simp [mass]
  | cons a l ih => exact mul_nonneg (hv a) ih

def hits (S : α → Finset ι) (x : ι) (l : List α) : Prop := ∃ a ∈ l, x ∈ S a

instance (S : α → Finset ι) (x : ι) (l : List α) : Decidable (hits S x l) := by
  unfold hits
  infer_instance

def hitSum (F : Finset α) (S : α → Finset ι) (x : ι) (v : α → ℝ) (n : ℕ) :=
  ∑ l ∈ words F n, if hits S x l then mass v l else 0

omit [DecidableEq α] in
lemma split_hit (S : α → Finset ι) (x : ι) {v : α → ℝ} (hv : ∀ a, 0 ≤ v a)
    (a : α) (l : List α) :
    (if hits S x (a :: l) then mass v (a :: l) else 0) ≤
      (if x ∈ S a then v a else 0) * mass v l +
      v a * (if hits S x l then mass v l else 0) := by
  have hit : hits S x (a :: l) ↔ x ∈ S a ∨ hits S x l := by simp [hits]
  have h := mul_nonneg (hv a) (mass_nonneg hv l)
  have m : mass v (a :: l) = v a * mass v l := rfl
  by_cases hx : x ∈ S a <;> by_cases hl : hits S x l <;> simp [hit, hx, hl, m, h]

lemma hit_step (F : Finset α) (S : α → Finset ι) (x : ι)
    {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) (n : ℕ) :
    hitSum F S x v (n+1) ≤
      (∑ a ∈ F with x ∈ S a, v a) * (∑ a ∈ F, v a)^n +
      (∑ a ∈ F, v a) * hitSum F S x v n := by
  unfold hitSum
  rw [cons_sum, ← all_words, sum_filter, sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum (fun l _ => split_hit S x hv a l)

theorem by_length (F : Finset α) (S : α → Finset ι) (x : ι)
    {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) (n : ℕ) :
    hitSum F S x v (n+1) ≤
      (n+1 : ℝ) * (∑ a ∈ F with x ∈ S a, v a) * (∑ a ∈ F, v a)^n := by
  induction n with
  | zero =>
    refine (hit_step F S x hv 0).trans ?_
    have e : hitSum F S x v 0 = 0 := by simp [hitSum, words, hits]
    simp [e]
  | succ n ih =>
    refine (hit_step F S x hv (n+1)).trans ?_
    have nn := sum_nonneg (s := F) (fun a _ => hv a)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih nn)).trans_eq ?_
    push_cast
    ring

/-- Sum across every possible owner e, allowing tags x that are not owners. -/
def total (O : Finset ι) (F : Finset α) (S : α → Finset ι) (x : ι)
    (v : α → ℝ) (n : ℕ) :=
  ∑ e ∈ O, hitSum (F.filter (fun a => e ∈ S a)) S x v n

omit [DecidableEq α] in
lemma marked_sum (O : Finset ι) (F : Finset α) (S : α → Finset ι)
    (x : ι) {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) :
    (∑ e ∈ O, ∑ a ∈ F with e ∈ S a ∧ x ∈ S a, v a) ≤
    ∑ a ∈ F with x ∈ S a, ((S a).card : ℝ) * v a := by
  have eq (e : ι) :
      (∑ a ∈ F with e ∈ S a ∧ x ∈ S a, v a) =
      ∑ a ∈ F with x ∈ S a, if e ∈ S a then v a else 0 := by
    rw [← sum_filter, filter_filter]
    simp only [and_comm]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hv a)
  exact_mod_cast card_le_card (show O.filter (fun e => e ∈ S a) ⊆ S a from
    fun _ he => (mem_filter.mp he).2)

theorem owner_count (O : Finset ι) (F : Finset α) (S : α → Finset ι) (x : ι)
    {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) {C : ℝ} (hc : 0 ≤ C)
    (rows : ∀ e ∈ O, (∑ a ∈ F with e ∈ S a, v a) ≤ C)
    (root : (∑ a ∈ F with x ∈ S a, ((S a).card : ℝ) * v a) ≤ C)
    (n : ℕ) :
    total O F S x v (n+1) ≤ (n+1 : ℝ) * C^(n+1) := by
  calc
    _ ≤ ∑ e ∈ O, ((n+1 : ℝ) * C^n) * ∑ a ∈ F with e ∈ S a ∧ x ∈ S a, v a := by
      apply sum_le_sum
      intro e he
      refine (by_length _ _ _ hv n).trans ?_
      rw [filter_filter]
      have nn : 0 ≤ ∑ a ∈ F with e ∈ S a ∧ x ∈ S a, v a :=
        sum_nonneg (fun a _ => hv a)
      have h' := pow_le_pow_left₀ (sum_nonneg (fun a _ => hv a)) (rows e he) n
      rw [mul_right_comm (n+1 : ℝ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' (by positivity)) nn
    _ ≤ _ := by
      rw [← mul_sum, pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left ((marked_sum O F S x hv).trans root) (by positivity)

/-- The n! of the ordered list absorbs the choice of distinguished
occurrence. Here z is the coefficient of Q² in the one-variable bound.
The argument is valid even at z = 0. -/
theorem sum_long {f : ℕ → ℝ} {C z : ℝ} (hc : 0 ≤ C) (hz : 0 ≤ z)
    (counts : ∀ n, f (n+1) ≤ (n+1 : ℝ) * C^(n+1)) (m : ℕ) :
    (∑ n ∈ range m, f (n+2) * z^n / ((n+2).factorial : ℝ)) ≤
      C^2 * Real.exp (C*z) := by
  have bound (n : ℕ) :
      f (n+2) * z^n / ((n+2).factorial : ℝ) ≤ C^2 * ((C*z)^n / (n.factorial : ℝ)) := by
    calc
      _ ≤ ((↑(n+1 : ℕ) + 1 : ℝ) * C^(n+2)) * z^n / ((n+2).factorial : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (counts (n+1)) (by positivity))
          (by positivity)
      _ = C^2 * ((C*z)^n / ((n+1).factorial : ℝ)) := by
        rw [Nat.factorial_succ (n+1), mul_pow, pow_add]
        push_cast
        field_simp
      _ ≤ _ := by
        have e : (n.factorial : ℝ) ≤ ((n+1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          exact le_mul_of_one_le_left (by positivity) (by simp)
        gcongr
  refine (sum_le_sum (fun n _ => bound n)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (mul_nonneg hc hz) m)
    (sq_nonneg _)

end YMCS.ListRow
