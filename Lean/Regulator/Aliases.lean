import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
open Finset

/-!
# Uniform alias estimates for the symmetric kernel

The finite sums do not depend on a choice of half-open convention for
the boundary aliases. The only costs are three one-dimensional sums.
-/

namespace YMCS.Aliases
noncomputable section

def w (i : ℤ) := 1 / (1 + (i.natAbs : ℝ))^2

lemma next (m : ℕ) :
    1 / (1 + ((m:ℝ)+1))^2 ≤ 1 / (1+(m:ℝ)) - 1 / (1+(m+1:ℝ)) := by
  field_simp
  linarith

lemma interval (m : ℕ) :
    ∑ i ∈ Icc (-(m:ℤ)) (m:ℤ), w i ≤ 3 - 2/(1+(m:ℝ)) := by
  induction m with
  | zero => norm_num [w]
  | succ m ih =>
    have eq : Icc (-((m+1:ℕ):ℤ)) ((m+1:ℕ):ℤ) =
        insert (-((m+1:ℕ):ℤ)) (insert ((m+1:ℕ):ℤ) (Icc (-(m:ℤ)) m)) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    rw [eq, sum_insert, sum_insert]
    · have neg : w (-((m+1:ℕ):ℤ)) = w ((m+1:ℕ):ℤ) := by simp only [w,Int.natAbs_neg]
      rw [neg, show w ((m+1:ℕ):ℤ) = 1/(1+((m:ℝ)+1))^2 by rw [w,Int.natAbs_natCast,Nat.cast_add_one],Nat.cast_add_one]
      rw [show 2 / (1+(m:ℝ)) = 2 * (1/(1+(m:ℝ))) by ring] at ih
      rw [show 2 / (1+((m:ℝ)+1)) = 2 * (1/(1+((m:ℝ)+1))) by ring]
      linarith [next m]
    · simp
    · simp only [mem_insert,mem_Icc]
      omega

theorem line (S : Finset ℤ) : ∑ i ∈ S, w i ≤ 3 := by
  let m := S.sup Int.natAbs
  have hs : S ⊆ Icc (-(m:ℤ)) (m:ℤ) := by
    intro i hi
    have le : i.natAbs ≤ m := le_sup hi
    rw [mem_Icc]
    omega
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => ?_)).trans
    ((interval m).trans (sub_le_self _ (by positivity)))
  unfold w
  positivity

abbrev Index := ℤ × ℤ × ℤ
def W (p : Index) := w p.1 * w p.2.1 * w p.2.2

theorem cube (S : Finset Index) : ∑ p ∈ S, W p ≤ 27 := by
  let A := S.image Prod.fst
  let B := S.image (fun p => p.2.1)
  let C := S.image (fun p => p.2.2)
  have hs : S ⊆ A ×ˢ B ×ˢ C := fun p hp => mem_product.mpr
    ⟨mem_image_of_mem _ hp,mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩⟩
  have nn (S : Finset ℤ) : 0 ≤ ∑ i ∈ S, w i :=
    sum_nonneg (fun i _ => by unfold w; positivity)
  refine (sum_le_sum_of_subset_of_nonneg hs
    (fun p _ _ => by unfold W w; positivity)).trans ?_
  rw [sum_product]
  simp_rw [sum_product, W, ← mul_sum, ← sum_mul]
  have h := mul_le_mul (mul_le_mul (line A) (line B) (nn _) (by norm_num)) (line C)
    (nn _) (by norm_num)
  rw [← sum_mul_sum]
  norm_num at h
  exact h

def length (m : Index) : ℝ :=
  1 + m.1.natAbs + m.2.1.natAbs + m.2.2.natAbs

lemma length_pos (m : Index) : 0 < length m := by unfold length; positivity

theorem decay (m : Index) : length m ^ 2 * (W m)^2 ≤ W m := by
  let a : ℝ := m.1.natAbs
  let b : ℝ := m.2.1.natAbs
  let c : ℝ := m.2.2.natAbs
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have h : length m ≤ (1+a)*(1+b)*(1+c) := by
    change 1+a+b+c ≤ _
    nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) hc]
  change length m ^ 2 * ((1 / (1+a)^2) * (1 / (1+b)^2) * (1 / (1+c)^2))^2 ≤ _
  have h1 := pow_le_pow_left₀ (length_pos m).le h 2
  refine (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans ?_
  unfold W w
  dsimp [a,b,c]
  apply le_of_eq
  field_simp

/-- Aliases can use either representative at
the boundary of the centered cube. Up to three differences are
allowed, since the multiplier includes one inverse length. -/
theorem derivatives (S : Finset Index) (u : ℕ) (hu : u ≤ 3) :
    ∑ m ∈ S, length m ^ u / length m * (W m)^2 ≤ 27 := by
  apply le_trans _ (cube S)
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (decay i)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_iff₀ (length_pos i), ← pow_succ]
  apply pow_le_pow_right₀ _ hu
  unfold length
  linarith [Nat.cast_nonneg (α := ℝ) i.1.natAbs, Nat.cast_nonneg (α := ℝ) i.2.1.natAbs,
    Nat.cast_nonneg (α := ℝ) i.2.2.natAbs]

/-- Combine the normalized bound for each alias with the conversion
from unitary Fourier coordinates back to unscaled links. -/
theorem unscaled (S : Finset Index) {u : ℕ} (hu : u ≤ 3) (v : Index → ℝ)
    {C b : ℝ} (hc : 0 ≤ C) (hb : 0 < b)
    (bound : ∀ m ∈ S, v m ≤ C/b^u * (length m ^ u / length m * (W m)^2)) :
    (∑ m ∈ S, v m) / b^2 ≤ (27*C)/b^(2+u) := by
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum bound) (sq_nonneg _)) ?_
  rw [← mul_sum]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (derivatives S u hu) (by positivity : 0 ≤ C/b^u))
    (sq_nonneg b)).trans ?_
  rw [pow_add]
  apply le_of_eq
  ring

end

end YMCS.Aliases
