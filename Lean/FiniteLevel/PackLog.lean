import PackGrowth
/-!
# Logarithms and ceilings in the threshold estimate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Pack

variable {f g : ℕ → ℝ}

lemma Growth.six (h : Growth 1 f) : Growth 6 f := h.raise zero_le_one (by norm_num)

lemma Growth.ceil (h : Growth 6 f) : Growth 6 (fun r => (⌈f r⌉₊:ℝ)) := by
  refine (h.add (constant (by norm_num : (0:ℝ) ≤ 1)).six).smaller
    (fun _ => by positivity) (fun r => ?_)
  exact (Nat.ceil_lt_add_one (h.nn r)).le

lemma Growth.logs (h : Growth 6 f) (p : ∀ r, 1 ≤ f r) :
    Growth 1 (fun r => log (f r)) := by
  obtain ⟨d,v⟩ := h
  have c := ((constant (Nat.cast_nonneg (α:=ℝ) d)).left padding).add
    (padding.right (constant (by norm_num : (0:ℝ) ≤ 6)))
  refine c.smaller (fun r => log_nonneg (p r)) ?_
  intro r
  have b := pad_pos r
  have a := log_le_log (one_pos.trans_le (p r)) (v r).2
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at a
  have l := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos b) (Nat.cast_nonneg (α:=ℝ) d)
  have k := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6))
    (Nat.cast_nonneg (α:=ℝ) r)
  unfold pad at *
  linarith

lemma Growth.log_mul (h : Growth 6 (fun r => log (f r))) (k : Growth 6 (fun r => log (g r)))
    (a : ∀ r, 1 ≤ f r) (b : ∀ r, 1 ≤ g r) : Growth 6 (fun r => log (f r*g r)) := by
  refine (h.add k).smaller (fun r => log_nonneg (one_le_mul_of_one_le_of_one_le (a r) (b r))) ?_
  exact fun r => (Real.log_mul (one_pos.trans_le (a r)).ne' (one_pos.trans_le (b r)).ne').le

lemma Growth.log_add (h : Growth 6 (fun r => log (f r))) (k : Growth 6 (fun r => log (g r)))
    (a : ∀ r, 1 ≤ f r) (b : ∀ r, 1 ≤ g r) : Growth 6 (fun r => log (f r+g r)) := by
  have l := (constant (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).six
  refine (l.add (h.add k)).smaller (fun r => log_nonneg (by linarith [a r,b r])) ?_
  intro r
  have i := a r
  have j := b r
  have t := one_pos.trans_le i
  have u := one_pos.trans_le j
  have v : f r + g r ≤ 2*(f r*g r) := by
    linarith [le_mul_of_one_le_left u.le i,le_mul_of_one_le_right t.le j]
  exact (log_le_log (add_pos t u) v).trans_eq (by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul t.ne' u.ne'])

lemma hops_growth : Growth 6 (fun r => (hops r:ℝ)) := by
  have q : Growth 6 (fun r => (6:ℝ)^r) := ⟨0,fun _ => ⟨by positivity,by simp⟩⟩
  refine ((constant (by norm_num : (0:ℝ) ≤ 9)).left q).smaller (fun _ => by positivity) ?_
  intro r
  have m : hops r ≤ 3 * limit r (r+1) := Nat.mul_le_mul_left 3 (min_le_left _ _)
  refine (Nat.cast_le.mpr m).trans ?_
  unfold limit
  push_cast
  rw [pow_succ,show (6:ℝ) = 2*3 by norm_num,mul_pow]
  exact le_of_eq (by ring)

#print axioms Growth.six
#print axioms Growth.ceil
#print axioms Growth.logs
#print axioms Growth.log_mul
#print axioms Growth.log_add
#print axioms hops_growth
end Pack
end YMCS.Marked.FiniteLevel.ThinDisk
