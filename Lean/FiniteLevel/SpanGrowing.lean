import SpanFits
/-!
# Arbitrarily large aspects with a growing thermal allowance are equivalent to finite rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Bridge
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

open FiveBox FiveBox.CapSignal
open Pack (finiteRank fence)
lemma gate (o : 0 < r) (a : threshold r ≤ n) (j : C ≤ testPrice r)
    (w : passes l n C ∨ fence l n C) : ThermalBound.Scalar l r := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  rcases w with u|⟨z,m,v⟩
  · obtain ⟨m,x⟩ := read_bound u p
    have i := scale_pos (regularGrid m) n
    obtain ⟨Y,b⟩ := (unpriced one_pos p i).lists two_pos two_pos
    exact input o a p i b
      ((at_most_count b (aspect_pos n)).trans (x.trans j))
  have i := scale_pos (regularGrid m) n
  obtain ⟨Y,b⟩ := (unpriced one_pos p i).lists two_pos two_pos
  have d := one_div_pos.mpr z
  have y := Wall.share_limit p d v b
  have k := le_of_mul_le_mul_left (y.trans
    (by rw [one_div,inv_mul_cancel₀ z.ne'] : (1:ℝ) ≤ 1/C*C)) d
  exact input o a p i b (k.trans j)


theorem success (u : 2 ≤ price n) (w : passes l n (price n) ∨ fence l n (price n)) :
    ThermalBound.Scalar l ⌈price n⌉₊ :=
  gate (Nat.ceil_pos.mpr (price_pos n)) (fit u)
    ((Nat.le_ceil _).trans (le_add_of_nonneg_right (by norm_num))) w

theorem sufficient (w : ∃ᶠ n : ℕ in atTop, passes l n (price n) ∨ fence l n (price n)) :
    finiteRank l := by
  obtain ⟨n,v,p⟩ := (w.and_eventually (growing.eventually (eventually_ge_atTop 2))).exists
  exact ⟨_,Nat.ceil_pos.mpr (price_pos n),success p v⟩

theorem eventual (v : finiteRank l) :
    ∀ᶠ n : ℕ in atTop, passes l n (price n) ∧ fence l n (price n) := by
  obtain ⟨r,_,s⟩ := v
  filter_upwards [growing.eventually (eventually_gt_atTop ((r:ℝ)+1)),
    eventually_gt_atTop 0] with n b i
  have p : 0 < price n := lt_trans (by positivity) b
  have z : (r:ℝ) < price n := by linarith
  obtain ⟨m,t⟩ := (late_bound s (show (r:ℝ) < r+1 by linarith) (n:=n) (thin i)).exists
  have j : 1/price n*((r:ℝ)+1) < 1 := by
    rw [one_div,inv_mul_eq_div,div_lt_one p]
    exact b
  obtain ⟨k,u⟩ := (late_bound s z (n:=n) (thin i)).exists
  exact ⟨⟨k,u.frequently⟩,p,m,((t.and (part_positive _ (grid_even m) l n 2)).mono
    fun _ q => Wall.bound_win_below (one_div_pos.mpr p) j q.1 q.2).frequently⟩


theorem partition_growth : (∃ᶠ n : ℕ in atTop, passes l n (price n)) ↔ finiteRank l :=
  ⟨fun g => sufficient (g.mono fun _ h => Or.inl h),
    fun w => ((eventual w).mono fun _ h => h.1).frequently⟩

theorem wall_growth : (∃ᶠ n : ℕ in atTop, fence l n (price n)) ↔ finiteRank l :=
  ⟨fun g => sufficient (g.mono fun _ h => Or.inr h),
    fun w => ((eventual w).mono fun _ h => h.2).frequently⟩

#print axioms gate
#print axioms success
#print axioms sufficient
#print axioms eventual
#print axioms partition_growth
#print axioms wall_growth
end YMCS.Marked.FiniteLevel.ThinDisk.Bridge
