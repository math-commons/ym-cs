import JointFitPrice
/-!
# The relaxed criterion characterizes finite rank without a prescribed ceiling
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Collective
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Recenter
open FiveBox FiveBox.CapSignal
open Pack (finiteRank fence)
theorem success (u : 2 ≤ price n) (w : passes l n (price n) ∨ fence l n (price n)) :
    ThermalBound.Scalar l (relaxed ⌈price n⌉₊) :=
  gate (Nat.succ_pos _) (include_rank _) (fit u)
    ((Nat.le_ceil _).trans (le_add_of_nonneg_right (by norm_num))) w

theorem sufficient (w : ∃ᶠ n : ℕ in atTop, passes l n (price n) ∨ fence l n (price n)) :
    finiteRank l := by
  obtain ⟨n,v,p⟩ := (w.and_eventually (growing.eventually (eventually_ge_atTop 2))).exists
  exact ⟨_,Nat.succ_pos _,success p v⟩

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

#print axioms success
#print axioms sufficient
#print axioms eventual
#print axioms partition_growth
#print axioms wall_growth
end YMCS.Marked.FiniteLevel.ThinDisk.Collective
