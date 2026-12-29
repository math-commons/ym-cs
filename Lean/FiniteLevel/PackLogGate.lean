import PackAsymptotic
/-!
# Finite thermal rank if and only if a logarithmic allowance succeeds along unbounded aspects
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

open FiveBox FiveBox.CapSignal
variable {l : ℕ} {c : ℝ}

def fence (l n : ℕ) (C : ℝ) := 0 < C ∧
    ∃ m : ℕ, ∃ᶠ j in atTop, Wall.wins l n m j (1/C)
def finiteRank (l : ℕ) := ∃ r : ℕ, 0 < r ∧ ThermalBound.Scalar l r

lemma gate (o : 0 < r) (a : threshold r ≤ n) (j : C ≤ testPrice r)
    (w : passes l n C ∨ fence l n C) : ThermalBound.Scalar l r := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have h := (Arc.height_pos _ _).trans_le a
  apply (AlongTime.Window.standard_iff (l:=l) (r:=r) p).mp
  rcases w with u|⟨z,m,v⟩
  · obtain ⟨m,x⟩ := read_bound u p
    have i := scale_pos (regularGrid m) n
    obtain ⟨Y,b⟩ := (unpriced one_pos p i).lists two_pos two_pos
    exact (trigger o a).physical h p one_pos i b
      ((at_most_count b (aspect_pos n)).trans (x.trans j))
  have i := scale_pos (regularGrid m) n
  obtain ⟨Y,b⟩ := (unpriced one_pos p i).lists two_pos two_pos
  have d := one_div_pos.mpr z
  have y := Wall.share_limit p d v b
  have k := le_of_mul_le_mul_left (y.trans
    (by rw [one_div,inv_mul_cancel₀ z.ne'] : (1:ℝ) ≤ 1/C*C)) d
  exact (trigger o a).physical h p one_pos i b (k.trans j)

theorem logarithmic (a : 0 < c) (b : c * log 6 < 1)
    (w : ∃ᶠ n : ℕ in atTop, passes l n (quoteAt c n) ∨ fence l n (quoteAt c n)) :
    finiteRank l := by
  obtain ⟨n,u,o,h⟩ := (w.and_eventually (eventually_fits a b)).exists
  exact ⟨_,o,gate o h (covered c n) u⟩

theorem eventual (a : 0 < c) (v : finiteRank l) :
    ∀ᶠ n : ℕ in atTop, passes l n (quoteAt c n) ∧ fence l n (quoteAt c n) := by
  obtain ⟨r,_,s⟩ := v
  filter_upwards [(quote_grows a).eventually (eventually_gt_atTop ((r:ℝ)+1)),
    eventually_gt_atTop 0] with n b i
  have p : 0 < quoteAt c n := lt_trans (by positivity) b
  have z : (r:ℝ) < quoteAt c n := by linarith
  obtain ⟨m,t⟩ := (late_bound s (show (r:ℝ) < r+1 by linarith) (n:=n) (thin i)).exists
  have j : 1/quoteAt c n*((r:ℝ)+1) < 1 := by
    rw [one_div,inv_mul_eq_div,div_lt_one p]
    exact b
  obtain ⟨k,u⟩ := (late_bound s z (n:=n) (thin i)).exists
  exact ⟨⟨k,u.frequently⟩,p,m,((t.and (part_positive _ (grid_even m) l n 2)).mono
    fun _ q => Wall.bound_win_below (one_div_pos.mpr p) j q.1 q.2).frequently⟩

theorem log_partition_iff (a : 0 < c) (b : c * log 6 < 1) :
    (∃ᶠ n : ℕ in atTop, passes l n (quoteAt c n)) ↔ finiteRank l :=
  ⟨fun u => logarithmic a b (u.mono fun _ q => Or.inl q),
    fun v => ((eventual a v).mono fun _ q => q.1).frequently⟩

theorem log_wall_iff (a : 0 < c) (b : c * log 6 < 1) :
    (∃ᶠ n : ℕ in atTop, fence l n (quoteAt c n)) ↔ finiteRank l :=
  ⟨fun u => logarithmic a b (u.mono fun _ q => Or.inr q),
    fun v => ((eventual a v).mono fun _ q => q.2).frequently⟩

#print axioms gate
#print axioms logarithmic
#print axioms eventual
#print axioms log_partition_iff
#print axioms log_wall_iff
end Pack
end YMCS.Marked.FiniteLevel.ThinDisk
