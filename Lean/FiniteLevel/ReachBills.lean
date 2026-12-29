import ReachInitial
/-!
# Two long continuations and one short continuation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Recenter
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Bridge

lemma height_loss (r : ℕ) : heightLoss r (reach r) ≤ 2^29 * degree r^3 * height (degree r) := by
  have k := log_nonneg (degree_one r)
  have e : log (degree r) ≤ height (degree r) := by unfold height; linarith
  have a := reach_le r
  have g := zero_le_one.trans (degree_one r)
  have q := reach_four r
  unfold heightLoss rate
  calc
    _ ≤ 128 * height (degree r) * (4 * (2^20 * degree r^3)) := by gcongr; linarith
    _ = _ := by ring

lemma both (r : ℕ) : need r (reach r)+1 ≤ 2^44 * degree r^4 * height (degree r)^2 := by
  have g := degree_one r
  have u := zero_le_one.trans g
  have h := height_ge g
  have e : log (degree r) ≤ height (degree r) := by unfold height; linarith
  have p : degree r ≤ degree r^4 := le_self_pow₀ g (by decide)
  have v := mul_le_mul p e (log_nonneg g) (u.trans p)
  have m := mul_le_mul_of_nonneg_left (height_loss r) u
  have z := mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide : 2 ≠ 0)) (u.trans p)
  have j := mul_nonneg (u.trans p) (zero_le_one.trans h)
  unfold need loss
  linarith only [m,v,z,j,precision_bound r]

lemma short_bound (r : ℕ) :
    crossCost r (reach r)+1 ≤ 2^59 * degree r^4 * height (degree r)^3 := by
  have q := power_room (a:=44) (b:=4) (k:=2) (by decide) (by decide) r
  exact (pay_short (degree_one r) (need_nn r (reach_four r)) (both r) q).trans_eq (by ring)

lemma total_bound (r : ℕ) :
    total r (reach r)+1 ≤ 2^94 * degree r^7 * height (degree r)^4 := by
  have q := power_room (a:=59) (b:=4) (k:=3) (by decide) (by decide) r
  have g := reach_four r
  exact (pay (degree_one r) (by linarith) (reach_price r).2 (cross_nn r g)
    (short_bound r) q).trans_eq (by ring)

#print axioms height_loss
#print axioms both
#print axioms short_bound
#print axioms total_bound
end YMCS.Marked.FiniteLevel.ThinDisk.Recenter
