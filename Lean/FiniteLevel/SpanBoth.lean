import SpanFirst
/-!
# Two logarithmic interpolation factors in addition to the initial logarithm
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

lemma first_expense (r : ℕ) :
    Arc.expense (scale r) (budget r (shape r))+1 ≤ 2^87 * degree r^10 * height (degree r)^2 := by
  have q := power_room (a:=52) (b:=7) (k:=1) (by decide) (by decide) r
  rw [pow_one] at q
  exact (spatial (budget_nn _ _) (start r) q).trans_eq (by ring)

lemma second_expense (r : ℕ) :
    Arc.bill (shape r) (budget r (shape r))+1 ≤ 2^122 * degree r^13 * height (degree r)^3 := by
  have q := power_room (a:=87) (b:=10) (k:=2) (by decide) (by decide) r
  have g := Arc.expense_nn (scale_ge r) (budget_nn r (shape r))
  exact (spatial g (first_expense r) q).trans_eq (by ring)

lemma freeze_cost (r : ℕ) :
    Arc.freeze r (Arc.bill (shape r) (budget r (shape r))) ≤ 2^124 * degree r^13 * height (degree r)^3 := by
  have h := degree_one r
  have t := height_ge h
  have j : degree r ≤ degree r^13 := le_self_pow₀ h (by decide)
  have e : (r:ℝ)+2 ≤ 2*degree r^13 := by
    have u : degree r = (r:ℝ)+1 := rfl
    linarith only [u,j,h]
  have z : log (degree r) ≤ height (degree r)^3 :=
    le_trans (b:=height (degree r)) (by unfold height; linarith)
      (le_self_pow₀ t (by decide))
  have v := mul_le_mul e z (log_nonneg h)
    (mul_nonneg (by norm_num) (zero_le_one.trans (h.trans j)))
  have d := one_le_mul_of_one_le_of_one_le (h.trans j) (one_le_pow₀ t (n:=3))
  unfold Arc.freeze
  linarith only [second_expense r,v,d]

#print axioms first_expense
#print axioms second_expense
#print axioms freeze_cost
end YMCS.Marked.FiniteLevel.ThinDisk.Bridge
