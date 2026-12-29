import SpanBoth
/-!
# An explicit universal polynomial for the sufficient two-time aspect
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

theorem polylog (r : ℕ) :
    (threshold r:ℝ)+1 ≤ 2^125 * degree r^14 * height (degree r)^3 := by
  have h := degree_one r
  have p := one_pos.trans_le h
  have k := height_ge h
  have a : 1 ≤ degree r ^ 2 := one_le_pow₀ h
  have v : degree r ^ 2 ≤ degree r ^ 14 * height (degree r)^3 :=
    (pow_le_pow_right₀ h (show 2 ≤ 14 by decide)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ k))
  have m := mul_le_mul_of_nonneg_left (freeze_cost r) p.le
  have u := Arc.freeze_nn (Arc.bill_nn (shape r) (budget_nn r (shape r))) r
  have z := Nat.ceil_lt_add_one (show 0 ≤ 256*(degree r)^2 +
    degree r * Arc.freeze r (Arc.bill (shape r) (budget r (shape r))) by positivity)
  change ((⌈256*(degree r)^2 + degree r * Arc.freeze r
    (Arc.bill (shape r) (budget r (shape r)))⌉₊ + 1 : ℕ):ℝ)+1 ≤ _
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [m,v,z,a]

theorem polynomial (r : ℕ) : threshold r + 1 ≤ 2^132 * (r+1)^15 := by
  have p := one_pos.trans_le (degree_one r)
  have v := mul_le_mul_of_nonneg_left (height_cube (degree_one r))
    (show 0 ≤ (2:ℝ)^125 * degree r^14 by positivity)
  have z : (threshold r:ℝ)+1 ≤ 2^132 * degree r^15 :=
    (polylog r).trans (v.trans_eq (by ring))
  unfold degree at z
  exact_mod_cast z

#print axioms polylog
#print axioms polynomial
end YMCS.Marked.FiniteLevel.ThinDisk.Bridge
