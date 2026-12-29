import SpanCount
/-!
# Each crossed interpolation costs at most a cubic power and one logarithm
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

theorem pay (p : 1 ≤ y) (a : 4 ≤ R) (g : R ≤ 2^24*y^3)
    (d : 0 ≤ D) (h : D+1 ≤ x) (v : x ≤ 2^100*y^14) :
    Arc.expense R D + 1 ≤ 2^35 * y^3 * height y * x := by
  have k := height_ge p
  have e := one_pos.trans_le p
  have b := one_pos.trans_le k
  have u : 0 < x := by linarith only [d,h]
  have w : (Arc.count R D:ℝ)+1 ≤ 4*(2^24*y^3)*x :=
    (samples a d h).trans (by gcongr)
  have z := mul_le_mul_of_nonneg_left (step_log p a g d h v)
    (show 0 ≤ (Arc.count R D:ℝ)+1 by positivity)
  have c := z.trans (mul_le_mul_of_nonneg_right w (by positivity))
  have s := le_mul_of_one_le_left u.le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ p (n:=3)) k)
  unfold Arc.expense
  linarith only [h,s,c,u]

theorem spatial (d : 0 ≤ D) (h : D+1 ≤ x) (v : x ≤ 2^100*degree r^14) :
    Arc.expense (scale r) D + 1 ≤ 2^35 * degree r^3 * height (degree r) * x :=
  pay (degree_one _) (scale_ge r) (scale_bound r) d h v

#print axioms pay
#print axioms spatial
end YMCS.Marked.FiniteLevel.ThinDisk.Bridge
