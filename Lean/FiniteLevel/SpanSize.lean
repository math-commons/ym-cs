import SpanGate
/-!
# Elementary envelopes for the spatial reach and the logarithmic overhead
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

def shape (r : ℕ) := Corner.aspect r
def scale (r : ℕ) := radius (shape r)
def height (p : ℝ) := 1 + log p

lemma height_ge (h : 1 ≤ x) : 1 ≤ height x :=
  le_add_of_nonneg_right (log_nonneg h)

lemma height_le (h : 1 ≤ x) : height x ≤ x := by
  unfold height
  linarith only [Real.log_le_sub_one_of_pos (one_pos.trans_le h)]

lemma height_cube (h : 1 ≤ x) : height x ^ 3 ≤ 2^7*x := by
  have p := one_pos.trans_le h
  have k : height x ≤ 3 * exp (height x / 3) := by
    linarith only [Real.add_one_le_exp (height x / 3)]
  have g := pow_le_pow_left₀ (zero_le_one.trans (height_ge h)) k 3
  rw [mul_pow,← Real.exp_nat_mul,
    show ((3:ℕ):ℝ)*(height x/3) = height x by push_cast; ring,
    height,exp_add,exp_log p] at g
  unfold height
  linarith only [g,mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le p.le,p]

lemma shape_bound (r : ℕ) : degree (shape r) ≤ 2^21 * degree r ^ 3 := by
  have g : (shape r:ℝ) ≤ 2^20 * degree r ^ 3 := by
    unfold degree shape
    exact_mod_cast Corner.cubic r
  have q : 1 ≤ degree r ^ 3 := one_le_pow₀ (degree_one _)
  change (shape r:ℝ)+1 ≤ _
  linarith only [g,q]

lemma scale_bound (r : ℕ) : scale r ≤ 2^24 * degree r ^ 3 := by
  unfold scale radius
  linarith only [shape_bound r]

lemma scale_ge (r : ℕ) : 4 ≤ scale r := Arc.four _

#print axioms height_ge
#print axioms height_le
#print axioms height_cube
#print axioms shape_bound
#print axioms scale_bound
end YMCS.Marked.FiniteLevel.ThinDisk.Bridge
