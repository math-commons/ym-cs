import RectangleResult
/-!
# An elementary logarithmic bound for the cost of a spatial dilation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle.Quant
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}

variable {m d₀ A B C H D E G U : ℝ}
lemma log_plus (d : 0 ≤ v) : v - v*v ≤ log (1+v) := by
  have p : 0 < 1+v := by linarith
  have g := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at g
  have e : (1+v)⁻¹ ≤ 1-v+v*v := by
    rw [inv_le_iff_one_le_mul₀ p]
    linarith only [pow_nonneg d 3]
  linarith

lemma log_pair (u : Valid v) (a : ℝ) :
    log (powerPair a v) = log (1+v^a) - a*log (1+v) := by
  have p := u.1
  rw [norm_pair u,log_div (by positivity) (by positivity),Real.log_rpow (by positivity)]

lemma lower (u : Valid v) (h : 0 ≤ a) : -a*v ≤ log (powerPair a v) := by
  rw [log_pair u]
  have p := u.1
  have e := log_nonneg (show 1 ≤ 1+v^a from le_add_of_nonneg_right (by positivity))
  linarith only [e,mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by positivity : 0 < 1+v)) h]

lemma upper (u : Valid v) (h : 1 ≤ a) (e : v ≤ E) (j : v^(a-1) ≤ E) :
    log (powerPair a v) ≤ -a*v*(1-2*E) := by
  have p := u.1
  have i : v^a = v*v^(a-1) := by rw [mul_comm,← Real.rpow_add_one' p (by linarith),sub_add_cancel]
  rw [log_pair u,i]
  have t := log_le_sub_one_of_pos (by positivity : 0 < 1+v*v^(a-1))
  have z := mul_le_mul_of_nonneg_left e p
  have w := mul_le_mul_of_nonneg_left j p
  have k := mul_nonneg p (p.trans e)
  linarith only [t,w,le_mul_of_one_le_left k h,
    mul_le_mul_of_nonneg_left ((sub_le_sub_left z _).trans (log_plus p)) (zero_le_one.trans h)]

#print axioms log_plus
#print axioms log_pair
#print axioms lower
#print axioms upper
end YMCS.Marked.FiniteLevel.Rectangle.Quant
