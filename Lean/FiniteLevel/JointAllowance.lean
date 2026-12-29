import JointLoose
/-!
# A growing allowance at the sixth root of the aspect up to logarithms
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
open Bridge (height height_ge)
def length (n : ℕ) := (n:ℝ)+1
def price (n : ℕ) :=
  (length n / (2^108 * height (length n)^4)) ^ ((1:ℝ)/6)

lemma length_one (n : ℕ) : 1 ≤ length n := by unfold length; simp

lemma price_pos (n : ℕ) : 0 < price n := by
  have k := one_pos.trans_le (height_ge (length_one n))
  have h := one_pos.trans_le (length_one n)
  unfold price
  positivity

lemma price_eq (n : ℕ) : 2^108 * price n ^ 6 * height (length n)^4 = length n := by
  have k := one_pos.trans_le (height_ge (length_one n))
  have h := one_pos.trans_le (length_one n)
  unfold price
  rw [← Real.rpow_mul_natCast (by positivity),show (1:ℝ)/6*(6:ℕ) = 1 by norm_num,rpow_one]
  field_simp

lemma growing : Tendsto price atTop atTop := by
  have g : Tendsto length atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n => height (length n)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp g)
  have u := ((Real.tendsto_exp_div_pow_atTop 4).comp h).atTop_div_const
    (show 0 < exp 1 * (2:ℝ)^108 by positivity)
  have v : Tendsto (fun n => length n / (2^108*height (length n)^4)) atTop atTop := by
    refine u.congr fun n => ?_
    have p := one_pos.trans_le (length_one n)
    dsimp only [Function.comp_apply,height]
    rw [exp_add,exp_log p]
    field_simp
  exact (tendsto_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)).comp v

#print axioms price_pos
#print axioms price_eq
#print axioms growing
end YMCS.Marked.FiniteLevel.ThinDisk.Collective
