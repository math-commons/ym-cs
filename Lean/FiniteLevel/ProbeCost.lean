import ProbeScale
/-!
# Explicit costs of extrapolation from the adjacent slice
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace ConvexMesh
namespace SingleCut

variable {d k m : ℕ} {b : ℝ}
def loss (b : ℝ) (m : ℕ) :=
  288*allowance m + 3*(3*allowance m + (16*width b m)^2)

lemma Scale.loss_nn (s : Scale d b m) : 0 ≤ loss b m := by
  unfold loss
  have := s.positive
  positivity

lemma Scale.lower_cost (s : Scale d b m) :
    288*allowance m + 8*m*loss b m ≤ price b m := by
  have q : (0:ℝ) < m := Nat.cast_pos.mpr s.pos
  have a : 297*allowance m ≤ 1/(m:ℝ)^2 := by
    unfold allowance
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [sq_nonneg (m:ℝ)]
  have z : 1/m ≤ b^4/m := div_le_div_of_nonneg_right (one_le_pow₀ s.one) q.le
  have u : 8*(m:ℝ) * (1/(m:ℝ)^2) = 8/m := by field_simp
  have f : 8*(m:ℝ) * (3*(16*width b m)^2) = 24576*b^4/m := by
    unfold width
    field_simp
    ring
  have w : 8/m = 8*(1/(m:ℝ)) := by ring
  unfold loss price
  rw [mul_div_assoc]
  rw [mul_div_assoc] at f
  linarith only [s.tight,z,u,w,f,mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 8*(m:ℝ)),
    one_div_pos.mpr q]

lemma Scale.upper_cost (s : Scale d b m) :
    (1+b^3/m) * ((d:ℝ)+288*allowance m) ≤ d+price b m := by
  have q : (0:ℝ) < m := Nat.cast_pos.mpr s.pos
  have p := zero_lt_one.trans_le s.one
  have a : (d:ℝ)+288*allowance m ≤ b := by linarith only [s.base,s.unit]
  have o : 1/m ≤ b^4/m := div_le_div_of_nonneg_right (one_le_pow₀ s.one) q.le
  have z := mul_le_mul_of_nonneg_left a (show 0 ≤ b^3/m by positivity)
  rw [show b^3/m * b = b^4/m by ring] at z
  unfold price
  rw [add_mul,mul_div_assoc]
  linarith only [s.tight,o,z,one_div_pos.mpr q]

lemma Scale.price_room (s : Scale d b m) : 288*allowance m ≤ price b m :=
  (le_add_of_nonneg_right (mul_nonneg (by positivity) s.loss_nn)).trans s.lower_cost

end SingleCut

#print axioms SingleCut.Scale.loss_nn
#print axioms SingleCut.Scale.lower_cost
#print axioms SingleCut.Scale.upper_cost
#print axioms SingleCut.Scale.price_room

end FiveBox
end YMCS.Marked.FiniteLevel
