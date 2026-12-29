import HeatBias
set_option autoImplicit false
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace YMCS.Conditioning
variable {I J : Type} [Fintype I] {K C δ : ℝ}

/-- Separation of distinct copies is only needed within a fiber.
Distance zero between distinct components at the same site is fine. -/
structure Cover (I J : Type) (N : ℝ) where
  d : I → I → ℝ
  proj : I → J
  pos : ∀ i j, 0 ≤ d i j
  tri : ∀ i j k, d i k ≤ d i j + d j k
  sym : ∀ i j, d i j = d j i
  sep : ∀ i j, proj i = proj j → i ≠ j → N ≤ d i j

variable {N b : ℝ} (A : Cover I J N) (o : I) (hb : 0 ≤ b)
include hb in
def Cover.cell : Cell I J (exp (-(b*N/2))) where
  proj := A.proj
  near i := A.d o i < N/2
  weight i := exp (b*A.d o i)
  small := exp_pos _
  floor i := one_le_exp_iff.mpr (mul_nonneg hb (A.pos o i))
  remote i h := by
    rw [← exp_add,one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt h) hb]
  unique i j a c e := by
    by_contra h
    linarith only [A.sep i j e h,A.tri i o j,A.sym i o,a,c]

theorem Cover.price (H : I → I → ℝ) (p : ∀ i j, 0 ≤ H i j)
    (q : ∀ i, ∑ j, exp (b*A.d i j)*H i j ≤ 1/12) (i : I) :
    ∑ j, (A.cell o hb).weight j*(6*H i j) ≤ (A.cell o hb).weight i/2 := by
  let w := (A.cell o hb).weight i
  have z : 0 ≤ w := zero_le_one.trans ((A.cell o hb).floor i)
  refine le_trans (b := ∑ j, 6*w*(exp (b*A.d i j)*H i j)) ?_ ?_
  · apply sum_le_sum
    intro j _
    have r : (A.cell o hb).weight j ≤ w*exp (b*A.d i j) := by
      change exp _ ≤ exp _ * exp _
      rw [← exp_add,exp_le_exp,← mul_add]
      exact mul_le_mul_of_nonneg_left (A.tri o i j) hb
    exact (mul_le_mul_of_nonneg_right r (mul_nonneg (by norm_num) (p i j))).trans_eq (by ring)
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (q i) (by positivity : 0 ≤ 6*w)).trans_eq
      (show 6*w*(1/12) = w/2 by ring)

end YMCS.Conditioning
end
