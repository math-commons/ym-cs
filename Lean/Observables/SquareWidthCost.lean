import SquareHeadLoss

/-!
# One thermal width gives the floor at twice the time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.SquareSequence
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
open Band
variable {l d : ℕ} {S : ℝ}
variable {B C D e b u v w : ℝ}
variable {Y A : ℕ → ℝ}

lemma width (h : HeatList f X) (p : 0 < d) (a : fraction X d 1 ≤ δ)
    (b : d * exp (f 2 - 2*f 1) ≤ 1+δ) (z : 0 ≤ ε) (c : ε ≤ 1/2)
    (j : 3*d*δ ≤ ε^2) : X 0 ≤ (1+4*ε)*X (d-1) := by
  have r : 0 < (d:ℝ) := by exact_mod_cast p
  have l := (abs_le.mp (weight_error h a b z j p)).2
  have u := (abs_le.mp (weight_error h a b z j (show d-1 < d by omega))).1
  apply le_of_mul_le_mul_left _ r
  linarith only [l,mul_le_mul_of_nonneg_left u (show 0 ≤ 1+4*ε by positivity),
    mul_nonneg (sub_nonneg.mpr c) (show 0 ≤ ε * exp (f 1) by positivity)]

lemma twice_cost (h : HeatList f X) (p : 0 < d)
    (z : 0 ≤ ε) (c : ε ≤ 1/2) (b : X 0 ≤ (1+4*ε)*X (d-1)) :
    -(64*d*ε^2) ≤ (2*f 2 - f 4 - log d)*d := by
  have t : (1+4*ε)^2 ≤ 1+16*ε := by
    linarith only [mul_le_mul_of_nonneg_left c z]
  have v : atTime X 2 0 ≤ (1+16*ε)*atTime X 2 (d-1) := by
    simp only [atTime,Real.rpow_two]
    refine (pow_le_pow_left₀ (h.1 _) b 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right t (sq_nonneg _)
  have k := range_log (heat_scale h (by norm_num : (0:ℝ)<2)) p
    (by positivity : 0 ≤ 16*ε) v
  simp only [one_mul,show (2:ℝ)*2=4 by norm_num] at k
  linarith only [k]

lemma first_cost (h : HeatList f X) (p : 0 < d)
    (a : fraction X d 1 ≤ δ) (q : δ ≤ 1/2) :
    (2*f 1 - f 2 - log d)*d ≤ 4*d*δ := by
  have e : 0 < (d:ℝ) := by exact_mod_cast p
  have j : 0 < 1-δ := by linarith
  have t := Real.log_le_log (pow_pos j 2) (fraction_purity h one_pos a (by linarith))
  rw [log_pow,log_mul e.ne' (exp_pos _).ne',log_exp,mul_one,Nat.cast_ofNat] at t
  have u := log_le_sub_one_of_pos (inv_pos.mpr j)
  rw [log_inv,inv_eq_one_div] at u
  have m : 1/(1-δ) ≤ 1+2*δ := by
    rw [div_le_iff₀ j]
    have v : 0 ≤ δ := le_trans (by
      rw [fraction_rest h one_pos]
      exact div_nonneg (rest_nn h d _) (exp_pos _).le) a
    linarith only [mul_le_mul_of_nonneg_left q v]
  linarith only [mul_le_mul_of_nonneg_left t e.le,
    mul_le_mul_of_nonneg_left (show -log (1-δ) ≤ 2*δ by linarith only [u,m]) e.le]

#print axioms width
#print axioms twice_cost
#print axioms first_cost

end YMCS.Five.Exterior.Slab.SquareSequence
