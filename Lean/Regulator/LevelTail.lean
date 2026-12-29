import LevelTest
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

variable {W : ℕ → ℕ → ℝ} {φ : ℕ → ℕ}

lemma rank_bound (a : ∀ j, 0 ≤ X j) (u : Antitone X) {B : ℝ}
    (h : HasSum X B) (j : ℕ) : X j ≤ B/((j:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity)]
  have e : (∑ _i ∈ range (j+1), X j) = X j*((j:ℝ)+1) := by
    simp [mul_comm]
  rw [← e,← h.tsum_eq]
  refine (sum_le_sum (g := X) (fun i s => u (Nat.le_of_lt_succ (mem_range.mp s)))).trans ?_
  exact h.summable.sum_le_tsum _ (fun i _ => a i)

def envelope (B : ℝ) (j : ℕ) := (B/((j:ℝ)+1))^2

lemma price_rank {B : ℝ} : Summable (envelope B) := by
  have e := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide))
  apply (e.mul_left (B^2)).congr
  intro j
  rw [envelope,div_pow]
  simp [div_eq_mul_inv]

lemma cost_rank (a : ∀ i, Frame f i (W i)) {B : ℝ} (p : 0 < u)
    (d : 2*instant u i ≤ instant t i) (h : Summable (view W u i))
    (m : total W u i ≤ B) (j : ℕ) :
    ‖view W t i j‖ ≤ envelope B j := by
  have o := (a i).1
  have n (j : ℕ) : 0 ≤ view W u i j := rpow_nonneg (o j) _
  have k := (time_bounds p i).1
  have q : Antitone (view W u i) :=
    fun i' j' e => rpow_le_rpow (o j') ((a i).2.2.1 e) (p.le.trans k)
  have z := (rank_bound n q h.hasSum j).trans
    (div_le_div_of_nonneg_right m (show 0 ≤ (j:ℝ)+1 by positivity))
  rw [Real.norm_of_nonneg (show 0 ≤ view W t i j from rpow_nonneg (o j) _)]
  refine le_trans ?_ (pow_le_pow_left₀ (n j) z 2)
  unfold view
  rw [← rpow_mul_natCast (o j),Nat.cast_ofNat,mul_comm (instant u i)]
  exact rpow_le_rpow_of_exponent_ge' (o j) ((a i).2.1 j)
    (mul_nonneg (by norm_num) (p.le.trans k)) d

end
end YMCS.Torus.ShortTrace
