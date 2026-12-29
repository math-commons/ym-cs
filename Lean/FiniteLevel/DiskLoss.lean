import DiskRates
/-!
# Paying for the gain in one Taylor degree
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

lemma sample_power (n : ℕ) (d : ℝ) :
    exp (-d/(n+1)) ^ (n+1) = exp (-d) := by
  rw [← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)]

lemma sample_drop (o : i < K) (v : 1 ≤ D)
    (e : 1/(4*K) ≤ s-1) :
    let h := exp (-(16*K*D)/(↑(i+1:ℕ)+1:ℝ))
    h ≤ exp (-(2*D)) ∧ (h^(i+1))^(s-1) ≤ exp (-(2*D)) := by
  have k : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have u : (i:ℝ)+1 ≤ K := by exact_mod_cast (show i+1 ≤ K by omega)
  have a : 0 < (4:ℝ)*K := by linarith
  have b := (div_le_iff₀ a).mp e
  dsimp
  push_cast
  constructor
  · rw [exp_le_exp,div_le_iff₀ (by positivity)]
    nlinarith
  · rw [← Real.exp_nat_mul,← exp_mul,exp_le_exp]
    push_cast
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have j : 2*((i:ℝ)+1+1) ≤ (↑i+1)*16*K*(s-1) := by
      nlinarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ (i:ℝ)+1 by positivity),
        Nat.cast_nonneg (α:=ℝ) i]
    nlinarith only [mul_le_mul_of_nonneg_left j (by linarith : 0 ≤ D)]

lemma drop_bill (o : i < K) (v : (K+3:ℝ)^2+(K+3:ℝ) ≤ D)
    (a : h ≤ exp (-(2*D))) (b : (h^(i+1))^(s-1) ≤ exp (-(2*D))) :
    ((↑(i+1:ℕ):ℝ)+2)^2*(h^(i+1))^(s-1) + ((↑(i+1:ℕ):ℝ)+2)*h ≤ exp (-D) := by
  have z : (i:ℝ)+1 ≤ K := by exact_mod_cast (show i+1 ≤ K by omega)
  push_cast
  refine (add_le_add (mul_le_mul_of_nonneg_left b (by positivity))
    (mul_le_mul_of_nonneg_left a (by positivity))).trans ?_
  rw [← add_mul]
  have f : ((i:ℝ)+1+2)^2+((i:ℝ)+1+2) ≤ exp D := by
    have g : (i:ℝ)+1+2 ≤ K+3 := by linarith
    linarith only [pow_le_pow_left₀ (by positivity) g 2,g,v,Real.add_one_le_exp D]
  refine (mul_le_mul_of_nonneg_right f (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

#print axioms sample_power
#print axioms sample_drop
#print axioms drop_bill

end YMCS.Marked.FiniteLevel.ThinDisk
