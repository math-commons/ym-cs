import DiskInduction
/-!
# A finite quantitative propagation estimate for cooling analytic families
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

variable {f : ℝ → ℂ → ℂ}

theorem Family.finish (v : Family f) (a : 1/2 ≤ s) (b : s ≤ 3/4)
    (w : (K+3:ℝ)^2+(K+3:ℝ) ≤ B)
    (q : ‖f s 0‖ ≤ exp (-priceAt K B 0)) :
    TaylorAt f s K B K := by
  suffices ∀ i ≤ K, TaylorAt f s K B i from this _ le_rfl
  intro i j
  induction i with
  | zero => exact v.initial a b q
  | succ i ih => exact v.step a b w j (ih (by omega))

def Budget (R D : ℝ) (K : ℕ) (B : ℝ) :=
  1 ≤ R ∧ 0 < K ∧ R*(D+2*R) ≤ K ∧
  (K+3:ℝ)^2+(K+3:ℝ) ≤ B ∧ D+2*((K:ℝ)+1) ≤ B

lemma Budget.low (e : Budget R D K B) :
    (↑(K+1:ℕ):ℝ) * exp (-B) ≤ exp (-D)/2 := by
  push_cast
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_right_comm]
  have v : (K+1:ℝ)*2 ≤ exp (B-D) := by linarith [add_one_le_exp (B-D),e.2.2.2.2]
  refine (mul_le_mul_of_nonneg_right v (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

lemma Budget.high (e : Budget R D K B) (i : 0 ≤ x) (j : x ≤ 1-1/R) :
    x^(K+1)/(1-x) ≤ exp (-D)/2 := by
  have p : 0 < R := one_pos.trans_le e.1
  have u : 0 < 1-x := by linarith [one_div_pos.mpr p]
  have b : x ≤ exp (-(1/R)) := by linarith [add_one_le_exp (-(1/R))]
  have c : x^(K+1) ≤ exp (-(D+2*R)) := by
    refine (pow_le_pow_left₀ i b _).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    rw [mul_neg,neg_le_neg_iff,← mul_div_assoc,le_div_iff₀ p]
    linarith [e.2.2.1]
  rw [div_le_iff₀ u]
  have z : exp (-(D+2*R)) ≤ exp (-D)/2 * (1/R) := by
    rw [neg_add,exp_add,exp_neg (2*R),one_div]
    field_simp
    linarith [add_one_le_exp (2*R)]
  exact c.trans (z.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

theorem Family.propagate (v : Family f) (a : 1/2 ≤ s) (b : s ≤ 3/4)
    (e : Budget R D K B) (q : ‖f s 0‖ ≤ exp (-priceAt K B 0))
    (i : 0 ≤ x) (j : x ≤ 1-1/R) : ‖f (s+1/4) x‖ ≤ exp (-D) := by
  have k := e.2.1
  have t : s+1/4 ≤ 1 := by linarith
  have z : startAt K s K = s+1/4 := by unfold startAt; congr 1; field_simp
  have h := v.finish a b e.2.2.2.1 q (s+1/4) z.le t
  simp only [priceAt,Nat.sub_self,pow_zero,one_mul] at h
  have d : x < 1 := by linarith [one_div_pos.mpr (one_pos.trans_le e.1)]
  refine ((v.reg _ (by linarith) t).test h i d).trans ?_
  linarith only [e.high i j,e.low]

#print axioms Family.finish
#print axioms Budget.low
#print axioms Budget.high
#print axioms Family.propagate

end YMCS.Marked.FiniteLevel.ThinDisk
