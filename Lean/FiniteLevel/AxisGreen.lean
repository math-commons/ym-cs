import AxisRoot
/-!
# Periodic massive Green function including the source at the identified endpoints
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial

variable {x y p q s t r d z : ℝ} {N n i j m : ℕ}


def denominator (s : ℝ) (N : ℕ) := discriminant s * (1 - small s ^ N)
def green (s : ℝ) (N n : ℕ) :=
  (small s ^ n + small s ^ (N - n)) / denominator s N

lemma den_pos (a : 0 < s) (b : 0 < N) : 0 < denominator s N :=
  mul_pos (discr_pos a) (sub_pos.mpr (pow_lt_one₀ (small_pos a).le (small_lt a) b.ne'))

lemma den_le (a : 0 < s) (b : 0 < N) : denominator s N ≤ discriminant s := by
  have _ := b
  exact mul_le_of_le_one_right (discr_pos a).le
    (sub_le_self _ (pow_nonneg (small_pos a).le _))

lemma green_pos (a : 0 < s) (b : 0 < N) (n : ℕ) : 0 < green s N n := by
  have h := small_pos a
  exact div_pos (by positivity) (den_pos a b)

lemma endpoint (s : ℝ) (N : ℕ) : green s N N = green s N 0 := by
  simp only [green,tsub_self,pow_zero,tsub_zero,add_comm]

lemma homogeneous (a : 0 ≤ s) (i : ℕ) :
    (2+s)*small s^(i+1) = small s^i + small s^(i+2) := by
  rw [pow_succ _ i,pow_add _ i 2]
  linear_combination small s^i * root_eq a

lemma interior (a : 0 ≤ s) (h : n+2 ≤ N) :
    (2+s)*green s N (n+1) = green s N n + green s N (n+2) := by
  unfold green
  rw [← mul_div_assoc,← add_div]
  apply congrArg (· / denominator s N)
  have u := homogeneous a (N-(n+2))
  rw [show N-(n+2)+1 = N-(n+1) by omega,show N-(n+2)+2 = N-n by omega] at u
  linarith only [u,homogeneous a n]

lemma source (a : 0 < s) (u : 0 < N) :
    (2+s)*green s N 0 - green s N 1 - green s N (N-1) = 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  have z := den_pos a u
  simp only [green,tsub_zero,pow_zero,pow_one,
    show n.succ - 1 = n by omega,show n.succ - n = 1 by omega]
  rw [← mul_div_assoc,← sub_div,← sub_div,div_eq_iff z.ne',one_mul]
  have iden : discriminant s = (2+s)-2*small s := by unfold small; ring
  rw [denominator,iden,pow_succ]
  linear_combination 2 * small s^n * root_eq a.le

#print axioms den_pos
#print axioms den_le
#print axioms green_pos
#print axioms endpoint
#print axioms homogeneous
#print axioms interior
#print axioms source

end YMCS.Marked.FiniteLevel.MixedUV.Axial
