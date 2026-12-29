import ShellWidth
/-!
# Spatial decay pays for two incoming clovers with a common constant
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Shell

variable {d l x y α F H A B K L R ε : ℝ} {n i j : ℕ}


def spare (α : ℝ) := (1+7/α)^7

lemma spare_pos (p : 0 < α) : 0 < spare α := by unfold spare; positivity

lemma polynomial (a : 0 ≤ x) (p : 0 < α) :
    (1+x)^7 ≤ spare α * exp (α*x) := by
  have u := Real.add_one_le_exp (α*x/7)
  have v : 1 + x ≤ (1 + 7/α) * exp (α*x/7) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1+7/α))
    field_simp
    nlinarith [mul_nonneg a (sq_nonneg α)]
  have h := pow_le_pow_left₀ (by positivity) v 7
  rw [mul_pow,← exp_nat_mul, show (↑(7:ℕ):ℝ) * (α*x/7) = α*x by norm_num; ring] at h
  exact h

lemma decay_absorb (a : 0 ≤ x) (p : 0 < α) :
    exp (-(α*x)) * x^6 ≤ spare α * width x := by
  rw [width,exp_neg,← div_eq_inv_mul,← mul_div_assoc,div_le_div_iff₀ (exp_pos _) (by positivity)]
  have b := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ a (show x ≤ 1+x by linarith) 5) (by positivity : 0 ≤ (1+x)^2)
  have v : x^5*(1+x)^2 ≤ spare α * exp (α*x) := b.trans
    (by rw [← pow_add]; exact polynomial a p)
  linarith only [mul_le_mul_of_nonneg_left v a]

lemma merge (a : 0 ≤ x) (p : 0 < α) (e : 0 ≤ l) (g : 0 ≤ K)
    (b : 0 ≤ B) (u : 0 ≤ y) (v : y ≤ K * (l*x)^3)
    (z : A ≤ K * (l*x)^3) :
    B * exp (-(α*x)) * A * y ≤ (B*K^2*l^6*spare α) * width x := by
  have q := mul_le_mul z v u (by positivity)
  calc
    _ = B * exp (-(α*x)) * (A*y) := by ring
    _ ≤ B * exp (-(α*x)) * (K*(l*x)^3 * (K*(l*x)^3)) :=
      mul_le_mul_of_nonneg_left q (by positivity)
    _ = (B*K^2*l^6)*(exp (-(α*x))*x^6) := by ring
    _ ≤ (B*K^2*l^6)*(spare α * width x) :=
      mul_le_mul_of_nonneg_left (decay_absorb a p) (by positivity)
    _ = _ := by ring

#print axioms spare_pos
#print axioms polynomial
#print axioms decay_absorb
#print axioms merge

end YMCS.Marked.FiniteLevel.MixedUV.Shell
