import CrossBareGap

/-!
# A quadratic cost for localizing a nonnegative gradient evolution

The Hessian terms couple adjacent link components. Positivity is used
on the whole weighted one-form, then symmetry squares the weight difference.
The analytic evolution and the Poincaré bound are separate inputs.
-/

set_option autoImplicit false
noncomputable section
open Finset Real Filter
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Locality

variable {ι : Type} [Fintype ι]
variable {s x y a b J C r : ℝ} {d u : ι → ℝ} {K L : ι → ι → ℝ}

lemma small_cosh (h : s ≤ 1) (z : 0 ≤ s) : cosh s ≤ 1+s^2 := by
  have p : s^2 ≤ 1 := by nlinarith
  refine (cosh_le_exp_half_sq s).trans
    ((exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_)
  rw [div_le_iff₀ (by linarith : 0 < 1-s^2/2)]
  nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr p)]

lemma edge_sq (h : s ≤ 1) (z : 0 ≤ s) (e : |x-y| ≤ 1) :
    (exp (s*x)-exp (s*y))^2 ≤ 2*s^2 * (exp (s*x)*exp (s*y)) := by
  have l : |s*(x-y)| ≤ |s| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) e
  have w := mul_le_mul_of_nonneg_right ((cosh_le_cosh.mpr l).trans (small_cosh h z))
    (exp_pos (s*x+s*y)).le
  rw [cosh_eq,div_mul_eq_mul_div,add_mul,← exp_add,← exp_add,
    show s*(x-y)+(s*x+s*y)=s*x+s*x by ring,
    show -(s*(x-y))+(s*x+s*y)=s*y+s*y by ring,exp_add,exp_add,exp_add] at w
  nlinarith

lemma edge_cost (h : s ≤ 1) (z : 0 ≤ s) (e : |x-y| ≤ 1)
    {k l : ℝ} (p : 0 ≤ l) (w : k ≤ l*a*b) :
    (exp (s*x)-exp (s*y))^2*k ≤ s^2*l*((exp (s*x)*a)^2+(exp (s*y)*b)^2) := by
  refine (mul_le_mul_of_nonneg_left w (sq_nonneg _)).trans ?_
  by_cases f : 0 ≤ l*a*b
  · refine (mul_le_mul_of_nonneg_right (edge_sq h z e) f).trans ?_
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg s) p)
      (sq_nonneg (exp (s*x)*a-exp (s*y)*b))]
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge f)).trans (by positivity)

def weight (s : ℝ) (d : ι → ℝ) (i : ι) := exp (s*d i)

def size (s : ℝ) (d u : ι → ℝ) := ∑ i, (weight s d i * u i)^2

def dissipation (s : ℝ) (d : ι → ℝ) (K : ι → ι → ℝ) :=
  ∑ i, ∑ j, weight s d i ^ 2 * K i j

lemma symmetrize (s : ℝ) (d : ι → ℝ) (h : ∀ i j, K i j = K j i) :
    2 * dissipation s d K =
      2 * (∑ i, ∑ j, weight s d i * weight s d j * K i j) +
      ∑ i, ∑ j, (weight s d i - weight s d j)^2 * K i j := by
  have a : dissipation s d K = ∑ i, ∑ j, weight s d j ^ 2 * K i j := by
    unfold dissipation
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h j i]
  rw [two_mul]
  conv_lhs => rhs; rw [a]
  unfold dissipation
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma row_cost (s : ℝ) (d u : ι → ℝ) (l : ∀ i j, L i j = L j i)
    (p : ∀ i, ∑ j, L i j ≤ J) :
    ∑ i, ∑ j, s^2 * L i j * ((weight s d i * u i)^2 + (weight s d j * u j)^2)
      ≤ 2*s^2*J * size s d u := by
  let A := fun i => (weight s d i * u i)^2
  have f : (∑ i, ∑ j, s^2 * L i j * A i) ≤ s^2*J * size s d u := by
    unfold size
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (p i) (sq_nonneg _)) (sq_nonneg _)
  have g : (∑ i, ∑ j, s^2 * L i j * A j) = ∑ i, ∑ j, s^2 * L i j * A i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [l j i]
  change (∑ i, ∑ j, s^2 * L i j * (A i + A j)) ≤ _
  simp only [mul_add,sum_add_distrib]
  rw [g]
  linarith

theorem weighted (h : s ≤ 1) (z : 0 ≤ s)
    (sym : ∀ i j, K i j = K j i) (l : ∀ i j, L i j = L j i)
    (nn : ∀ i j, 0 ≤ L i j) (p : ∀ i, ∑ j, L i j ≤ J)
    (locality : ∀ i j, 1 < |d i - d j| → K i j = 0)
    (coupling : ∀ i j, i ≠ j → -K i j ≤ L i j*u i*u j)
    (positive : ∀ w : ι → ℝ, 0 ≤ ∑ i, ∑ j, w i*w j*K i j) :
    -(s^2*J)*size s d u ≤ dissipation s d K := by
  have v : (∑ i, ∑ j, (weight s d i-weight s d j)^2*(-K i j)) ≤ 2*s^2*J * size s d u := by
    refine le_trans ?_ (row_cost s d u l p)
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have a := nn i j
    by_cases b : i = j
    · subst j; rw [sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul]; positivity
    rcases le_or_gt |d i-d j| 1 with c|c
    · exact edge_cost h z c a (coupling i j b)
    rw [locality i j c,neg_zero,mul_zero]
    positivity
  simp only [mul_neg,sum_neg_distrib] at v
  linarith only [symmetrize s d sym,positive (weight s d),v]

end YMCS.Five.Exterior.Slab.Locality
