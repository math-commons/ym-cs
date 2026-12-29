import SchurMeans
/-!
# A dimension-free harmonic estimate from the full quadratic prediction cost
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells
open YMCS.TreeQuotient
variable {M : Shape} {l : ℕ+} {β τ : ℝ}

lemma mean_sub (X Y : Fields M) (c i : Axis) :
    mean (X-Y) c i = mean X c i - mean Y c i := by
  simp only [mean,Pi.sub_apply,sum_sub_distrib,sub_div]

lemma mean_add (X Y : Fields M) (c i : Axis) :
    mean (X+Y) c i = mean X c i + mean Y c i := by
  simp only [mean,Pi.add_apply,sum_add_distrib,add_div]

lemma mean_smul (a : ℝ) (X : Fields M) (c i : Axis) :
    mean (a • X) c i = a * mean X c i := by
  simp only [mean,Pi.smul_apply,smul_eq_mul,← mul_sum,mul_div_assoc]

lemma mean_sq (X : Fields M) (c i : Axis) :
    (mean X c i)^2 ≤ ∑ x, X c x i * X c x i := by
  obtain ⟨y,hy,h⟩ := exists_max_image univ (fun x => |X c x i|) univ_nonempty
  have r : |mean X c i| ≤ |X c y i| := by
    rw [mean,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ Fintype.card (Site M)),
      div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (Site M))]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq ?_)
    simp [mul_comm]
  have u := pow_le_pow_left₀ (abs_nonneg _) r 2
  rw [sq_abs,sq_abs,sq (X c y i)] at u
  exact u.trans (single_le_sum (f:=fun x => X c x i * X c x i)
    (fun _ _ => mul_self_nonneg _) hy)

theorem mean_cost {t : ℝ} (p : 0 ≤ t) (X : Fields M) (c i : Axis) :
    t * (mean X c i)^2 ≤ penalty t X X := by
  refine (mul_le_mul_of_nonneg_left (mean_sq X c i) p).trans ?_
  have s (a b : Axis) : 0 ≤ ∑ x, X a x b * X a x b := sum_nonneg fun _ _ => mul_self_nonneg _
  refine (mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => s c j) (mem_univ i)) p).trans ?_
  exact single_le_sum (fun a _ => mul_nonneg p (sum_nonneg fun b _ => s a b)) (mem_univ c)

theorem mean_step {a b Z H τ l : ℝ} (t : 0 < τ) (q : 0 < H) (u : 3 ≤ l) (z : 0 ≤ Z)
    (p : H * a^2 ≤ 2*τ * Z) (e : H/τ * (a - l*b)^2 ≤ Z) :
    (l*H) * b^2 ≤ 2*τ * Z := by
  have s := mul_le_mul_of_nonneg_left e t.le
  rw [← mul_assoc,mul_div_cancel₀ H t.ne'] at s
  have d := mul_nonneg q.le (sq_nonneg (2*a-l*b))
  have v := mul_le_mul_of_nonneg_right u (mul_nonneg t.le z)
  apply le_of_mul_le_mul_left _ (show 0 < l by linarith only [u])
  linarith only [d,p,s,v]

#print axioms mean_sub
#print axioms mean_add
#print axioms mean_smul
#print axioms mean_sq
#print axioms mean_cost
#print axioms mean_step

end YMCS.Curvature.Block
