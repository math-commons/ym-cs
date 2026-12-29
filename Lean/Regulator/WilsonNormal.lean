import WilsonGrid

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}

open YMCS.Ward.Path YMCS.RootCount YMCS.AbsoluteSeries YMCS.KernelRows
open YMCS.SpectralRows YMCS.SpatialCost Real

def free (N : Shape) := (1/5 : ℝ) • dirac (1 : Field N)

lemma bounded (N : Shape) : ‖free N‖ ≤ 1 := by
  rw [free,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  linarith only [upper N]

lemma lower (x : Vec N) : 1/5 * ‖x‖ ≤ ‖act (free N) x‖ := by
  have e : act (free N) x = (1/5 : ℝ) • act (dirac (1 : Field N)) x := by
    unfold free act
    rw [← Complex.coe_smul,map_smul,← Complex.coe_smul (1/5 : ℝ) (toEuclideanCLM (𝕜 := ℂ) (n := State N) (dirac (1 : Field N)) x)]
    rfl
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  exact mul_le_mul_of_nonneg_left (singular x).1 (by norm_num)

theorem det_ne (N : Shape) : (dirac (1 : Field N)).det ≠ 0 := by
  intro h
  obtain ⟨v,n,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have p := (singular (N := N) (WithLp.toLp 2 v)).1
  rw [act,toEuclideanCLM_toLp,e,WithLp.toLp_zero,norm_zero,norm_le_zero_iff] at p
  exact n (congrArg WithLp.ofLp p)

lemma free_range (N : Shape) : FiniteRange (free N) 1 := by
  intro a b h
  rw [free,Matrix.smul_apply,range_dirac _ _ _ h,smul_zero]

lemma normal_range (N : Shape) : FiniteRange (1 - (free N)ᴴ * free N) (1+1) := by
  intro a b h
  have e : a ≠ b := by rintro rfl; norm_num at h
  rw [Matrix.sub_apply,range_mul (range_star (free_range N)) (free_range N) a b h,
    one_apply_ne e,sub_zero]

lemma normal_bound (N : Shape) : ‖1 - (free N)ᴴ * free N‖ ≤ 1 := by
  refine (SpectralGap.dirac _ (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num) (bounded N) lower).trans ?_
  norm_num

def budget := exp ((1+1)*(1+1)) * price 4 1 0

lemma budget_pos : 0 < budget := mul_pos (exp_pos _) (price_pos (by norm_num))

lemma normal_row (a : State N) :
    ∑ b, exp (1 * dist (site a) (site b)) * ‖(1 - (free N)ᴴ * free N) a b‖ ≤ budget :=
  row (normal_range N) (normal_bound N) (by norm_num : (0:ℝ) ≤ 1) a

lemma adjoint_row {r : ℝ} (hr : 0 ≤ r) (sm : r ≤ 1) (a : State N) :
    ∑ b, exp (r * dist (site a) (site b)) * ‖(free N)ᴴ a b‖ ≤ budget := by
  refine (row (range_star (free_range N)) (by rw [← star_eq_conjTranspose,norm_star]; exact bounded N)
    hr a).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
    (price_pos (by norm_num : (0:ℝ)<1)).le


end
end YMCS.Torus.WilsonFree
