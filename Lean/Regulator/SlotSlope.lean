import UniformStationary
import Mathlib.Analysis.Calculus.SmoothSeries

open Filter Finset Topology
open scoped Classical
namespace YMCS.SeriesGradient
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation
variable {J : Type} [Fintype J] (F : Series J) (m : J →₀ ℕ) (i : J)
  (u : J → ℝ)


def coord (i : J) := Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : J => ℝ) i)

def term := entry m F * ∏ z ∈ slots m, (u z.1 : ℂ)

def slope : (J → ℝ) →L[ℝ] ℂ :=
  entry m F • ∑ z ∈ slots m, (∏ k ∈ (slots m).erase z, (u k.1 : ℂ)) • coord z.1

lemma term_deriv : HasFDerivAt (term F m) (slope F m u) u := by
  have d := HasFDerivAt.finsetProd (g := fun z : Σ _ : J, ℕ => fun v : J → ℝ => (v z.1:ℂ))
    (u := slots m) (x := u) (fun z _ => (coord z.1).hasFDerivAt)
  exact d.const_mul (entry m F)

lemma proj_norm : ‖coord i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  change ‖(v i:ℂ)‖ ≤ _
  rw [Complex.norm_real]
  exact norm_le_pi_norm _ i

lemma charge (n : ℕ) : (n:ℝ) * (1/2:ℝ)^(n-1) ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel,one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.lt_two_pow_self (n := n)

lemma slope_norm (a : ‖u‖ ≤ 1/2) : ‖slope F m u‖ ≤ ‖entry m F‖ := by
  rw [slope,norm_smul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum (g :=
    fun _ => (1/2:ℝ)^((slots m).card-1)) ?_) ?_)
  · intro z hz
    rw [norm_smul,← card_erase_of_mem hz,norm_prod,← prod_const]
    exact (mul_le_of_le_one_right (by positivity) (proj_norm z.1)).trans
      (prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ =>
        by rw [Complex.norm_real]; exact (norm_le_pi_norm u j.1).trans a))
  simpa [nsmul_eq_mul] using charge (slots m).card

end
end YMCS.SeriesGradient
