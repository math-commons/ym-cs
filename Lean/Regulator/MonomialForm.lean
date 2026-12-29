import InnerDerivative
open Finset Filter Topology
open scoped ContDiff Classical NNReal ENNReal
namespace YMCS.SeriesGradient
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation
noncomputable section
variable {J : Type} [Fintype J] (F : Series J) (m : J →₀ ℕ) (n : ℕ)

abbrev Mono (J : Type) [Fintype J] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => J → ℝ) ℂ

def mono {n : ℕ} (e : (slots m).card = n) : Mono J n :=
  entry m F • (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℂ).compContinuousLinearMap
    (fun i => coord ((Finset.equivFinOfCardEq e).symm i).val.1)

lemma mono_norm {n : ℕ} (e : (slots m).card = n) :
    ‖mono F m e‖ ≤ ‖entry m F‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro x
  change ‖entry m F * ∏ i, (x i ((Finset.equivFinOfCardEq e).symm i).val.1:ℂ)‖ ≤ _
  rw [norm_mul,norm_prod]
  exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _)
    fun i _ => by rw [Complex.norm_real]; exact norm_le_pi_norm _ _) (norm_nonneg _)

theorem mono_diag {n : ℕ} (e : (slots m).card = n) (u : J → ℝ) :
    mono F m e (fun _ => u) = term F m u := by
  change entry m F * ∏ i, (u ((Finset.equivFinOfCardEq e).symm i).val.1:ℂ) = _
  rw [term,(Finset.equivFinOfCardEq e).symm.prod_comp (fun i => (u i.val.1 : ℂ)),
    Finset.prod_coe_sort (slots m) (fun i => (u i.1 : ℂ))]

end
end YMCS.SeriesGradient
