import TaylorUpdate

/-!
# Real coordinates as a contraction on absolute analytic rows
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace YMCS.Marked.Analytic
open AbsoluteSeries AbsoluteComposition Evaluation SpatialCost RowSubstitution MeanSeries
open Degrees SeriesGradient
variable {J : Type} (F : Series J)

def realRow := ∑' m, atom m (↑(entry m F).re:ℂ)

lemma real_norm (z : ℂ) : ‖(↑z.re:ℂ)‖ ≤ ‖z‖ := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact Complex.abs_re_le_norm z

lemma real_entry (m : J →₀ ℕ) : entry m (realRow F) = (↑(entry m F).re:ℂ) :=
  sum_entry _ (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => real_norm _) (absolute F).1) _

lemma real_cost (w : Weight (J →₀ ℕ)) : cost w (realRow F) ≤ cost w F := by
  apply (SpatialCost.converges _ _).tsum_le_tsum _ (SpatialCost.converges _ _)
  intro m
  rw [real_entry]
  exact mul_le_mul_of_nonneg_left (real_norm _) (SpatialCost.pos _ _)

lemma real_value (u : J → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    evaluate (unitPoint u hu) (realRow F) = (↑(evaluateReal F u).re:ℂ) := by
  rw [eval_eq _ _ hu]
  let R := Complex.ofRealCLM.comp Complex.reCLM
  have h := R.hasSum (Evaluation.converges (unitPoint u hu) F).hasSum
  change (∑' m, Occurrence.power (fun i => u i) m * entry m (realRow F)) =
    R (∑' m, (unitPoint u hu).atM m * entry m F)
  rw [← h.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [real_entry]
  change _ = (↑(Occurrence.power (fun i => u i) m * entry m F).re:ℂ)
  have p : Occurrence.power (fun i => u i) m = (↑(m.prod (fun i k => u i ^ k)):ℂ) := by
    simp [Occurrence.power,Finsupp.prod]
  rw [p]
  simp

#print axioms real_norm
#print axioms real_entry
#print axioms real_cost
#print axioms real_value

end YMCS.Marked.Analytic
