import AbsoluteSeries
import Mathlib.Topology.MetricSpace.Contracting

open Filter Finset
open scoped NNReal
namespace YMCS.MeanSeries
noncomputable section
variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]

/-- Directly solve (1+d)(1+z)^2=1 in the absolute coefficient
algebra. The ball and contraction constant do not use its dimension. -/
def iterate (d z : R) := ((-1/2:ℝ) • (z^2 + d*(1+z)^2))

lemma inside {d z : R} (hd : ‖d‖ ≤ 1/8) (hz : ‖z‖ ≤ ‖d‖) :
    ‖iterate d z‖ ≤ ‖d‖ := by
  have a : ‖1+z‖ ≤ 1+‖d‖ :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have b := (norm_pow_le z 2).trans (pow_le_pow_left₀ (norm_nonneg _) hz 2)
  have c := (norm_pow_le (1+z) 2).trans (pow_le_pow_left₀ (norm_nonneg _) a 2)
  rw [iterate,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add b ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left c (norm_nonneg d))))) (abs_nonneg _)).trans ?_
  norm_num
  have u := mul_le_mul_of_nonneg_left hd (norm_nonneg d)
  have v := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖d‖)
      (by linarith : 1 + ‖d‖ ≤ 9/8) 2) (norm_nonneg d)
  nlinarith [norm_nonneg d]

lemma lip {d z w : R} (hd : ‖d‖ ≤ 1/8) (hz : ‖z‖ ≤ 1/8) (hw : ‖w‖ ≤ 1/8) :
    dist (iterate d z) (iterate d w) ≤ 1/2 * dist z w := by
  have e : z^2 + d*(1+z)^2 - (w^2 + d*(1+w)^2) =
      (z-w) * (z+w+d*(1+1+(z+w))) := by ring
  have a : ‖z+w‖ ≤ 1/4 := (norm_add_le _ _).trans (by linarith)
  have b : ‖(1:R)+1+(z+w)‖ ≤ 9/4 :=
    (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) a).trans
      (by rw [norm_one]; norm_num))
  have c : ‖z+w+d*(1+1+(z+w))‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    have v := (norm_mul_le d _).trans (mul_le_mul hd b (norm_nonneg _) (by norm_num))
    exact (add_le_add a v).trans (by norm_num)
  rw [dist_eq_norm,dist_eq_norm,iterate,iterate,← smul_sub,e,norm_smul,Real.norm_eq_abs]
  rw [show |(-1/2:ℝ)| = 1/2 by norm_num]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) c)) (by norm_num)

theorem root [CompleteSpace R] {d : R} (hd : ‖d‖ ≤ 1/8) :
    ∃ z : R, ‖z‖ ≤ ‖d‖ ∧ (1+d)*(1+z)^2 = 1 := by
  let S := Metric.closedBall (0:R) ‖d‖
  have mem {x : R} : x ∈ S ↔ ‖x‖ ≤ ‖d‖ := by simp [S,Metric.mem_closedBall]
  have hm : Set.MapsTo (iterate d) S S := fun _ hx => mem.mpr (inside hd (mem.mp hx))
  have cp : ContractingWith (1/2:ℝ≥0) (hm.restrict _ S S) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact lip hd ((mem.mp x.property).trans hd) ((mem.mp y.property).trans hd)
  obtain ⟨z,hz,he,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hm cp (mem.mpr (by rw [norm_zero]; exact norm_nonneg _)) (edist_ne_top _ _)
  refine ⟨z,mem.mp hz,?_⟩
  have ht := congrArg (fun x => (2:ℝ) • x) (show iterate d z = z from he)
  simp only [iterate,smul_smul] at ht
  rw [show (2:ℝ) * (-1/2) = -1 by norm_num,neg_one_smul,two_smul] at ht
  linear_combination -ht

end
end YMCS.MeanSeries
