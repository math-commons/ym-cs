import DoubleScalar
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm

lemma envelope {b μ x c : ℝ} (h : 0 ≤ c) (j : b ≥ μ)
    (q : |x| ≤ Comparison.multiplicity l * Forest.count M * (c*exp (-(b*m)))) :
    |x| ≤ Comparison.multiplicity l * Forest.count M * (c*exp (-μ*m)) := by
  refine q.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) h) ?_)
  · rw [neg_mul,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right j (Nat.cast_nonneg _)
  · exact mul_nonneg (by unfold Comparison.multiplicity; positivity) (count_pos M).le

theorem fold_cost {b μ x e : ℝ} (p : 0 ≤ K) (j : μ ≤ b/4) (k : μ ≤ γ)
    (c₀ : Comparison.multiplicity l * (288+K/2) ≤ C)
    (q : |x| ≤ Comparison.multiplicity l * Forest.count M * (K*exp (-(γ*m))))
    (h : e = Comparison.multiplicity l * Forest.count M * (288*exp (-(b*m/4)))) :
    |(-x)/2| + e ≤ C*Forest.count M*exp (-μ*m) := by
  rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),h]
  have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c₀
    (count_pos M).le) (exp_pos (-μ*m)).le
  have y : exp (-(b*m/4)) ≤ exp (-μ*m) := exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right j (Nat.cast_nonneg m)])
  have g := mul_le_mul_of_nonneg_left y (show
    0 ≤ Comparison.multiplicity l * Forest.count M * 288 from
    mul_nonneg (mul_nonneg (by unfold Comparison.multiplicity; positivity)
      (count_pos M).le) (by norm_num))
  linarith only [v,g,envelope p k q]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
