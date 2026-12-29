import WardTransport

namespace YMCS.Ward.Path
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

open Metric Real
variable {Y J : Type*} [PseudoMetricSpace Y] [Finite Y] (p : J → Y)
    {r : ℝ} (hr : 0 ≤ r)

theorem moveCost (x y : Y) (F : Series J) :
    cost (w p hr {x}) F ≤ exp (r * dist x y) * cost (w p hr {y}) F := by
  rw [cost,cost,← tsum_mul_left]
  refine (converges _ _).tsum_le_tsum ?_ ((converges _ _).mul_left _)
  intro m
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [w,← exp_add,← mul_add,exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ hr
  let E := ({y} ∪ p '' (m.support : Set J))
  have h : (({x,y} : Set Y) ∩ E).Nonempty := ⟨y,Or.inr rfl,Or.inl rfl⟩
  have sub : ({x} ∪ p '' (m.support : Set J)) ⊆ ({x,y} : Set Y) ∪ E := by
    rintro z (rfl|hz)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr hz)
  exact (diam_mono sub (Set.toFinite _).isBounded).trans
    ((diam_union' h).trans_eq (by rw [diam_pair]))

def constant (μ C : ℝ) := max 1 (max C (14*(24/μ)^2 * C * exp (μ/6)))

theorem absorb {D μ C t : ℝ} (hd : 0 ≤ D) (hm : 0 < μ) (hc : 0 ≤ C) (ht : 0 ≤ t) :
    14 * (D+1)^2 * (exp (μ*(D+1)/12) * (C*t)) ≤
      constant μ C * t * exp (μ * D / 6) := by
  have e : D+1 ≤ (24/μ) * exp (μ*(D+1)/24) := by
    have a : μ*(D+1)/24 ≤ exp (μ*(D+1)/24) := (le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp _)
    exact le_trans (le_of_eq (by field_simp : D+1 = (24/μ)*(μ*(D+1)/24)))
      (mul_le_mul_of_nonneg_left a (by positivity))
  calc
    _ ≤ 14 * ((24/μ) * exp (μ*(D+1)/24))^2 * (exp (μ*(D+1)/12) * (C*t)) := by gcongr
    _ = (14*(24/μ)^2 * C * exp (μ/6)) * t * exp (μ * D / 6) := by
      rw [mul_pow,← exp_nat_mul,show (2:ℕ) * (μ*(D+1)/24) = μ*(D+1)/12 by push_cast; ring]
      have e' : exp (μ*(D+1)/12)*exp (μ*(D+1)/12) = exp (μ/6)*exp (μ*D/6) := by
        rw [← exp_add,← exp_add]; congr 1; ring
      linear_combination 14 * (24/μ)^2 * C * t * e'
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) ht) (exp_pos _).le

end
end YMCS.Ward.Path
