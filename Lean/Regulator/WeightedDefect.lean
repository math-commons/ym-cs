import RealFloor

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

/-- The weighted defect at the center is separated from one even
when the total weight is arbitrarily small or zero. -/
theorem weighted_defect (s e b : Axis → ℝ) {c K : ℝ}
    (hc : 0 < c) (hk : 0 < K) (w : ∀ i, 0 ≤ s i)
    (lo : ∀ i, c + (∑ j, s j) * e i ≤ b i) (hi : ∀ i, b i ≤ K)
    (p : ∀ i, 0 < b i) :
    c/(K+c) ≤ 1 - ∑ i, s i * e i / b i := by
  let S := ∑ j, s j
  have h : 0 < K+c := by positivity
  by_cases hS : 0 < S
  · have a (i : Axis) : S * (s i * e i / b i) ≤ s i * (1-c/(K+c)) := by
      rw [← mul_div_assoc,mul_left_comm, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (w i)
      rw [div_le_iff₀ (p i),sub_mul,one_mul,div_mul_eq_mul_div]
      have d : c*b i/(K+c) ≤ c := (div_le_iff₀ h).mpr
        (mul_le_mul_of_nonneg_left ((hi i).trans (le_add_of_nonneg_right hc.le)) hc.le)
      have v : c + S*e i ≤ b i := lo i
      linarith
    have g := sum_le_sum (s := univ) (fun i _ => a i)
    rw [← mul_sum,← sum_mul] at g
    linarith [le_of_mul_le_mul_left g hS]
  have d : ∀ i, s i = 0 := fun i => le_antisymm
    ((single_le_sum (f := s) (fun j _ => w j) (mem_univ i)).trans (le_of_not_gt hS)) (w i)
  simp only [d,zero_mul,zero_div,sum_const_zero,sub_zero]
  exact (div_le_iff₀ h).mpr (by linarith)
end
end YMCS.Torus.Schur.Window
