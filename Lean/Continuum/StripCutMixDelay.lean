import StripCutMixSelect
/-! Summability for the entire open thermal interval, including separations exceeding half the period. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Mixed

variable {P : MatrixEntries}

lemma delay_open (u : HeatList f X) (p : 0 < t) (a : s < t) (μ : ℝ) (i : ℕ) :
    prob X t i * exp (s * shifted X μ i) ≤ thermal X (t-s) i := by
  rcases (u.1 i).eq_or_lt with e|e
  · simp [prob,thermal,← e,Real.zero_rpow p.ne',Real.zero_rpow (sub_pos.mpr a).ne']
  rw [prob_shift u e μ]
  refine (mul_le_mul_of_nonneg_right (div_le_self (exp_pos _).le
    (mass_one (thermal_list u p))) (exp_pos _).le).trans ?_
  rw [← exp_add,thermal_live u e μ]
  exact le_of_eq (by congr 1; ring)

theorem pair_sum (b : Bounded P C) (u : HeatList f X) (p : 0 < t)
    (m : 0 < μ) (a : 0 ≤ s) (w : s < t) : Summable (pairTerms P X μ 0 t s) := by
  have e (i : ℕ × ℕ) : 0 ≤ pairTerms P X μ 0 t s i :=
    mul_nonneg (amp_nn (prob_nn u p) _) (exp_pos _).le
  have y (i : ℕ) :
      Strip.row (entry P X μ 0 t) (shifted X μ) s i ≤ thermal X (t-s) i * C := by
    have v := (b.column (energy_nn u m) a i).2
    rw [entry,row_eq,mul_zero,zero_add]
    exact mul_le_mul (delay_open u p w μ i) v.2 v.1 ((thermal_list u (sub_pos.mpr w)).nn i)
  rw [summable_prod_of_nonneg e]
  refine ⟨fun i => ?_,Summable.of_nonneg_of_le
    (fun i => tsum_nonneg fun j => e (i,j)) y
    ((thermal_list u (sub_pos.mpr w)).sum.mul_right C)⟩
  simp only [pairTerms,entry,term_eq]
  exact (b.column (energy_nn u m) a i).1.mul_left _

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
