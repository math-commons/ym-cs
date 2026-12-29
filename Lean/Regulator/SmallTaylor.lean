import LocalLogChart
import WeightedWilson

open Finset Filter Topology
open scoped ContDiff Classical NNReal ENNReal
namespace YMCS.LocalTaylor
open AbsoluteSeries AbsoluteComposition Evaluation MeanSeries
noncomputable section
variable {I : Type} [Fintype I]

abbrev Form (I : Type) (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => I → ℝ) ℂ

def basis (i : I) : I → ℝ := Pi.single i 1

lemma split (v : I → ℝ) : ∑ i, v i • basis i = v := by
  funext j
  rw [Finset.sum_apply,sum_eq_single j]
  · simp [basis]
  · intro i _ h
    simp [basis,Pi.single_eq_of_ne (Ne.symm h)]
  · simp

lemma basis_one (i : I) : ‖basis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  by_cases h : j = i
  · subst j; simp [basis]
  · simp [basis,Pi.single_eq_of_ne h]

variable {n : ℕ} (L : Form I n)

def homogeneous (ρ : ℝ) : Series I :=
  ∑ v : Fin n → I, atom 0 (L fun j => basis (v j)) * ∏ j, letter (v j) ρ

lemma magnitude {ρ : ℝ} (hp : 0 ≤ ρ) :
    ‖homogeneous L ρ‖ ≤ ‖L‖ * ((Fintype.card I:ℝ) * ρ)^n := by
  apply (norm_sum_le _ _).trans
  have one (v : Fin n → I) : ‖L fun j => basis (v j)‖ ≤ ‖L‖ := by
    simpa using L.le_opNorm_mul_prod_of_le (m := fun j => basis (v j)) (b := fun _ => 1)
      (fun _ => basis_one _)
  refine (sum_le_sum (g := fun _ => ‖L‖*ρ^n) fun v _ => ?_).trans_eq ?_
  · refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
    · rw [norm_atom]
      exact one v
    · exact (Finset.norm_prod_le _ _).trans_eq (by simp [letter,norm_atom,abs_of_nonneg hp])
  · simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    ring

lemma homogeneous_eval (ρ : ℝ) (v : I → ℝ) (h : ∀ i, |v i| ≤ 1) :
    evaluate (unitPoint v h) (homogeneous L ρ) = L (fun _ => ρ • v) := by
  have d : ρ • v = ∑ i, (ρ * v i) • basis i := (split (ρ • v)).symm
  conv_rhs => simp only [d]
  rw [L.map_sum (α := fun _ => I) (fun _ i => (ρ * v i) • basis i)]
  rw [homogeneous,map_sum]
  apply sum_congr rfl
  intro f _
  rw [map_mul,map_prod,ContinuousMultilinearMap.map_smul_univ]
  simp only [letter_eval,Complex.real_smul,Complex.ofReal_prod,Complex.ofReal_mul]
  have e (z : ℂ) : evaluate (unitPoint v h) (atom 0 z) = z := by
    change test _ _ = _
    rw [basis_eval,Value.zero,one_mul]
  rw [e,mul_comm]
  congr 1
  exact prod_congr rfl fun _ _ => mul_comm _ _

end
end YMCS.LocalTaylor
