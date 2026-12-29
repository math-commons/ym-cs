import LoopMarkedSampleExp

/-!
# Exact order two of the logarithm of a deletion ratio
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

variable {α : Type} (d : (α →₀ ℕ) → ℕ)
    (v : YMCS.Evaluation.Value (α →₀ ℕ)) (n : ℕ)
    (add : ∀ i j, d (i+j) = d i + d j) (zero : d 0 = 0)
    (X Y : Taylor α)

include add

theorem sample_log (c : Summable (fun i : ℕ => ‖X^(i+1)‖ / (i+1:ℝ)))
    (a : sample d v 0 X = 0) (b : sample d v 1 X = 0) (h : n ≤ 2) :
    sample d v n (YMCS.ArrayLog.series X) = sample d v n X := by
  have k (i : ℕ) : |(-1:ℝ)^i / (i+1:ℝ)| = (i+1:ℝ)⁻¹ := by
    rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (by positivity),one_div]
  have f : Summable (fun i : ℕ => ((-1:ℝ)^i/(i+1:ℝ)) • X^(i+1)) := by
    apply c.of_norm_bounded
    intro i
    rw [norm_smul,Real.norm_eq_abs,k,div_eq_mul_inv,mul_comm]
  have z : ∀ i < 2, sample d v i X = 0 := by
    intro i hi
    interval_cases i <;> assumption
  change sample d v n (∑' i : ℕ, ((-1:ℝ)^i/(i+1:ℝ)) • X^(i+1)) = _
  rw [← ((sample d v n).hasSum f.hasSum).tsum_eq,tsum_eq_single 0]
  · simp
  intro i hi
  simp only [map_smul,sample_vanish d v n add X (i+1) 2 z (by omega),smul_zero]

open scoped Ring

theorem sample_quotient (u : IsUnit Y)
    (x₀ : sample d v 0 X = 1) (x₁ : sample d v 1 X = 0)
    (y₀ : sample d v 0 Y = 1) (y₁ : sample d v 1 Y = 0) :
    let Z := X*Y⁻¹ʳ-1
    sample d v 0 Z = 0 ∧ sample d v 1 Z = 0 ∧
      sample d v 2 Z = sample d v 2 X - sample d v 2 Y := by
  let Z := X*Y⁻¹ʳ-1
  have eq : Z*Y = X-Y := by
    unfold Z
    rw [sub_mul,mul_assoc,Ring.inverse_mul_cancel _ u,mul_one,one_mul]
  have r (i : ℕ) := congrArg (sample d v i) eq
  have q := r 0
  rw [sample_product d v _ add,map_sub] at q
  simp [y₀,x₀] at q
  have h := r 1
  rw [sample_product d v _ add,map_sub] at h
  norm_num [sum_range_succ,q,y₀,x₁,y₁] at h
  refine ⟨q,h,?_⟩
  have e := r 2
  rw [sample_product d v _ add,map_sub] at e
  change sample d v 2 Z = _
  simpa [sum_range_succ,q,h,y₀] using e

theorem logarithm_two (u : IsUnit Y)
    (c : Summable (fun i : ℕ => ‖(X*Y⁻¹ʳ-1)^(i+1)‖ / (i+1:ℝ)))
    (x₀ : sample d v 0 X = 1) (x₁ : sample d v 1 X = 0)
    (y₀ : sample d v 0 Y = 1) (y₁ : sample d v 1 Y = 0) :
    sample d v 2 (YMCS.ArrayLog.series (X*Y⁻¹ʳ-1)) =
      sample d v 2 X - sample d v 2 Y := by
  obtain ⟨a,b,g⟩ := sample_quotient d v add X Y u x₀ x₁ y₀ y₁
  exact (sample_log d v 2 add _ c a b le_rfl).trans g

#print axioms sample_log
#print axioms sample_quotient
#print axioms logarithm_two
end YMCS.Torus.WilsonLoop.Marked.High
