import LoopMarkedSampleProduct

/-!
# The first two Taylor moments of a completed exponential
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
theorem sample_vanish (k b : ℕ) (van : ∀ i < b, sample d v i X = 0) (h : n < b*k) :
    sample d v n (X^k) = 0 := by
  induction k generalizing n with
  | zero => simp at h
  | succ k ih =>
    rw [pow_succ',sample_product d v n add]
    apply sum_eq_zero
    intro i hi
    by_cases a : i < b
    · rw [van _ a,zero_mul]
    rw [Nat.mul_succ] at h
    have := mem_range.mp hi
    rw [ih _ (by omega),mul_zero]

variable (z : sample d v 0 X = 0)
include z

lemma sample_exp :
    sample d v n (NormedSpace.exp X) =
      ∑ i ∈ range (n+1), ((i.factorial:ℝ)⁻¹) • sample d v n (X^i) := by
  have s : HasSum (bterm X) (NormedSpace.exp X) := by
    unfold bterm
    simpa only [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_hasSum_exp (𝕂:=ℝ) X)
  have a := (sample d v n).hasSum s
  rw [← a.tsum_eq,tsum_eq_sum (s:=range (n+1))]
  · exact sum_congr rfl fun i _ => map_smul _ _ _
  intro i hi
  have p := mt mem_range.mpr hi
  simp only [bterm,map_smul,sample_vanish d v n add X i 1
    (fun j hj => by rw [show j = 0 by omega]; exact z) (by omega),smul_zero]

include zero
lemma exp_zero : sample d v 0 (NormedSpace.exp X) = 1 := by
  rw [sample_exp d v 0 add X z]
  simp [sample_one d v _ zero]

lemma exp_one : sample d v 1 (NormedSpace.exp X) = sample d v 1 X := by
  rw [sample_exp d v 1 add X z]
  simp [sum_range_succ,sample_one d v _ zero]

lemma exp_two : sample d v 2 (NormedSpace.exp X) =
    sample d v 2 X + (sample d v 1 X)^2/2 := by
  rw [sample_exp d v 2 add X z]
  norm_num [sum_range_succ,sample_one d v _ zero,Nat.factorial,pow_two,sample_product d v 2 add,
    z,Complex.real_smul]
  ring

#print axioms sample_vanish
#print axioms sample_exp
#print axioms exp_zero
#print axioms exp_one
#print axioms exp_two
end YMCS.Torus.WilsonLoop.Marked.High
