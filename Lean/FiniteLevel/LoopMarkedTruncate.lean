import LoopMarkedTally

/-!
# The finite price of the integrated exponential requires only finitely many moments
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

variable {α : Type} (m : α →₀ ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)

include hw
lemma bucket_exp (X : Taylor α) (z : entry 0 X = 0) {n : ℕ} (h : tally m ≤ n) :
    bucket m w (NormedSpace.exp X - 1) ≤ ∑ i ∈ range n, (bucket m w X)^(i+1) := by
  have e : bucket m w (NormedSpace.exp X - 1) =
      bucket m w (∑ i ∈ range n, bterm X (i+1)) := by
    apply sum_congr rfl
    intro u hu
    rw [trunc_exp _ X z ((tally_mono ((below_iff _ _).mp hu)).trans h)]
  rw [e]
  refine (bucket_sum m w hw _ _).trans (sum_le_sum fun i _ => ?_)
  rw [bterm,bucket_scale]
  apply le_trans _ (bucket_pow m w hw _ _)
  apply mul_le_of_le_one_left (bucket_pos m w hw _)
  rw [abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → Taylor α}
omit hw in
lemma bucket_int (hi : Integrable F μ) : Integrable (fun x => bucket m w (F x)) μ :=
  integrable_finsetSum (below m) fun i _ =>
    (((projection i).integrable_comp hi).norm.const_mul (amount w i))

lemma bucket_average (hi : Integrable F μ) :
    bucket m w (∫ x, F x ∂μ) ≤ ∫ x, bucket m w (F x) ∂μ := by
  unfold bucket
  rw [integral_finsetSum (below m) (f:=fun i x => amount w i * ‖entry i (F x)‖)
    (fun i _ => ((projection i).integrable_comp hi).norm.const_mul _)]
  apply sum_le_sum
  intro i _
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (amount_pos w hw _)
  change ‖projection i _‖ ≤ _
  rw [← (projection i).integral_comp_comm hi]
  exact norm_integral_le_integral_norm _

lemma exp_average [IsProbabilityMeasure μ] {n : ℕ} {g : Ω → ℝ} {q : ℝ}
    (z : ∀ x, entry 0 (F x) = 0) (h : tally m ≤ n)
    (hi : Integrable (fun x => NormedSpace.exp (F x)) μ)
    (hb : ∀ x, ∑ i ∈ range n, (bucket m w (F x))^(i+1) ≤ g x)
    (hg : Integrable g μ) (hq : ∫ x, g x ∂μ ≤ q) :
    bucket m w ((∫ x, NormedSpace.exp (F x) ∂μ) - 1) ≤ q := by
  have u := hi.sub (integrable_const (1 : Taylor α))
  have e := (bucket_average m w hw u).trans (integral_mono (bucket_int m w u) hg
    (fun x => (bucket_exp m w hw (F x) (z x) h).trans (hb x)))
  simp only [Pi.sub_apply] at e
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul] at e
  exact e.trans hq

#print axioms bucket_exp
#print axioms bucket_int
#print axioms bucket_average
#print axioms exp_average
end YMCS.Torus.WilsonLoop.Marked.High
