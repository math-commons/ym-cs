import LoopMarkedInvert

/-!
# The first changed coefficient passes unchanged through exponential and logarithm
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

variable {α : Type} {d : (α →₀ ℕ) → ℕ}
    {v w : YMCS.Evaluation.Value (α →₀ ℕ)} {n : ℕ}
    (add : ∀ i j, d (i+j) = d i + d j) (zero : d 0 = 0)
    {X Y : Taylor α} {z u : ℂ}

variable (h : Coincide d v w n X) (a : sample d v 0 X = 0) (b : sample d w 0 X = 0)
include add zero h a b

lemma nonlinear {j : ℕ} (e : j < n+1) (p : ℕ) :
    change d v w j (X^(p+2)) = 0 := by
  have k : sample d w 0 (X^(p+1)) = 0 :=
    sample_vanish d w 0 add X _ 1 (by
      intro i hi
      rw [show i = 0 by omega]
      exact b) (by omega)
  have g := h.weaken (show j ≤ n by omega)
  rw [pow_succ,change_mul add (g.pow add zero (p+1)) g,a,k,mul_zero,zero_mul,add_zero]

lemma exp_change {j : ℕ} (e : j ≤ n) :
    change d v w j (NormedSpace.exp X) = change d v w j X := by
  cases j with
  | zero => simp [changed,exp_zero _ _ add zero X a,exp_zero _ _ add zero X b,a,b]
  | succ j =>
    rw [changed,sample_exp _ _ _ add _ a,sample_exp _ _ _ add _ b,← sum_sub_distrib]
    rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
    · simp [changed]
    intro i _ u
    rcases i with _|_ |i
    · simp [sample_one _ _ _ zero]
    · exact (u rfl).elim
    rw [← smul_sub,← changed,nonlinear add zero h a b (by omega) i,smul_zero]

lemma Coincide.exp : Coincide d v w n (NormedSpace.exp X) := by
  intro j hj
  refine sub_eq_zero.mp ?_
  rw [← changed,exp_change add zero h a b hj.le,changed,h j hj,sub_self]

lemma log_change (c : Summable (fun i : ℕ => ‖X^(i+1)‖ / (i+1:ℝ))) {j : ℕ} (e : j ≤ n) :
    change d v w j (YMCS.ArrayLog.series X) = change d v w j X := by
  have k (i : ℕ) : |(-1:ℝ)^i / (i+1:ℝ)| = (i+1:ℝ)⁻¹ := by
    rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (by positivity),one_div]
  have f : Summable (fun i : ℕ => ((-1:ℝ)^i/(i+1:ℝ)) • X^(i+1)) := by
    apply c.of_norm_bounded
    intro i
    rw [norm_smul,Real.norm_eq_abs,k,div_eq_mul_inv,mul_comm]
  change change d v w j (∑' i : ℕ, ((-1:ℝ)^i/(i+1:ℝ)) • X^(i+1)) = _
  rw [← ((change d v w j).hasSum f.hasSum).tsum_eq,tsum_eq_single 0]
  · simp
  rintro (_|i) hi
  · contradiction
  rw [map_smul,nonlinear add zero h a b (by omega) i,smul_zero]

#print axioms nonlinear
#print axioms exp_change
#print axioms Coincide.exp
#print axioms log_change
end YMCS.Torus.WilsonLoop.Marked.High

