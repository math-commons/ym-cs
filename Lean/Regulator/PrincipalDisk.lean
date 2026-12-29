import MetricData

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

namespace Datum
variable (x : Datum) (τ : ℝ)

lemma flip (z : ℂ) : t z = (u z - 1)*(u (-z) - 1) := by
  simp only [u,t,mul_neg,Complex.exp_neg]
  have h := Complex.exp_ne_zero (Complex.I*z)
  field_simp
  ring

lemma digit_real (n : ℕ) (a : ℝ) :
    digit n (-(a:ℂ)) = conj (digit n (a:ℂ)) := by
  simp [digit,u,← Complex.exp_conj]

lemma ratio_zero (i : Axis) :
    x.ratio 0 i = ((‖digit x.n.val (x.v 0 i)‖^2:ℝ):ℂ) := by
  rw [ratio,v_zero,digit_real,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma large (i : Axis) : 1/2 ≤ ‖digit x.n.val (x.v 0 i)‖ := by
  rw [v_zero]
  apply le_trans _ (principal _ (by positivity) _ ?_)
  · rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  rw [abs_div,abs_of_pos (show 0 < (x.n.val:ℝ) by positivity),
    mul_div_cancel₀ _ (show (x.n.val:ℝ) ≠ 0 by positivity)]
  exact Complex.abs_arg_le_pi _

lemma ratio_lower (i : Axis) : 1/4 ≤ ‖x.ratio 0 i‖ := by
  rw [ratio_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith [large x i]

lemma digit_bound {n : ℕ} {m : Index} {v : Modes} (h : Chart n m v) (i : Axis) :
    ‖digit n (v i)‖ ≤ 30 := by
  rcases h with h|h
  · norm_num [h.1,digit]
  apply (digit_le (h i)).trans
  exact div_le_self (by norm_num) (by simp)

theorem ratio_uniform (i : Axis) : Uniform (fun x : Datum => fun z => x.ratio z i) := by
  refine ⟨1/16,30*30,by norm_num,by norm_num,?_⟩
  intro b z h
  constructor
  · have d : DifferentiableAt ℂ (fun a => b.v a i) z := diff_line _ _ _ _ _ _
    unfold ratio digit u
    fun_prop
  change ‖b.ratio z i‖ ≤ _
  rw [ratio,norm_mul]
  have g := shifted_chart _ b.q b.dir h (central_mem b.n b.q)
  exact mul_le_mul (digit_bound g i) (digit_bound g.neg i) (norm_nonneg _) (by norm_num)

end Datum
end
end YMCS.Torus.Schur.Window
