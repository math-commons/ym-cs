import GramPowers
import LogReadout
/-!
# Absolute site logarithm including its determinant identity
-/
set_option autoImplicit false
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Gram
noncomputable section
variable {N : Shape}
open YMCS.Ward.Path YMCS.RootCount YMCS.AbsoluteSeries YMCS.KernelRows
open YMCS.SpectralRows YMCS.SpatialCost Real
open YMCS.RowSubstitution YMCS.Evaluation YMCS.AbsoluteComposition
open YMCS.MeanSeries
variable {J : Type} {r ρ : ℝ} {p : J → Point N 1} {hr : 0 ≤ r}


open YMCS.TraceSeries
variable {C q : ℝ} (d : Allowed r ρ C q) {T : Input N J}
    (h : Fits p d.pos.le T 1)

def rateCost (C q : ℝ) := C*(1-q)⁻¹*q
lemma rate_nonneg (d : Allowed r ρ C q) : 0 ≤ rateCost C q :=
  mul_nonneg (mul_nonneg d.constant (inv_nonneg.mpr (sub_nonneg.mpr d.lt.le))) d.decay

include h
theorem sum_log :
    HasSum (fun n => TraceSeries.coeff n • residual ρ T ^ (n+1)) (logs (residual ρ T)) ∧
    Rows (actual site p d.pos.le) (logs (residual ρ T)) (rateCost C q) := by
  have a := d.constant
  have b := d.decay
  have w := d.lt
  have g := ((hasSum_geometric_of_lt_one b w).mul_left C).mul_right q
  obtain ⟨Y,s,y⟩ := KernelRows.series g
    (T := fun n => TraceSeries.coeff n • residual ρ T ^ (n+1))
    (g := actual site p d.pos.le) (fun n => by
      refine KernelRows.mono (KernelRows.scale (d.powers h (n+1)) _) ?_
      rw [abs_of_nonneg (TraceSeries.coeff_nonneg _),pow_succ,← mul_assoc C]
      exact mul_le_of_le_one_left (by positivity) (TraceSeries.coeff_small n))
  rw [logs,s.tsum_eq]
  exact ⟨s,y⟩

theorem sum_at (v : Value (J →₀ ℕ)) (x : Site N) :
    HasSum (fun n : ℕ => TraceSeries.coeff n • traceAt x (ev v (residual ρ T) ^ (n+1)))
      (-evaluate v (root (residual ρ T) x)) := by
  let X := residual ρ T
  have a := (sum_log d h).1
  have t (i : State N) :
      HasSum (fun n : ℕ => TraceSeries.coeff n • (ev v X ^ (n+1)) i i)
        (evaluate v (TraceSeries.logs X i i)) := by
    have r : HasSum (fun n => TraceSeries.coeff n • (X^(n+1)) i i)
        (TraceSeries.logs X i i) := by
      have t := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp a i)) i
      simpa only [HasSum,Matrix.sum_apply,Matrix.smul_apply] using t
    have e := (Evaluation.test v).hasSum r
    have pw (m : ℕ) : (ev v X ^ m) = ev v (X ^ m) := (map_pow (evaluate v).mapMatrix X m).symm
    simp only [pw,ev,Matrix.map_apply,← map_smul]
    exact e
  simp only [root,map_sum,map_neg,sum_neg_distrib,neg_neg,traceAt,Finset.smul_sum]
  exact hasSum_sum fun i _ => t (x,i)

theorem read_sum (v : Value (J →₀ ℕ)) :
    evaluate v (logs (residual ρ T)).trace = ∑' n : ℕ,
      TraceSeries.coeff n • ((ev v (residual ρ T))^(n+1)).trace := by
  have t := (sum_log d h).1
  have b : Continuous (traceAddMonoidHom (State N) (Series J)) := continuous_id.matrix_trace
  have e := (Evaluation.test v).hasSum (t.map (traceAddMonoidHom _ _) b)
  change HasSum (fun n => evaluate v (Matrix.trace (TraceSeries.coeff n • residual ρ T^(n+1))))
    (evaluate v (logs (residual ρ T)).trace) at e
  have pw (n : ℕ) : (residual ρ T ^ n).map (evaluate v) =
      ev v (residual ρ T)^n := map_pow (evaluate v).mapMatrix _ _
  simp only [trace_smul,map_smul,TraceSeries.trace_read,pw] at e
  rw [TraceSeries.trace_read]
  exact e.tsum_eq.symm

open scoped Matrix.Norms.Operator in
theorem exp_total (v : Value (J →₀ ℕ)) :
    Complex.exp (∑ x, evaluate v (root (residual ρ T) x)) =
      (1-ev v (residual ρ T)).det := by
  rw [sum_root,read_sum d h]
  refine TraceSeries.log_of_powers (C := C) _ d.decay (fun n => ?_) d.lt
  have pw (m : ℕ) : (ev v (residual ρ T) ^ m) = ev v (residual ρ T ^ m) :=
    (map_pow (evaluate v).mapMatrix _ _).symm
  rw [pw]
  exact TraceSeries.eval_bound v (d.powers h n) (mul_nonneg d.constant (pow_nonneg d.decay n))

#print axioms sum_log
#print axioms sum_at
#print axioms exp_total

end
end YMCS.Torus.WilsonFree.Gram
