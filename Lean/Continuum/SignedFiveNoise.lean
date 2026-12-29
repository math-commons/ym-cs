import SignedFiveFactors
/-! Noise control at an arbitrarily small fixed fraction of the logarithmic radius. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}

open Real
variable {τ c : ℝ}
lemma portion_noise (ht : 0 < τ) (d : 0 < c) (V P : ℝ) :
    ∀ᶠ F : ℝ in atTop, ∀ M : Shape, Forest.count M ≤ V*F^3 →
      Forest.noiseCost M (F/τ) (c*MarkFlow.radius F) ≤ exp (-(P*log F)) := by
  obtain ⟨D,h,g⟩ := Forest.uniform_noise
  filter_upwards [eventually_ge_atTop τ,eventually_ge_atTop (3*(V*D)),
    eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (2*τ*(P+12)/c))] with F a b i w M z
  have u := ht.trans_le a
  have j := g _ ((one_le_div ht).mpr a)
  have t := Forest.count_pos M
  have m : 3*Forest.count M * (normal (F/τ/2) / normal (F/τ)) ≤ exp (12*log F) := by
    refine (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ 3*Forest.count M)).trans ?_
    have y : 3*Forest.count M * D ≤ F^4 := by
      linarith only [mul_le_mul_of_nonneg_right z h.le,
        mul_le_mul_of_nonneg_right b (pow_pos u 3).le]
    refine y.trans ?_
    rw [← exp_log (pow_pos u 4),log_pow,exp_le_exp]
    norm_num
    linarith only [log_nonneg i]
  unfold Forest.noiseCost
  refine (mul_le_mul_of_nonneg_right m (exp_pos _).le).trans ?_
  have r : (P+12)*log F ≤ F/τ/2*(c*MarkFlow.radius F) := by
    rw [MarkFlow.radius,show F/τ/2*(c*(log F^2/F)) = c*log F^2/(2*τ) by field_simp,
      le_div_iff₀ (by positivity : 0 < 2*τ)]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ d).mp w) (log_nonneg i)]
  rw [← exp_add,exp_le_exp]
  linarith only [r]


lemma inverse_scale (l : ℕ+) (j : ℕ) :
    ∀ᶠ F : ℝ in atTop, exp (-((↑(j+1:ℕ):ℝ)*log F)) ≤ (4/(l.val*F))^j := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (((l.val:ℝ)/4)^j)]
    with F p b
  rw [exp_neg,exp_nat_mul,exp_log p,pow_succ,div_pow,mul_pow,
    inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [div_pow,div_le_iff₀ (by positivity)] at b
  exact (mul_le_mul_of_nonneg_right b (pow_pos p j).le).trans_eq (by ring)

end YMCS.Marked.Shell.LocalPhase
end
