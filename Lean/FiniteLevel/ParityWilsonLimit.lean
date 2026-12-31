import ParityWilsonPhase
/-!
# Reading the phase along a curved analytic path

The acceleration does not contribute because the first derivative is zero.
This permits either the projective parametrization or the true exponential
displacement used in the first integration.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset
open scoped Classical ContDiff ComplexConjugate
namespace YMCS.Curvature.Block.Wilson
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.VacuumDensity.Mixed.Infinitesimal
open Continuation.Combined.Axial.RegularCover
open YMCS.Variation YMCS.Ward
variable {N : Shape}

lemma second_limit {F : ℝ → ℝ} (h : ContDiffAt ℝ ω F 0)
    (z : F 0 = 0) (d : D₁ F 0 = 0) :
    Tendsto (fun t => F t / t^2) (𝓝[≠] 0) (𝓝 (D₂ F 0 1 1 / 2)) := by
  obtain ⟨P,r,b⟩ := h.analyticAt
  have a (t : ℝ) (n : ℕ) :
      P n (fun _ => t) = t^n * (iteratedFDeriv ℝ n F 0 (fun _ => 1) / (n.factorial:ℝ)) := by
    have m := (P n).map_smul_univ (fun _ => t) (fun _ => (1:ℝ))
    simp only [prod_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at m
    rw [m,← b.factorial_smul,nsmul_eq_mul,mul_div_cancel_left₀ _ (by exact_mod_cast n.factorial_ne_zero)]
  have p (t : ℝ) : P.partialSum 3 t = t^2 * (D₂ F 0 1 1 / 2) := by
    simp only [FormalMultilinearSeries.partialSum,sum_range_succ,sum_range_zero,a]
    have x : iteratedFDeriv ℝ 1 F 0 (fun _ => 1) = 0 := by
      simp only [iteratedFDeriv_succ_apply_right]
      exact DFunLike.congr_fun d 1
    have y : iteratedFDeriv ℝ 2 F 0 (fun _ => 1) = D₂ F 0 1 1 := by
      simp only [iteratedFDeriv_succ_apply_right]
      rfl
    rw [x,y,show iteratedFDeriv ℝ 0 F 0 (fun _ => 1) = 0 from z]
    norm_num [Nat.factorial]
  obtain ⟨K,e⟩ := Asymptotics.isBigO_iff.mp
    (HasFPowerSeriesAt.isBigO_sub_partialSum_pow (f:=F) (p:=P) (x:=0) ⟨r,b⟩ 3)
  have small : Tendsto (fun t : ℝ => K * ‖t‖) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      have h : Continuous (fun t : ℝ => K * ‖t‖) := by fun_prop
      simpa using h.tendsto 0)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ small
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
  have nz : t ≠ 0 := hn
  rw [div_sub' (pow_ne_zero 2 nz),norm_div,norm_pow,div_le_iff₀ (by positivity)]
  simp only [zero_add,norm_pow,norm_norm,p] at ht
  exact ht.trans_eq (by ring)

theorem phase_limit {q : ℝ → Vars N} (a : ContDiffAt ℝ ω q 0) (b : q 0 = 0)
    (A : Fields N) (c : HasDerivAt q (pack N A) 0) :
    Tendsto (fun t => phase (q t) / t^2) (𝓝[≠] 0) (𝓝 (quadratic N A)) := by
  have g : ContDiffAt ℝ ω phase (q 0) := by rw [b]; exact phase_smooth
  have z : (phase ∘ q) 0 = 0 := by rw [Function.comp_apply,b,phase_zero]
  have d : D₁ (phase ∘ q) 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [comp₁ a g,b,phase_stationary]
    rfl
  have l := second_limit (g.comp _ a) z d
  have w : D₁ q 0 1 = pack N A := by
    rw [D₁,c.hasFDerivAt.fderiv]
    simp
  rw [comp₂ a g,b,phase_stationary,w,_root_.zero_apply,zero_add,phase_coefficient] at l
  exact l

#print axioms second_limit
#print axioms phase_limit
end YMCS.Curvature.Block.Wilson
end
