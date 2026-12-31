import ParityStandardProduct
/-!
# Uniform tail estimate for the product cutoff

The only dimension dependence is the number of sites, times
a constant for one fixed triple.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset Metric
open scoped Classical RealInnerProductSpace ENNReal
namespace YMCS.Conditioned
open Triple
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {ι : Type} [Fintype ι] {r : ℝ}

theorem raw_real (s : Set E) (hs : MeasurableSet s) :
    (raw E).real s = ∫ x in s, g x := by
  rw [Measure.real,raw,withDensity_apply _ hs,← ofReal_integral_eq_lintegral_ofReal
    integrable_g.integrableOn (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)

def tailConstant (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :=
  (raw V Set.univ).toReal⁻¹ * ∫ x : V, Real.exp (-(1/4) * ‖x‖ ^ 2)

theorem tail_nonneg : 0 ≤ tailConstant E :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => (Real.exp_pos _).le)

theorem one_tail (hr : 0 ≤ r) :
    (stdGaussian E).real (closedBall 0 r)ᶜ ≤ tailConstant E * Real.exp (-(r^2)/4) := by
  let s := (closedBall (0:E) r)ᶜ
  have hs : MeasurableSet s := measurableSet_closedBall.compl
  have h := integrable_heat (E:=E) (by norm_num : (0:ℝ) < 1/4)
  rw [std_raw,Measure.real,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    tailConstant,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Measure.real,raw_real s hs,← integral_mul_const]
  refine le_trans (setIntegral_mono_on integrable_g.integrableOn
    ((h.mul_const (Real.exp (-(r^2)/4))).integrableOn) hs ?_)
    (setIntegral_le_integral (h.mul_const _) (Eventually.of_forall fun _ => by positivity))
  intro x hx
  have t : r < ‖x‖ := by simpa [s,mem_closedBall] using hx
  simp only [g,← Real.exp_add,Real.exp_le_exp]
  nlinarith

lemma power_loss {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) (n : ℕ) :
    1 - x^n ≤ n * (1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ a b (n:=n))) (sub_nonneg.mpr b)]

theorem product_tail (hr : 0 ≤ r) :
    (full ι E).real (window ι E r)ᶜ ≤
      Fintype.card ι * (tailConstant E * Real.exp (-(r^2)/4)) := by
  have h := one_tail (E:=E) hr
  rw [probReal_compl_eq_one_sub measurableSet_closedBall] at h
  rw [probReal_compl_eq_one_sub measurable_window,Measure.real,full_mass,ENNReal.toReal_pow]
  have b : (stdGaussian E).real (closedBall 0 r) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact (power_loss measureReal_nonneg b _).trans
    (mul_le_mul_of_nonneg_left h (by positivity))

#print axioms raw_real
#print axioms one_tail
#print axioms product_tail
end YMCS.Conditioned
end
