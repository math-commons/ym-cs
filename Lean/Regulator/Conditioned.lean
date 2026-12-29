import Majorant

/-!
# The actual conditioned product of independent triples

The coefficient algebra can have any finite dimension. Bounds on
a clipped extension of each monomial are used only for integrability.
-/

namespace YMCS.Conditioned

open MeasureTheory Metric Real ProbabilityTheory Triple
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

def Z (r : ℝ) := ∫ x in closedBall (0 : E) r, g x ∂μ

def law (r : ℝ) :=
  (ENNReal.ofReal (Z μ r))⁻¹ • (μ.restrict (closedBall 0 r)).withDensity
    (fun x => ENNReal.ofReal (g x))

theorem prob {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (law μ r) := by
  have h0 : 0 < Z μ r := positive μ hr
  have hg : 0 ≤ᵐ[μ.restrict (closedBall (0 : E) r)] (g (E := E)) :=
    Filter.Eventually.of_forall fun _ => (exp_pos _).le
  constructor
  unfold law
  rw [Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ,← ofReal_integral_eq_lintegral_ofReal (finite μ r) hg]
  exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr h0)) ENNReal.ofReal_ne_top

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma density_measurable :
    Measurable (fun x : E => ENNReal.ofReal (g x)) := by
  unfold g
  fun_prop

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [NormedSpace ℝ E] in
theorem eval (r : ℝ) (f : E → ℝ) :
    (∫ x, f x ∂law μ r) =
      (∫ x in closedBall (0 : E) r, f x * g x ∂μ) / Z μ r := by
  unfold law
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
    density_measurable (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  have hz : 0 ≤ Z μ r := integral_nonneg (fun _ => (exp_pos _).le)
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hz, smul_eq_mul,
    ENNReal.toReal_ofReal (show 0 ≤ g _ from (exp_pos _).le)]
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

theorem symmetric (r : ℝ) :
    MeasurePreserving Neg.neg (law μ r) (law μ r) := by
  have mirror : μ.map Neg.neg = μ := by
    simpa [abs_inv,abs_pow] using Measure.map_addHaar_smul μ (r := -1) (by norm_num)
  let ν := μ.restrict (closedBall (0 : E) r)
  have hs : ν.map Neg.neg = ν := by
    have h := Measure.restrict_map measurable_neg
      (μ := μ) (s := closedBall (0 : E) r) measurableSet_closedBall
    have pre : Neg.neg ⁻¹' closedBall (0 : E) r = closedBall 0 r := by
      ext; simp [mem_closedBall]
    rw [mirror, pre] at h
    exact h.symm
  refine ⟨measurable_neg,?_⟩
  unfold law
  rw [Measure.map_smul]
  congr 1
  ext s h
  have u := setLIntegral_map (μ := ν) h density_measurable measurable_neg
  rw [hs] at u
  rw [Measure.map_apply measurable_neg h, withDensity_apply _ (measurable_neg h),
    withDensity_apply _ h]
  simpa [ν,g] using u.symm

open Monomials Majorant
variable {ι α R : Type*} [LinearOrder ι] [NormedCommRing R]
    [MeasurableSpace R] (D : Data ι α E R)

omit [LinearOrder ι] in
theorem moment {r : ℝ} (hr : 0 < r) (dim : Module.finrank ℝ E = 3)
    (same : ∀ x ∈ closedBall (0:E) r, D.Q x = max 1 ‖x‖) :
    ∫ x, bell D x ∂law μ r ≤ 24576 := by
  rw [eval]
  have nn (x : E) : 0 ≤ bell D x :=
    mul_nonneg (pow_nonneg (D.Qnn x) _) (exp_pos _).le
  have eq (x : E) (hx : x ∈ closedBall (0:E) r) : bell D x ≤ 1 * envelope ‖x‖ := by
    simp only [bell, same x hx, Triple.envelope,one_mul,le_refl]
  exact (average μ dim hr zero_le_one (bell D) nn eq).trans (by norm_num)

omit [LinearOrder ι] [μ.IsAddHaarMeasure] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E] [BorelSpace E] in
theorem bell_integrable {ν : Measure E} [IsProbabilityMeasure ν] :
    Integrable (bell D) ν := by
  have hm : Measurable (bell D) :=
    (D.measQ.pow_const _).mul ((D.measQ.pow_const _).div_const _).exp
  refine Integrable.of_bound hm.aestronglyMeasurable (D.B^6*exp (D.B^2/4))
    (Filter.Eventually.of_forall fun x => ?_)
  unfold bell
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (D.Qnn _) _) (exp_pos _).le)]
  apply mul_le_mul (pow_le_pow_left₀ (D.Qnn _) (D.top _) _)
  · exact exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (D.Qnn _) (D.top _) _) (by norm_num))
  · exact (exp_pos _).le
  · exact pow_nonneg D.Bnn _

variable [Fintype ι]
def product (r : ℝ) : Measure (ι → E) := Measure.pi (fun _ => law μ r)

omit [LinearOrder ι] in
theorem flip {r : ℝ} (hr : 0 < r) :
    MeasurePreserving Neg.neg (product (ι := ι) μ r) (product μ r) := by
  letI := prob μ hr
  exact measurePreserving_pi (fun _ => law μ r) (fun _ => law μ r)
    (f := fun _ => Neg.neg) fun _ => symmetric μ r

open scoped Ring

theorem physical [DecidableEq α] [Countable α]
    [NormOneClass R] [NormedAlgebra ℝ R] [NormedAlgebra ℚ R]
    [CompleteSpace R] [BorelSpace R] [SecondCountableTopology R]
    {r : ℝ} (hr : 0 < r) (dim : Module.finrank ℝ E = 3)
    (same : ∀ x ∈ closedBall (0:E) r, D.Q x = max 1 ‖x‖)
    (even : ∀ x, D.Q (-x) = D.Q x)
    (odd : ∀ a, D.degree a = 1 → ∀ X, D.term a (-X) = -D.term a X)
    (T : Test D) (small : T.C*T.u ≤ 1/1048576) {x : ι} {A : Finset ι} (hx : x ∈ A) :
    let I := ∫ X, NormedSpace.exp (D.sum A X) ∂product μ r
    let J := ∫ X, NormedSpace.exp (D.sum (A.erase x) X) ∂product μ r
    let z := I * J⁻¹ʳ - 1
    IsUnit I ∧ IsUnit J ∧ Summable (fun n : ℕ => ‖z^(n+1)‖ / (n+1 : ℝ)) ∧
    ∑' n : ℕ, ‖z^(n+1)‖ / (n+1 : ℝ) ≤ D.s^2 := by
  letI := prob μ hr
  letI : IsProbabilityMeasure (product (ι := ι) μ r) := by unfold product; infer_instance
  let hp : D.Parity (product μ r) :=
    ⟨Neg.neg, flip μ hr, measurableEmbedding_neg, fun X i => even (X i), odd⟩
  have ind : Owner.Lists.Independent (product (ι := ι) μ r) :=
    iIndepFun_pi (μ := fun _ : ι => law μ r) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  exact high_log T hp ind 0 (ν := law μ r)
    (fun i => (measurePreserving_eval (fun _ : ι => law μ r) i).map_eq)
    (bell_integrable D) (moment μ D hr dim same) small hx

end
end YMCS.Conditioned
