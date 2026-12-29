import LinkTests

/-!
# The actual noise distribution has inverse-coupling defect cost
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Angular Real
open YMCS.Torus.Vacuum.Slice renaming normal → noiseNorm, normal_pos → noiseNorm_pos
open YMCS.Torus.Vacuum.Slice (cont_factor)
variable {M : Shape} {s b c d R C : ℝ}
variable {f g : Field M → ℂ}


lemma defect_moment (s : ℝ) :
    (∫ g, exp (s/2*defect g) ∂linkNoise s) = noiseNorm (s/2)/noiseNorm s := by
  rw [linkNoise,Angular.weighted,integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul
      (cont_factor s).measurable.ennreal_ofReal (Eventually.of_forall fun _ =>
        ENNReal.ofReal_lt_top)]
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (noiseNorm_pos s).le),smul_eq_mul,
    div_eq_inv_mul _ (noiseNorm s)]
  congr 1
  unfold noiseNorm
  apply integral_congr_ae
  filter_upwards with g
  unfold Slice.factor
  rw [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]
  rw [← exp_add]
  congr 1
  ring

lemma noise_defect :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → (∫ g, defect g ∂linkNoise s) ≤ C/s := by
  obtain ⟨C,p,t⟩ := Forest.uniform_noise
  refine ⟨2*C,by positivity,fun s h => ?_⟩
  letI := noise_prob s
  have i : Integrable defect (linkNoise s) :=
    defect_continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have e : Integrable (fun g => exp (s/2*defect g)) (linkNoise s) :=
    (Real.continuous_exp.comp (continuous_const.mul defect_continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have m := integral_mono (i.const_mul (s/2)) e (fun g => le_trans (le_add_of_nonneg_right
    (by norm_num : (0:ℝ) ≤ 1)) (add_one_le_exp _))
  rw [integral_const_mul,defect_moment] at m
  rw [le_div_iff₀ (zero_lt_one.trans_le h)]
  linarith only [m,t s h]

lemma noise_inverse (s : ℝ) (f : SU → ℂ) :
    (∫ U, f U⁻¹ ∂linkNoise s) = ∫ U, f U ∂linkNoise s := by
  simp only [linkNoise,evaluate_weighted _ (cont_factor s).measurable
    (fun _ => (exp_pos _).le)]
  congr 1
  letI := Slice.right_haar
  letI : IsProbabilityMeasure haar.inv := Measure.isProbabilityMeasure_map
    (μ:=haar) (measurable_inv.aemeasurable)
  letI : haar.inv.IsHaarMeasure := Measure.isHaarMeasure_of_isCompact_nonempty_interior
    haar.inv Set.univ isCompact_univ (by simp) (by simp) (by simp)
  letI : haar.IsInvInvariant := ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  rw [← integral_inv_eq_self (fun U => Slice.factor s U • f U) haar]
  simp only [Slice.factor,Comparison.inverse_charge]

lemma entry_square (g : SU) (i j : Color) :
    ‖g.val i j - (1:Block) i j‖^2 ≤ 2*defect g := by
  rw [Vacuum.square,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  fin_cases i <;> fin_cases j <;>
    simp [(quaternion g).1,(quaternion g).2]
  rw [← Complex.norm_conj (conj _ - 1),map_sub,map_one,Complex.conj_conj]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma entry_even (g : SU) (i j : Color) :
    ‖(g⁻¹).val i j + g.val i j - 2*(1:Block) i j‖ ≤ 2*defect g := by
  have q : (g⁻¹).val i j + g.val i j - 2*(1:Block) i j =
      ((-(2*defect g):ℝ):ℂ) * (1:Block) i j := by
    rw [← Matrix.add_apply,trace_scalar,Matrix.smul_apply,Complex.real_smul,defect]
    push_cast
    ring
  have p : 0 ≤ 2*defect g := (sq_nonneg _).trans (entry_square g i j)
  rw [q,norm_mul,Complex.norm_real,norm_neg,Real.norm_of_nonneg p]
  exact mul_le_of_le_one_right p (entry_le (1:SU).property _ _)

lemma entry_mean (s : ℝ) (i j : Color) :
    ‖(∫ g, g.val i j ∂linkNoise s) - (1:Block) i j‖ ≤ ∫ g, defect g ∂linkNoise s := by
  letI := noise_prob s
  let f (U : SU) := U.val i j
  have h : Continuous f := continuous_subtype_val.matrix_elem _ _
  have t : Continuous (fun U : SU => f U⁻¹) := h.comp continuous_inv
  have a : Integrable f (linkNoise s) :=
    h.integrable_of_hasCompactSupport (.of_compactSpace _)
  have b : Integrable (fun U => f U⁻¹) (linkNoise s) :=
    t.integrable_of_hasCompactSupport (.of_compactSpace _)
  have e : Integrable defect (linkNoise s) :=
    defect_continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have u : ‖∫ g, (f g⁻¹ + f g - 2*(1:Block) i j) ∂linkNoise s‖ ≤
      ∫ g, 2*defect g ∂linkNoise s :=
    norm_integral_le_of_norm_le (e.const_mul _) (ae_of_all _ (fun g => entry_even g i j))
  have m : Integrable (fun U => f U⁻¹ + f U) (linkNoise s) := b.add a
  rw [integral_const_mul,integral_sub m (integrable_const _),integral_add b a,
    noise_inverse s f,integral_const,probReal_univ,one_smul,← two_mul,← mul_sub,norm_mul,
    Complex.norm_ofNat] at u
  exact le_of_mul_le_mul_left u (by norm_num)

lemma entry_second (s : ℝ) (i j : Color) :
    (∫ g, ‖g.val i j - (1:Block) i j‖^2 ∂linkNoise s) ≤
      2*(∫ g, defect g ∂linkNoise s) := by
  letI := noise_prob s
  have h : Continuous (fun U : SU => U.val i j) := continuous_subtype_val.matrix_elem _ _
  rw [← integral_const_mul]
  exact integral_mono (((h.sub continuous_const).norm.pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((continuous_const.mul defect_continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (fun U => entry_square U i j)

#print axioms defect_moment
#print axioms noise_defect
#print axioms noise_inverse
#print axioms entry_square
#print axioms entry_even
#print axioms entry_mean
#print axioms entry_second

end YMCS.Marked.XJ.Match.Compatible
