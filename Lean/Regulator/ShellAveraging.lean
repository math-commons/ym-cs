import LinkShell
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Angular
open Colour
noncomputable section

open scoped ENNReal

variable (μ : Measure Four) [μ.IsAddHaarMeasure] {S : Set SU}

lemma spin_mass (p : μ shell ≠ 0) (g : SU) (T : Set Four) :
    μ (spin g ⁻¹' T) = μ T := by
  have e := μ.addHaar_image_linearMap (spin g⁻¹) shell
  rw [spin_cover] at e
  have a : ENNReal.ofReal |LinearMap.det (spin g⁻¹)| = 1 :=
    (ENNReal.mul_left_inj p compact_shell.measure_lt_top.ne).mp (by rw [one_mul,e.symm])
  have b : spin g ⁻¹' T = spin g⁻¹ '' T := by
    ext z
    constructor
    · exact fun h => ⟨spin g z,h,spin_inv _ _⟩
    · rintro ⟨w,h,rfl⟩
      change spin g (spin g⁻¹ w) ∈ T
      rwa [spin_comp,inv_mul_cancel,spin_one]
  rw [b,μ.addHaar_image_linearMap,a,one_mul]

lemma spin_test (h : MeasurableSet S) (z : Four) :
    (∫⁻ g, (strip S).indicator (1 : Four → ℝ≥0∞) (spin g z) ∂haar) =
      shell.indicator (fun _ => haar S) z := by
  by_cases b : z ∈ shell
  · rw [Set.indicator_of_mem b]
    obtain ⟨⟨r,U⟩,⟨a,_⟩,rfl⟩ := b
    have eq : (fun g => (strip S).indicator (1 : Four → ℝ≥0∞) (spin g (point (r,U)))) =
        ((fun g => U*g) ⁻¹' S).indicator 1 := by
      funext g
      have t : spin g (point (r,U)) = point (r,U*g) := spin_link U g r
      simp only [Set.indicator,t,in_strip a,Set.mem_preimage,Pi.one_apply]
    rw [eq]
    refine (lintegral_indicator_one (measurable_id.const_mul U h)).trans ?_
    exact (measurePreserving_mul_left haar U).measure_preimage h.nullMeasurableSet
  · have a (g : SU) : spin g z ∉ strip S := by
      rintro ⟨⟨r,U⟩,⟨a,_⟩,e⟩
      apply b
      refine ⟨(r,U*g⁻¹),⟨a,Set.mem_univ _⟩,?_⟩
      rw [← spin_inv g z,← e]
      exact (spin_link _ _ _).symm
    simp only [Set.indicator_of_notMem b,Set.indicator_of_notMem (a _),lintegral_zero]

theorem angular_fraction (p : μ shell ≠ 0) (h : MeasurableSet S) :
    μ (strip S) = haar S * μ shell := by
  have m := measurable_strip h
  let f := fun z : Four => fun g : SU => (strip S).indicator (1 : Four → ℝ≥0∞) (spin g z)
  have j : Measurable (Function.uncurry f) :=
    (measurable_one.indicator m).comp spin_cont.measurable
  have e (g : SU) : (∫⁻ z, f z g ∂μ) = μ (strip S) := by
    have a := (spin g).continuous_of_finiteDimensional.measurable m
    rw [← spin_mass μ p g (strip S),← lintegral_indicator_one a]
    exact lintegral_congr fun z => by simp [f,Set.indicator]
  have q := lintegral_lintegral_swap (j.aemeasurable (μ := μ.prod haar))
  simp only [e,lintegral_const,measure_univ,mul_one] at q
  unfold f at q
  rw [← q]
  simp only [spin_test h]
  rw [lintegral_indicator compact_shell.measurableSet,setLIntegral_const]

end
end YMCS.Torus.Vacuum.Angular
