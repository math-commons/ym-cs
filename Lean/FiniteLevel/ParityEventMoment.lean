import ParityStandardTail
/-!
# Cost of conditioning an observable with a finite second moment
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace YMCS.Conditioned
variable {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω} {f : Ω → ℝ}

lemma centered_square [IsFiniteMeasure μ] (i : Integrable f μ)
    (j : Integrable (fun x => f x ^ 2) μ) (t : ℝ) :
    Integrable (fun x => (f x - t)^2) μ ∧
    (∫ x, (f x - t)^2 ∂μ) =
      (∫ x, f x ^ 2 ∂μ) - 2*t * (∫ x, f x ∂μ) + μ.real Set.univ * t^2 := by
  rw [show (fun x => (f x - t)^2) =
    (fun x => f x ^ 2 - 2*t * f x + t^2) from funext fun x => by ring]
  have c := i.const_mul (2*t)
  have k := integrable_const (μ:=μ) (t^2)
  have m : Integrable (fun x => f x ^ 2 - 2*t * f x) μ := j.sub c
  exact ⟨m.add k,by rw [integral_add m k,integral_sub j c,
    integral_const_mul,integral_const,smul_eq_mul]⟩

lemma small_square [IsFiniteMeasure μ] (s : Set Ω)
    (i : Integrable f μ) (j : Integrable (fun x => f x ^ 2) μ) :
    (∫ x in s, f x ∂μ)^2 ≤ μ.real s * ∫ x, f x ^ 2 ∂μ := by
  have p : 0 ≤ μ.real s := measureReal_nonneg
  rcases p.eq_or_lt with z|p
  · have e := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp z.symm
    simp [← z,Measure.restrict_eq_zero.mpr e]
  have h := centered_square (μ:=μ.restrict s) i.integrableOn j.integrableOn
    ((∫ x in s, f x ∂μ) / μ.real s)
  have u := h.2.le.trans' (integral_nonneg (fun x => sq_nonneg (f x - _)))
  rw [show (μ.restrict s).real Set.univ = μ.real s by simp [Measure.real]] at u
  change 0 ≤ _ - _ + μ.real s * _ at u
  field_simp at u
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (s:=s) j (Eventually.of_forall fun _ => sq_nonneg _)) p.le)

theorem event_square [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    (cond : μ.restrict s = (μ s) • ν)
    (i : Integrable f μ) (j : Integrable (fun x => f x ^ 2) μ) :
    (μ.real s * ((∫ x, f x ∂ν) - ∫ x, f x ∂μ)) ^ 2 ≤
      μ.real sᶜ * ∫ x, f x ^ 2 ∂μ := by
  let m := ∫ x, f x ∂μ
  obtain ⟨a,b⟩ := centered_square i j m
  have c : Integrable (fun x => f x - m) μ := i.sub (integrable_const m)
  have e : (∫ x in sᶜ, f x - m ∂μ) = -(μ.real s * ((∫ x, f x ∂ν) - m)) := by
    have t := integral_add_compl hs c
    rw [integral_sub i (integrable_const m),integral_const,probReal_univ,one_smul,
      integral_sub i.integrableOn (integrable_const m),setIntegral_const,smul_eq_mul,cond,
      integral_smul_measure] at t
    change μ.real s * _ - _ + _ = m - m at t
    linarith
  have h := small_square sᶜ c a
  rw [e,neg_sq,b,probReal_univ] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by change _ - 2*m*m + 1*m^2 ≤ _; nlinarith)
    measureReal_nonneg)

#print axioms small_square
#print axioms event_square
end YMCS.Conditioned
end
