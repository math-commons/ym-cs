import SourceMoment

/-!
A real logarithm estimate at the actual coupling. The fourth source
controls the small inherited difference in one common real measure.
-/

namespace YMCS.PhysicalScalar
open MeasureTheory SourceMoment
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {P : Ω → ℝ}
  {A E B T : Ω → ℂ} {N q : ℝ}

def variation (P : Ω → ℝ) (F : Ω → ℂ) (x : Ω) := (insertTerm P F x).re

theorem numerator {F : Ω → ℂ} (h : Control ν P F N q) :
    (average ν P F).re = (∫ x, variation P F x ∂ν) / mass ν P := by
  rw [average,Complex.div_ofReal_re]
  exact congrArg (fun r : ℝ => r / mass ν P) (integral_re h.int).symm

theorem linear (a : Control ν P A N q) (e : Control ν P E N q)
    (b : Control ν P B N q) (t : Control ν P T N q)
    (same : ∀ x, (T x).re = q*((A x).re-((E x).re+(B x).re)/2)) :
    (average ν P T).re =
      q*((average ν P A).re-((average ν P E).re+(average ν P B).re)/2) := by
  have va : Integrable (variation P A) ν := a.int.re
  have ve : Integrable (variation P E) ν := e.int.re
  have vb : Integrable (variation P B) ν := b.int.re
  have eq (x : Ω) : variation P T x =
      q * (variation P A x - (variation P E x + variation P B x)/2) := by
    simp only [variation,insertTerm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,same]
    ring
  rw [numerator t,numerator a,numerator e,numerator b]
  simp_rw [eq]
  have h : Integrable (fun x => (variation P E x + variation P B x)/2) ν :=
    (ve.add vb).div_const 2
  rw [integral_const_mul,integral_sub va h,
    integral_div,integral_add ve vb]
  ring

theorem cancellation (hq : 0 < q) (a : Control ν P A N q) (e : Control ν P E N q)
    (b : Control ν P B N q) (t : Control ν P T N q)
    (same : ∀ x, (T x).re = q*((A x).re-((E x).re+(B x).re)/2)) :
    |Real.log ‖Z ν P A‖ - (Real.log ‖Z ν P E‖ + Real.log ‖Z ν P B‖)/2| ≤
      5/2 * (N/q^2) := by
  have v := (Complex.abs_re_le_norm _).trans t.first_le
  rw [linear a e b t same,abs_mul,abs_of_pos hq] at v
  have bound := (le_div_iff₀' hq).mpr v
  rw [show N/(2*q)/q = (N/q^2)/2 by ring] at bound
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp bound,abs_le.mp a.linear,
    abs_le.mp e.linear,abs_le.mp b.linear]

end
end YMCS.PhysicalScalar
