import SchurBareMetric
/-!
# Restoring the square root of the bare coupling and the exact Maxwell law
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus hiding face
open ProbabilityTheory MeasureTheory
variable {L : ℕ+} {β : ℝ}

theorem form_scale (r : ℝ) (A B : Config L) : form A (r • B) = r * form A B := by
  simp only [form, Fourier.energy, mul_sum, ← mul_div_assoc]
  refine sum_congr rfl fun _ _ => ?_
  congr 1
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [face,Pi.smul_apply,smul_eq_mul]
  ring

lemma form_scale_left (r : ℝ) (A B : Config L) :
    form (r • A) B = r * form A B := by
  rw [(curl_energy L).symm,form_scale,(curl_energy L).symm B]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : E → Config L}

theorem normalize (hb : 0 < β) (l : Readout (metric β (Schur.wilson (cube L))) B) :
    Readout form (fun x => Real.sqrt β • B x) := by
  have p := Real.sqrt_pos.mpr hb
  have t : β * (Real.sqrt β)⁻¹ = Real.sqrt β := by
    rw [← div_eq_mul_inv,div_eq_iff p.ne',← sq,Real.sq_sqrt hb.le]
  intro x
  obtain ⟨v,e,r⟩ := l ((Real.sqrt β)⁻¹ • x)
  refine ⟨v,?_,?_⟩
  · intro u
    have a := e u
    rw [bare_metric hb.le, bare_metric hb.le, mul_right_inj' hb.ne', form_scale] at a
    simp only [form_scale,a,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
  · intro z
    have a := r z
    rw [bare_metric hb.le,form_scale,← mul_assoc,t] at a
    exact (form_scale_left _ _ _).trans a

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {J : E →L[ℝ] Config L} {m n : ℕ}

theorem true_flux (hb : 0 < β) (l : Ladder (metric β (Schur.wilson (cube L))) J) :
    ((stdGaussian E).map (Real.sqrt β • J)).map (curvature L) = (law L).map (curvature L) :=
  Readout.flux (B:=Real.sqrt β • J) (normalize hb l.readout)

theorem true_lower (hb : 0 < β) (l : Ladder (metric β (Schur.wilson (cube L))) J)
    (e : L.val = 8*m*n) (u : 0 < m) (v : 2 ≤ n) :
    threshold ≤ (n:ℝ)^6 * ∫ z, observable L n (Real.sqrt β • J z) ∂stdGaussian E :=
  Readout.lower (B:=Real.sqrt β • J) (normalize hb l.readout) e u v

#print axioms form_scale
#print axioms form_scale_left
#print axioms normalize
#print axioms true_flux
#print axioms true_lower

end YMCS.Curvature.Block
