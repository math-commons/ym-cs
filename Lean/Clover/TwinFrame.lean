import TwinNoise
/-!
# Conditional transport needs no measurable selection of prefix frames
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

lemma transport (p : Continuous T) (q : Carries T) (U : Field M)
    (f : Field N → ℂ) (hf : Continuous f) (β : ℝ) :
    (∫ V, f (T V) * (densityN β (V*U⁻¹) : ℂ) ∂prior M) =
      ∫ Z, f (T Z*T U) ∂noise M β := by
  obtain ⟨K,r⟩ := q U 1
  simp only [one_mul,inv_one,mul_one] at r
  have j : MeasurePreserving (fun Z => K*Z*K⁻¹*U) (prior M) (prior M) := by
    simp only [mul_assoc]
    simpa only [mul_assoc] using
      (show MeasurePreserving (fun Z => K*Z*(K⁻¹*U)) (prior M) (prior M) from
        Slice.fixed_frame K (K⁻¹*U))
  have a : Integrable (fun V => f (T V)*(densityN β (V*U⁻¹):ℂ)) (prior M) :=
    ((hf.comp p).mul (Complex.continuous_ofReal.comp ((density_cont β).comp
      (continuous_id.mul continuous_const)))).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← Momentum.rearranged j a,frame_integral]
  simp only [r,mul_inv_cancel_right,conjugate,Complex.real_smul,mul_comm]

#print axioms transport

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
