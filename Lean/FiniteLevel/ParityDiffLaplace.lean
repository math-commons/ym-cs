import ParityDiffWaves
/-!
# Uniform control of the scaled Green function and centered derivative
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Differences
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
open Bloch
variable {L : ℕ+}
namespace Sample

lemma freq_square (a : Axis) (i : Sample) (n : ℕ) :
    ((freq a i n).re - 1)^2 + (freq a i n).im^2 =
      omega i.side (pitchOf (i.atZ n) a) := by
  have e := phase_dist i.side (pitchOf (i.atZ n) a)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero] at e
  rw [pow_two,pow_two]
  exact e

lemma omega_control (a : Axis) (d : ℕ) :
    Control span d (fun i n => omega i.side (pitchOf (i.atZ n) a) / i.scale^2) := by
  obtain ⟨u,v⟩ := freq_small a d
  simpa only [div_pow,← add_div,freq_square] using u.sq.add v.sq

theorem laplace_control (d : ℕ) : Control span d laplace := by
  have h := ((omega_control 0 d).add (omega_control 1 d)).add (omega_control 2 d)
  simp only [← add_div] at h
  exact h

theorem green (d : ℕ) : Control span d (fun i n => (laplace i n)⁻¹) :=
  (laplace_control d).inv laplace_reciprocal laplace_local

def gradient (i : Sample) (n : ℕ) := -(freq 2 i n).im / stiffness (i.atZ n)

lemma kernel_real (i : Sample) (n : ℕ) :
    lineKernel (i.atZ n) = Complex.I * (gradient i n:ℂ) := by
  let k := i.atZ n
  have e : Fourier.centered i.side k.2.2 = Complex.I * (freq 2 i n).im := by
    change Fourier.centered i.side k.2.2 =
      Complex.I * (Fourier.phase i.side k.2.2).im
    rw [centered_eq,Complex.im_eq_sub_conj]
    field_simp [Complex.I_ne_zero]
  change lineKernel k = _
  rw [lineKernel,e,gradient,Complex.ofReal_div,Complex.ofReal_neg]
  unfold k
  ring

theorem kernel_control (d : ℕ) :
    Control span d (fun i n => i.scale * gradient i n) := by
  have eq : (fun i n => i.scale * gradient i n) =
      (fun i n => -((freq 2 i n).im / i.scale) * (laplace i n)⁻¹) := by
    funext i n
    rw [gradient,laplace,inv_div]
    by_cases h : stiffness (i.atZ n) = 0
    · simp [h]
    field_simp [i.scale_pos.ne']
  rw [eq]
  exact (freq_small 2 d).2.neg.mul (green d)

end Sample
#print axioms Sample.green
#print axioms Sample.kernel_real
#print axioms Sample.kernel_control
end YMCS.Curvature.Block.Wilson.Differences
end
