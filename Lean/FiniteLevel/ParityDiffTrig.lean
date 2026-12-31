import ParityDiffMatch
/-!
# Comparing fermion momenta with and without momentum transfer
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
variable {f g : Sample → ℕ → ℝ} {x y : Sample → ℝ} {d : ℕ}
open YMCS.Terminal.Band

def initial (i : Sample) := q i.p
def finalQ (i : Sample) (n : ℕ) := q (moveBy i.p (i.atZ n))

lemma initial_cos (a : Axis) (d : ℕ) :
    Match d (fun i _ => cosine i.initial a) (fun i => cosine i.initial a) :=
  .fixed fun _ => ⟨1,zero_le_one,fun _ => Real.abs_cos_le_one _⟩

lemma initial_sin (a : Axis) (d : ℕ) :
    Match d (fun i _ => sine i.initial a) (fun i => sine i.initial a) :=
  .fixed fun _ => ⟨1,zero_le_one,fun _ => Real.abs_sin_le_one _⟩

lemma re_match (a : Axis) (d : ℕ) :
    Match d (fun i n => (freq a i n).re) (fun _ => 1) :=
  ⟨(freq_control a d).1.rescale rebase scale_bound,.const 1,(freq_small a d).1⟩

lemma im_match (a : Axis) (d : ℕ) :
    Match d (fun i n => (freq a i n).im) (fun _ => 0) := by
  refine ⟨(freq_control a d).2.rescale rebase scale_bound,.const 0,?_⟩
  simpa only [sub_zero] using (freq_small a d).2

lemma motion (i : Sample) (n : ℕ) (a : Axis) :
    cis (i.finalQ n a) = cis (i.initial a) * freq a i n := by
  have e : cis (i.finalQ n a - i.initial a) = freq a i n := move_tied i.p (i.atZ n) a
  rw [← e,← cis_add,add_sub_cancel]

lemma real_part (p : ℝ) : (cis p).re = Real.cos p := by rw [cis_angle]; simp [-Complex.ofReal_cos,-Complex.ofReal_sin]
lemma imag_part (p : ℝ) : (cis p).im = Real.sin p := by rw [cis_angle]; simp [-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem final_cos (a : Axis) (d : ℕ) :
    Match d (fun i n => cosine (i.finalQ n) a) (fun i => cosine i.initial a) := by
  have e : (fun i n => cosine (i.finalQ n) a) =
      fun i n => cosine i.initial a * (freq a i n).re - sine i.initial a * (freq a i n).im := by
    funext i n
    have h := congrArg Complex.re (motion i n a)
    rw [real_part,Complex.mul_re,real_part,imag_part] at h
    exact h
  rw [e]
  simpa only [mul_one,mul_zero,sub_zero] using
    ((initial_cos a d).mul (re_match a d)).sub ((initial_sin a d).mul (im_match a d))

theorem final_sin (a : Axis) (d : ℕ) :
    Match d (fun i n => sine (i.finalQ n) a) (fun i => sine i.initial a) := by
  have e : (fun i n => sine (i.finalQ n) a) =
      fun i n => cosine i.initial a * (freq a i n).im + sine i.initial a * (freq a i n).re := by
    funext i n
    have h := congrArg Complex.im (motion i n a)
    rw [imag_part,Complex.mul_im,real_part,imag_part] at h
    exact h
  rw [e]
  simpa only [mul_one,mul_zero,zero_add] using
    ((initial_cos a d).mul (im_match a d)).add ((initial_sin a d).mul (re_match a d))

lemma window_match (a : Axis) (d : ℕ) :
    Match d (fun i n => filterAt i.side (pitchOf (i.atZ n) a)) (fun _ => 1) := by
  have e : (fun i n => filterAt i.side (pitchOf (i.atZ n) a)) =
      fun i n => (1 + (freq a i n).re) / 2 := by
    funext i n; rw [freq,phase_re,filterAt]; ring
  rw [e]
  simpa only [one_add_one_eq_two,div_self (by norm_num : (2:ℝ) ≠ 0)] using
    ((Match.const 1).add (re_match a d)).half

lemma filter_match (d : ℕ) : Match d (fun i n => filters (i.atZ n)) (fun _ => 1) := by
  have a := ((window_match 0 d).mul (window_match 1 d)).mul (window_match 2 d)
  simp only [one_mul] at a
  exact a

#print axioms final_cos
#print axioms final_sin
#print axioms filter_match
end Sample
end YMCS.Curvature.Block.Wilson.Differences
end
