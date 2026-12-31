import ParityDiffPhase
/-!
# Mesh-scale differences of the real and imaginary parts of a mode

A step multiplies the mode by a fixed unit complex number. Subtracting
the identity and scaling by the side length leaves a bounded matrix.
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
open YMCS.Marked.FiniteLevel.FiveBox

namespace Sample

lemma freq_unit (a : Axis) (i : Sample) (n : ℕ) : ‖freq a i n‖ = 1 :=
  Momentum.norm _ _

theorem freq_control (a : Axis) (d : ℕ) :
    Control size d (fun i n => (freq a i n).re) ∧
      Control size d (fun i n => (freq a i n).im) := by
  let w := fun i => (i.size:ℂ) * (jump a i - 1)
  have u : Bounded (fun i n => (freq a i n).re) :=
    fun n => ⟨1,zero_le_one,fun i => (Complex.abs_re_le_norm _).trans (freq_unit a i n).le⟩
  have v : Bounded (fun i n => (freq a i n).im) :=
    fun n => ⟨1,zero_le_one,fun i => (Complex.abs_im_le_norm _).trans (freq_unit a i n).le⟩
  have b : Bounded (fun i _ => (w i).re) :=
    fun _ => ⟨8,by norm_num,fun i => (Complex.abs_re_le_norm _).trans (jump_bound a i)⟩
  have c : Bounded (fun i _ => (w i).im) :=
    fun _ => ⟨8,by norm_num,fun i => (Complex.abs_im_le_norm _).trans (jump_bound a i)⟩
  have k (i : Sample) (n : ℕ) : (i.size:ℂ) * (freq a i (n+1) - freq a i n) =
      freq a i n * w i := by rw [freq_step]; unfold w; ring
  induction d with
  | zero => exact ⟨u,v⟩
  | succ d ih =>
    refine ⟨⟨u,?_⟩,⟨v,?_⟩⟩
    · have e : step size (fun i n => (freq a i n).re) = fun i n =>
          (freq a i n).re * (w i).re - (freq a i n).im * (w i).im := by
        funext i n
        have H := congrArg Complex.re (k i n)
        rw [Complex.re_ofReal_mul,Complex.sub_re,Complex.mul_re] at H
        exact H
      rw [e]
      exact (ih.1.mul (.fixed b)).sub (ih.2.mul (.fixed c))
    · have e : step size (fun i n => (freq a i n).im) = fun i n =>
          (freq a i n).re * (w i).im + (freq a i n).im * (w i).re := by
        funext i n
        have H := congrArg Complex.im (k i n)
        rw [Complex.im_ofReal_mul,Complex.sub_im,Complex.mul_im] at H
        exact H
      rw [e]
      exact (ih.1.mul (.fixed c)).add (ih.2.mul (.fixed b))

lemma freq_small (a : Axis) (d : ℕ) :
    Control span d (fun i n => ((freq a i n).re - 1) / i.scale) ∧
      Control span d (fun i n => (freq a i n).im / i.scale) := by
  obtain ⟨u,v⟩ := freq_control a d
  constructor
  · refine (u.sub (.const 1)).normalize rebase scale_bound (fun i => i.scale_pos.ne') ?_
    intro n
    refine ⟨8*(n+1),by positivity,fun i => ?_⟩
    dsimp only
    rw [abs_div,abs_of_pos i.scale_pos,div_le_iff₀ i.scale_pos]
    have h := (Complex.abs_re_le_norm _).trans (freq_near a i n)
    rwa [Complex.sub_re,Complex.one_re] at h
  · refine v.normalize rebase scale_bound (fun i => i.scale_pos.ne') ?_
    intro n
    refine ⟨8*(n+1),by positivity,fun i => ?_⟩
    dsimp only
    rw [abs_div,abs_of_pos i.scale_pos,div_le_iff₀ i.scale_pos]
    have h := (Complex.abs_im_le_norm _).trans (freq_near a i n)
    rwa [Complex.sub_im,Complex.one_im,sub_zero] at h

end Sample
#print axioms Sample.freq_control
#print axioms Sample.freq_small
end YMCS.Curvature.Block.Wilson.Differences
end
