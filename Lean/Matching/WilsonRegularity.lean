import PhaseHolder
/-!
# The deterministic Wilson estimate, with the section fixed by curl inversion
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {m : ℕ+}
open YMCS.Curvature.Block.Wilson.Differences (extent extent_cost extent_zero)
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
open YMCS.CloverTail

open YMCS.CloverTail.Convolution (power)
open Spatial (order atSite)
variable {D : ℝ}

lemma four_abs {A B C E a b c e X : ℝ}
    (ha : |A-a| ≤ X) (hb : |B-b| ≤ X) (hc : |C-c| ≤ X) (he : |E-e| ≤ X) :
    |A-B-(C-E)-(a-b-(c-e))| ≤ 4*X := by
  rw [abs_le] at *
  constructor <;> linarith

theorem phase_regular (hD : 0 < D) (h : Moments4 D) (m : ℕ+) :
    Spatial.Regular (4*(4*(D*greenCost))) (phaseMatrix (recover m)) := by
  rintro ⟨a,b,c⟩ ⟨d,e,t⟩ x i j
  change |phaseMatrix (recover m) (((i,a),c),b) (((j,d),t),e) -
    phaseMatrix (recover m) (((x,a),c),b) (((j,d),t),e)| ≤ _
  have u := Spatial.nonneg x i
  have v := Spatial.nonneg i j
  have w := Spatial.nonneg x j
  have gp := green_pos
  have pos : 0 ≤ 4*(4*(D*greenCost)) * √(sep x i) *
      (power order (sep i j) + power order (sep x j)) := by unfold power; positivity
  rcases lt_or_ge a b with p|p
  · rcases lt_or_ge d e with q|q
    · rw [phase_four i j a b c d e t p q,phase_four x j a b c d e t p q,
        mul_assoc 4 (4*(D*greenCost)),mul_assoc 4,sep_sub i j,sep_sub x j]
      have o : sep x i = sep (i-j) (x-j) := by
        rw [sub_eq_add_neg,sub_eq_add_neg,sep_translate,Spatial.symm]
      rw [o]
      apply four_abs <;> exact holder (mul_pos hD gp) (combined_bounds h _ _ _ _ _ _) _ _
    · have z (l : Ix m) : phaseMatrix (recover m) l (((j,d),t),e) = 0 := by
        have r := congrFun (congrFun (phase_symm (recover m)) l) (((j,d),t),e)
        rw [← r,Matrix.transpose_apply,phase_unused (recover m) j d e t q]
      rw [z,z,sub_zero,abs_zero]
      exact pos
  · rw [phase_unused (recover m) i a b c p,phase_unused (recover m) x a b c p,sub_zero,abs_zero]
    exact pos

theorem wilson_regular : WilsonRegular := by
  obtain ⟨D,hD,h⟩ := hess_moment
  have := green_pos
  exact ⟨4*(4*(D*greenCost)),by positivity,fun m _ =>
    ⟨recover m,section_recover m,phase_regular hD h m⟩⟩

#print axioms wilson_regular

end YMCS.Torus.ParityClover.Grid.Cube
end
