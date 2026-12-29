import StripFrame
set_option autoImplicit false
open Matrix Real Finset
open scoped ComplexOrder ComplexConjugate Classical
namespace YMCS.StripPrice
noncomputable section
namespace Cut
variable {I : Type} [Fintype I]

lemma rows_sq (M : Mat I) (i : I) :
    (M * Mᴴ) i i = ↑(∑ j, ‖M i j‖^2) := by
  simp [mul_apply, Complex.mul_conj, Complex.sq_norm]

lemma col_sq (M : Mat I) (i : I) :
    (Mᴴ * M) i i = ↑(∑ j, ‖M j i‖^2) := by
  simpa using rows_sq Mᴴ i

lemma projection (M : Mat I) (h : M * (Mᴴ * M) = M) (i : I) :
    ∑ j, ‖M i j‖^2 ≤ 1 := by
  let p := M * Mᴴ
  have d : p * pᴴ = p := by
    unfold p
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc M Mᴴ M,h]
  have b := rows_sq p i
  rw [d,show p i i = _ from rows_sq M i,Complex.ofReal_inj] at b
  have c : ‖p i i‖^2 ≤ ∑ j, ‖p i j‖^2 :=
    single_le_sum (f := fun j => ‖p i j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [← b, show p i i = _ from rows_sq M i,Complex.norm_real,Real.norm_eq_abs,sq_abs] at c
  nlinarith

lemma bessel (M : Mat I) (h : M * (Mᴴ * M) = M) :
    Bessel fun i j => ‖M i j‖ := by
  have a : Mᴴ * (Mᴴᴴ * Mᴴ) = Mᴴ := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose (show M * Mᴴ * M = M by rw [Matrix.mul_assoc,h])
  refine ⟨fun _ _ => norm_nonneg _,fun i E => ?_,fun j E => ?_⟩
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ E)
      (fun _ _ _ => sq_nonneg _)).trans (projection M h i)
  · refine (sum_le_sum_of_subset_of_nonneg (subset_univ E)
      (fun _ _ _ => sq_nonneg _)).trans ?_
    simpa using projection Mᴴ a j

end Cut
end
end YMCS.StripPrice
