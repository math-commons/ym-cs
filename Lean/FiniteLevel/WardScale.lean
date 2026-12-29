import WardSquare
/-!
# Closing a scale inequality by a finite weighted maximum
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature

variable {ι : Type*} {S : Finset ι} {C B : ℝ} {E w : ι → ℝ}

lemma sqrt_absorb (z : 0 ≤ B) (q : B ≤ C * (1 + Real.sqrt B)) :
    B ≤ C^2 + 2*C := by
  nlinarith only [q, Real.sq_sqrt z, sq_nonneg (C - Real.sqrt B)]

theorem max_weighted (c : 0 ≤ C) (v : ∀ i ∈ S, 0 < w i)
    (a : ∀ i ∈ S, 0 ≤ E i)
    (step : ∀ i ∈ S, E i ≤ C * w i ∨
      ∃ j ∈ S, E i ≤ C * (1 + Real.sqrt (E j / w j)) * w i) :
    ∀ i ∈ S, E i ≤ (C^2 + 2*C) * w i := by
  intro i hi
  obtain ⟨p,hp,q⟩ := S.exists_max_image (fun t => E t / w t) ⟨i,hi⟩
  rw [← div_le_iff₀ (v i hi)]
  refine (q i hi).trans (sqrt_absorb (div_nonneg (a p hp) (v p hp).le) ?_)
  rcases step p hp with k | ⟨j,hj,k⟩
  · exact ((div_le_iff₀ (v p hp)).mpr k).trans
      (by nlinarith [Real.sqrt_nonneg (E p / w p)])
  · exact ((div_le_iff₀ (v p hp)).mpr k).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (Real.sqrt_le_sqrt (q j hj)) _) c)

theorem scale_bound {D : ℝ} (c : 0 ≤ C) (d : 1 ≤ D)
    (v : ∀ i ∈ S, 0 < w i) (a : ∀ i ∈ S, 0 ≤ E i)
    (step : ∀ i ∈ S, E i ≤ C * w i ∨
      ∃ j ∈ S, w j ≤ D^2 * w i ∧
         E i ≤ C * (w i + Real.sqrt (w i * E j))) :
    ∀ i ∈ S, E i ≤ ((C*D)^2 + 2*(C*D)) * w i := by
  have d₀ : 0 ≤ D := zero_le_one.trans d
  refine max_weighted (mul_nonneg c d₀) v a ?_
  intro i hi
  have vi := v i hi
  rcases step i hi with h | ⟨j,hj,t,h⟩
  · exact Or.inl (h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right c d) vi.le))
  right
  refine ⟨j,hj,h.trans ?_⟩
  have vj := v j hj
  have aj := a j hj
  have b : w i * E j ≤ (D*w i)^2 * (E j / w j) := by
    rw [← mul_div_assoc, le_div_iff₀ vj]
    convert mul_le_mul_of_nonneg_left t (mul_nonneg vi.le aj) using 1
    ring
  have s : Real.sqrt (w i * E j) ≤ D*w i * Real.sqrt (E j / w j) := by
    simpa only [Real.sqrt_mul (sq_nonneg (D*w i)), Real.sqrt_sq (mul_nonneg d₀ vi.le)]
      using Real.sqrt_le_sqrt b
  calc
    _ ≤ C * (D*w i + D*w i * Real.sqrt (E j / w j)) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left vi.le d) s) c
    _ = _ := by ring

#print axioms sqrt_absorb
#print axioms max_weighted
#print axioms scale_bound

end YMCS.Curvature
