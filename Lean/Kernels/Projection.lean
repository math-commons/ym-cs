import YM.Next.FREE_KERNELS.Traffic

/- Weighted row compression for the descent, independent of the
   choice of torus. No identification of lattice maps is assumed implicitly. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace FaceProjection

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
/-- X enumerates lifts of one fine spatial face. Y is the set of all
coarse four-dimensional faces. J embeds the spatial coarse faces Z. -/
def compress (p : X → ℝ) (R : X → Y → ℝ) (J : Y → Z → ℝ) (z : Z) : ℝ :=
  ∑ x, p x * ∑ y, R x y * J y z

theorem evaluate (p : X → ℝ) (R : X → Y → ℝ) (J : Y → Z → ℝ) (u : Z → ℝ) :
    ∑ z, compress p R J z * u z =
      ∑ x, p x * ∑ y, R x y * ∑ z, J y z * u z := by
  simp only [compress, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

private theorem combine {I A : Type*} [Fintype I] [Fintype A]
    (c : I → ℝ) (v : I → A → ℝ) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (b : I → ℝ) (h : ∀ i, ∑ a, w a * ‖v i a‖ ≤ b i) :
    ∑ a, w a * ‖∑ i, c i * v i a‖ ≤ ∑ i, b i * ‖c i‖ := by
  calc
    _ ≤ ∑ a, ∑ i, w a * ‖c i * v i a‖ := by
      apply sum_le_sum; intro a _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw a)
    _ = ∑ i, (∑ a, w a * ‖v i a‖) * ‖c i‖ := by
      rw [sum_comm]
      apply sum_congr rfl; intro i _
      rw [sum_mul]
      apply sum_congr rfl; intro a _
      rw [norm_mul]; ring
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

/-- No multiplicity loss in the weighted row sum. For a spatial face
the left hand side of embed is one weight. For a mixed face it is zero. -/
theorem price (p : X → ℝ) (R : X → Y → ℝ) (J : Y → Z → ℝ)
    (w : Z → ℝ) (W : X → Y → ℝ) (D : ℝ) (hw : ∀ z, 0 ≤ w z)
    (hp : ∀ x, 0 ≤ p x) (mass : ∑ x, p x = 1)
    (embed : ∀ x y, ∑ z, w z * ‖J y z‖ ≤ W x y)
    (old : ∀ x, ∑ y, W x y * ‖R x y‖ ≤ D) :
    ∑ z, w z * ‖compress p R J z‖ ≤ D := by
  have each (x : X) := (combine (R x) J w hw (W x) (embed x)).trans (old x)
  refine (combine p (fun x z => ∑ y, R x y * J y z) w hw (fun _ => D) each).trans ?_
  simp only [Real.norm_of_nonneg (hp _), ← mul_sum, mass, mul_one, le_refl]

end FaceProjection
