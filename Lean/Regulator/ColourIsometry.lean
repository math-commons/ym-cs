import AdjointColour

open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum.Colour
open Prediction
noncomputable section

lemma back (g : SU) (x : Triple) : turn g⁻¹ (turn g x) = x := by
  apply faithful
  rw [represent,represent,inv_inv,← mul_assoc,← mul_assoc,inv_mul,one_mul,
    mul_assoc,inv_mul,mul_one]

lemma turn_norm (g : SU) (x : Triple) : ‖turn g x‖ = ‖x‖ := by
  have z := measure (turn g x)
  rw [represent,det_mul,det_mul,(mem_specialUnitaryGroup_iff.mp g.property).2,
    (mem_specialUnitaryGroup_iff.mp (g⁻¹).property).2,one_mul,mul_one,measure] at z
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective z.symm)

lemma plus (x y : Triple) : lie (x+y) = lie x + lie y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lie,algebra] <;> ring

lemma times (s : ℝ) (x : Triple) : lie (s • x) = s • lie x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lie,algebra,Complex.real_smul] <;> ring

def adjoint (g : SU) : Triple ≃ₗᵢ[ℝ] Triple where
  toFun := turn g
  invFun := turn g⁻¹
  left_inv := back g
  right_inv := fun x => by simpa using back g⁻¹ x
  map_add' x y := faithful (by rw [represent,plus,plus,represent,represent,mul_add,add_mul])
  map_smul' r x := faithful (by
    change lie (turn g (r • x)) = lie (r • turn g x)
    rw [represent,times,times,represent,Matrix.mul_smul,Matrix.smul_mul])
  norm_map' := turn_norm g

open NormedSpace
open scoped Matrix.Norms.Operator

def move (x : Triple) : SU := ⟨exp (lie x), MeanSeries.compact _⟩

lemma intertwine (g : SU) (x : Triple) : g * move x = move (adjoint g x) * g := by
  have h : SemiconjBy g.val (lie x) (lie (turn g x)) := by
    show g.val * lie x = lie (turn g x) * g.val
    rw [represent,mul_assoc,inv_mul,mul_one]
  exact Subtype.ext h.exp_right

end
end YMCS.Torus.Vacuum.Colour
