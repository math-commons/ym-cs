import JetLocalPolar
/-!
# Uniform fourth-order Taylor error in the perturbation amplitude
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type} (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (v : α → ℂ) (X : ι → Colour.Triple)

def linearCoords := ∀ a j (r : ℝ) x, V.coord a j (r • x) = r * V.coord a j x

variable {S : Finset ι} (h : pulse S X) (u : linearCoords V) {r : ℝ} (hr : |r| ≤ 1)

include h hr in
lemma small_pulse : pulse S (r • X) := by
  constructor
  · intro i
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_one₀ hr (norm_nonneg _) (h.1 i)
  intro i hi
  simp [h.2 i hi]

include h hr u
lemma rescale (a : α) :
    letter V P v (r • X) a = (r:ℂ)^V.d a * letter V P v X a := by
  simp only [letter,Input.term,clip_eq P _ (small_pulse X h hr),clip_eq P X h]
  unfold linearCoords at u
  simp only [Pi.smul_apply,u,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

def second (a : α) := if V.p a = 2 ∧ V.d a = 2 then letter V P v X a else 0

theorem point_error (a : α) :
    ‖letter V P v (r • X) a + letter V P v ((-r) • X) a -
      (2*(r:ℂ)^2) * second V P v X a‖ ≤ 2 * |r|^4 * ‖letter V P v X a‖ := by
  rw [rescale V P v X h u hr,rescale V P v X h u (by simpa using hr : |-r| ≤ 1),
    Complex.ofReal_neg,second]
  have q := V.pos a
  have g := V.extra a
  by_cases b : V.d a < 4
  · have e : V.d a = 1 ∨ V.d a = 2 ∨ V.d a = 3 := by omega
    have t : (V.p a = 2 ∧ V.d a = 2) ↔ V.d a = 2 := by omega
    simp only [t]
    have z : 0 ≤ 2 * |r|^4 * ‖letter V P v X a‖ := by positivity
    refine le_trans (le_of_eq ?_) z
    rw [norm_eq_zero]
    rcases e with e|e|e <;> norm_num [e] <;> ring
  rw [if_neg (by omega),mul_zero,sub_zero]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    ← two_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (abs_nonneg _) hr (not_lt.mp b)) (by norm_num)) (norm_nonneg _)

#print axioms point_error
end YMCS.Curvature.Jet.Sparse
end
