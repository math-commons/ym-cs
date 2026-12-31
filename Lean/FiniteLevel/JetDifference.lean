import JetDeletePair
/-!
# The quadratic change of a mark

Dividing all the removed letters by the error allowance leaves a
function on the same weighted disk. The statement includes zero
allowance and uses the original Gaussian.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open Torus Torus.Vacuum Torus.Vacuum.Slice
open LocalRoot RootError
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (s : Spare P) (row : Row V (twice P s))

variable {n : ℕ} (tag : α → Option (Fin n)) {v w : α → ℂ}
  {D : α → ℝ} {ρ η : ℝ} (h : Change v w D ρ η)

def variation (v w : α → ℂ) (η : ℝ) (a : α) := (v a - w a) / (η:ℂ)

include h
omit [Countable α]
lemma variation_price (a : α) :
    ‖variation v w η a‖ * Real.exp (ρ * D a) ≤ 1 := by
  by_cases e : v a = w a
  · simp [variation,e]
  by_cases y : η = 0
  · simp [variation,y]
  obtain ⟨z,t⟩ := h.drop a e
  rw [variation,z,sub_zero,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.nn,
    div_mul_eq_mul_div,div_le_iff₀ (lt_of_le_of_ne h.nn (Ne.symm y)),one_mul]
  exact t

lemma split_letter (a : α) :
    v a = w a + (η:ℂ) * variation v w η a := by
  by_cases y : η = 0
  · by_cases e : v a = w a
    · simp [y,e]
    obtain ⟨z,t⟩ := h.drop a e
    rw [y] at t
    have n := nonpos_of_mul_nonpos_left t (Real.exp_pos _)
    exact False.elim (e ((norm_le_zero_iff.mp n).trans z.symm))
  rw [variation,mul_div_cancel₀ _ (by exact_mod_cast y : (η:ℂ) ≠ 0)]
  abel

omit [LinearOrder ι] [Fintype ι] in
lemma quiet_variation (q : Response.Quiet V tag v) : Response.Quiet V tag (variation v w η) := by
  intro a m d
  rcases q a m d with t|t
  · left
    by_cases e : v a = w a
    · simp [variation,e]
    simp [variation,t,(h.drop a e).1]
  exact Or.inr t

omit [LinearOrder ι] [Fintype ι] in
lemma quiet_projection (q : Response.Quiet V tag v) : Response.Quiet V tag w := by
  intro a m d
  by_cases e : v a = w a
  · rw [← e]
    exact q a m d
  exact Or.inl (h.drop a e).1

variable (nn : ∀ a, 0 ≤ D a) (hr : 0 ≤ ρ)
include nn hr

lemma variation_disk (a : α) : ‖variation v w η a‖ ≤ 1 :=
  (le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp (mul_nonneg hr (nn a)))).trans (variation_price h a)

include row in
theorem split_field (i : Fin n) (X : ι → Colour.Triple) :
    quadField V P tag v s i X = quadField V P tag w s i X +
      (η:ℂ) * quadField V P tag (variation v w η) s i X := by
  obtain ⟨hv,hw⟩ := RootError.disk h hr nn
  have sums (z) (d : ∀ a, ‖z a‖ ≤ 1) :=
    TagMoment.sums V (twice P s) tag (quad V tag z) row (quad_bound V tag z d) (some i) X
  apply (sums v hv).unique
  refine ((sums w hw).add ((sums _ (variation_disk h nn hr)).mul_left (η:ℂ))).congr_fun ?_
  intro a
  simp only [item,quad]
  split_ifs <;> first | simp | rw [split_letter h a,add_mul,mul_assoc]

#print axioms split_field
end YMCS.Curvature.Jet
end
