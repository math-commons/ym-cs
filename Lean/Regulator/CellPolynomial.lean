import TorusRegulator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
set_option autoImplicit false
open MeasureTheory Filter Finset Matrix Real
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Forest.Coupling
noncomputable section
variable {M N D H : Shape} {B : ℝ} {k : ℤ} {m n : ℕ}

/-- Isotropic positive-definite polynomial approximants. The
normalization is per face, including the constant term. -/
def shiftCost (U : SU) := 1 + U.val.trace.re / 2
def plaquette (B : ℝ) (n : ℕ) (U : SU) :=
  exp (-(2*B)) * (1+B*shiftCost U/n)^n

lemma shift_bounds (U : SU) : 0 ≤ shiftCost U ∧ shiftCost U ≤ 2 := by
  have h (i : Color) : |(U.val i i).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (entry_le U.property i i)
  have a := abs_le.mp (h 0)
  have b := abs_le.mp (h 1)
  simp only [shiftCost,Matrix.trace,diag_apply,Fin.sum_univ_two,Complex.add_re]
  constructor <;> linarith

lemma plaquette_pos (p : 0 ≤ B) (n : ℕ) (U : SU) : 0 < plaquette B n U := by
  have q := (shift_bounds U).1
  unfold plaquette; positivity

lemma plaquette_bound (p : 0 ≤ B) (n : ℕ) (U : SU) : plaquette B n U ≤ 1 := by
  have q := (shift_bounds U).1
  unfold plaquette
  have h := pow_le_pow_left₀ (show 0 ≤ 1+B*shiftCost U/n by positivity)
    (show 1+B*shiftCost U/n ≤ exp (B*shiftCost U/n) by rw [add_comm]; exact add_one_le_exp _) n
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_one_iff]
  by_cases e : n = 0
  · simp [e,p]
  rw [mul_div_cancel₀ _ (by exact_mod_cast e)]
  nlinarith [(shift_bounds U).2]

lemma plaquette_limit (B : ℝ) (U : SU) :
    Tendsto (fun n => plaquette B n U) atTop (𝓝 (exp (-(B*(1-U.val.trace.re/2))))) := by
  have z := (Real.tendsto_one_add_div_pow_exp (B * shiftCost U)).const_mul (exp (-(2*B)))
  rw [← exp_add,shiftCost,show -(2*B)+B*(1+U.val.trace.re/2) = -(B*(1-U.val.trace.re/2)) by ring] at z
  exact z

end
end YMCS.Torus.Vacuum.Forest.Coupling
