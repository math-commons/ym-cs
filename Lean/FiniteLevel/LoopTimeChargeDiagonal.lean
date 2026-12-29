import LoopTimeChargeOccupation
/-!
# Exponential diagonal bounds with multiplicity-independent cost
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable [DecidableEq I] [DecidableEq J]

omit [Fintype I] in
lemma energy_pos (q : I → ℝ) (t : ℝ) : (energy q t).PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ Complex.exp (q i * (t:ℂ))
  rw [← Complex.ofReal_mul,← Complex.ofReal_exp]
  exact Complex.zero_le_real.mpr (Real.exp_pos _).le

omit [Fintype I] in
lemma energy_ge {q : I → ℝ} {D : ℝ} (p : ∀ i, -D ≤ q i) {t : ℝ} (v : 0 ≤ t) :
    (energy q t - (Real.exp (-D*t):ℂ) • (1:Mat I)).PosSemidef := by
  rw [energy,← diagonal_one,← diagonal_smul,diagonal_sub]
  apply PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ Complex.exp (q i * (t:ℂ)) - (Real.exp (-D*t):ℂ) • (1:ℂ)
  rw [smul_eq_mul,mul_one,← Complex.ofReal_mul,← Complex.ofReal_exp,← Complex.ofReal_sub]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (p i) v)))

omit [Fintype I] [Fintype J] in
lemma repeat_energy (q : J → ℝ) (z : ℂ) :
    repeatMat I (energy q z) = energy (fun i : I × J => q i.2) z := by
  ext ⟨i,j⟩ ⟨s,t⟩
  simp [repeatMat,energy,diagonal_apply,ite_and]

end Charge

#print axioms Charge.energy_pos
#print axioms Charge.energy_ge
#print axioms Charge.repeat_energy

end YMCS.Torus.WilsonLoop.Time
