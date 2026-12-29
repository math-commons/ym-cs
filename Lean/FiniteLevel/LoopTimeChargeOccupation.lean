import LoopTimeChargeTilt
/-!
# Exterior powers add the charges of the occupied modes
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

variable [DecidableEq I]
open YMCS Sector

def energy (q : I → ℝ) (z : ℂ) : Mat I :=
  Matrix.diagonal fun i => Complex.exp (q i * z)

omit [Fintype I] in
lemma energy_zero (q : I → ℝ) : energy q 0 = 1 := by simp [energy]

omit [Fintype I] in
lemma energy_sector (q : I → ℝ) (z : ℂ) (k : ℕ) :
    Fock.lift k (energy q z) =
      energy (fun s : YMCS.Sector.State I k => ∑ i ∈ s.val, q i) z := by
  ext s t
  by_cases e : s = t
  · subst t
    rw [Fock.occupied,energy,submatrix_diagonal _ _ Subtype.val_injective,det_diagonal,
      energy,diagonal_apply_eq]
    simp only [Function.comp_apply,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
    exact Finset.prod_attach s.val (fun i => Complex.exp (q i * z))
  have ns : ¬s.val ⊆ t.val := by
    intro le
    exact e (Subtype.ext (eq_of_subset_of_card_le le (by rw [s.property,t.property])))
  obtain ⟨a,ha,hna⟩ := not_subset.mp ns
  obtain ⟨i,hi⟩ := (Sector.enumerate s).surjective ⟨a,ha⟩
  rw [energy,energy,diagonal_apply_ne _ e]
  apply det_eq_zero_of_row_eq_zero i
  intro j
  rw [submatrix_apply,diagonal_apply_ne]
  intro same
  have hei : pick s i = a := congrArg Subtype.val hi
  exact hna (by rw [← hei,same]; exact pick_mem t _)

end Charge

#print axioms Charge.energy_zero
#print axioms Charge.energy_sector

end YMCS.Torus.WilsonLoop.Time
