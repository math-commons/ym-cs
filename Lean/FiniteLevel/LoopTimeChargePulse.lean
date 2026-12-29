import LoopTimeChargeDiagonal
/-!
# A special-unitary one-colour twist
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

def tone (i : Color) : ℝ := if i = 0 then 1 else -1
def angle (t : ℝ) : ℂ := (t:ℂ) * Complex.I

omit [Fintype I] in
lemma energy_adj [DecidableEq I] (q : I → ℝ) (t : ℝ) :
    (energy q (angle t))ᴴ = energy (fun i => -q i) (angle t) := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [energy,angle,← Complex.exp_conj]
  · simp [energy,diagonal_apply_ne _ e,diagonal_apply_ne _ (Ne.symm e)]

lemma tone_det (t : ℝ) : (energy tone (angle t)).det = 1 := by
  rw [energy,det_diagonal,Fin.prod_univ_two,← Complex.exp_add]
  simp [tone]

lemma tone_unit (t : ℝ) : energy tone (angle t) ∈ specialUnitaryGroup Color ℂ := by
  refine mem_specialUnitaryGroup_iff.mpr ⟨⟨?_,?_⟩,tone_det t⟩
  · rw [star_eq_conjTranspose,energy_adj,energy,energy,diagonal_mul_diagonal]
    simp [← Complex.exp_add]
  · rw [star_eq_conjTranspose,energy_adj,energy,energy,diagonal_mul_diagonal]
    simp [← Complex.exp_add]

def pulse (t : ℝ) : SU := ⟨_,tone_unit t⟩

end Charge

#print axioms Charge.energy_adj
#print axioms Charge.tone_det
#print axioms Charge.tone_unit

end YMCS.Torus.WilsonLoop.Time
