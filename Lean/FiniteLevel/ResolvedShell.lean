import LevelPatchTogether
/-!
# The scalar coordinate of an SU(2) holonomy in radial Haar coordinates
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Resolved

open YMCS.Torus YMCS.Torus.Vacuum MeasureTheory Filter Real
open scoped Topology
variable {N : Shape}


open Matrix Colour
open scoped ENNReal

def scalar (g : SU) := g.val.trace.re / 2

lemma scalar_eq (g : SU) : scalar g = (Angular.coords g.val).1 := by
  change g.val.trace.re / 2 = (g.val 0 0).re
  rw [trace_fin_two,(quaternion g).1,Complex.add_re,Complex.conj_re]
  ring

lemma scalar_cont : Continuous scalar := by
  have h : scalar = fun g => 1-defect g := by funext g;unfold defect scalar;ring
  rw [h]
  exact continuous_const.sub defect_continuous

lemma unit (g : SU) : |scalar g| ≤ 1 := by
  rw [scalar_eq]
  exact Forest.scalar_part _

lemma sphere (g : SU) : scalar g ^ 2 + ‖(Angular.coords g.val).2‖^2 = 1 := by
  rw [scalar_eq]
  change (g.val 0 0).re^2 + ‖unpack g.val‖^2 = 1
  have x := congrArg Complex.re ((quaternion_det (quaternion g)).symm.trans
    (mem_specialUnitaryGroup_iff.mp g.property).2)
  rw [Complex.ofReal_re,Complex.one_re] at x
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs,unpack,WithLp.ofLp_toLp,color]
  norm_num [show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]
  simp only [Complex.normSq_apply] at x
  linarith only [x]

def equation (t : ℝ) (z : Angular.Four) :=
  z.1^2 * (1-t^2) = t^2 * ‖z.2‖^2

lemma fiber (t : ℝ) : Angular.strip {g | scalar g = t} ⊆ {z | equation t z} := by
  rintro _ ⟨⟨r,g⟩,⟨_,p⟩,rfl⟩
  change scalar g = t at p
  subst t
  change (r * (Angular.coords g.val).1)^2 * (1-scalar g^2) =
    scalar g^2 * ‖r • (Angular.coords g.val).2‖^2
  rw [← scalar_eq,show 1 - scalar g^2 = ‖(Angular.coords g.val).2‖^2 by linarith only [sphere g],
    norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

#print axioms scalar_eq
#print axioms scalar_cont
#print axioms unit
#print axioms sphere
#print axioms fiber

end YMCS.Resolved
