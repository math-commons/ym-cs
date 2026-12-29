import CapGap
/-!
# Uniform inverse and admissibility in every frame
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open WilsonFree.Layers
open Vacuum (defect)
variable {U : Field N} {ε : ℝ}

lemma Cap.rotate (h : Cap ε U) (g : Frames N) : Cap ε (Torus.rotate g U) := by
  refine ⟨h.1,fun x i j => ?_⟩
  have e : ‖(face (Torus.rotate g U) x i j).val - 1‖^2 = ‖(face U x i j).val - 1‖^2 := by
    rw [wilson_norm,wilson_norm,face_rotated]
    change 2 * defect (spinUp (g x) _) = 2 * defect _
    rw [spin_defect]
  exact le_trans (le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) (norm_nonneg _) e.le) (h.2 x i j)

theorem nonsingular (h : Cap ε U) (r : ε < 1/15) : (dirac U).det ≠ 0 := by
  intro e
  obtain ⟨v,n,z⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  have p := cap_gap h (WithLp.toLp 2 v)
  rw [act,toEuclideanCLM_toLp,z,WithLp.toLp_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at p
  have a : 0 < 1 - 15*ε := by linarith
  have b : 0 < ‖WithLp.toLp 2 v‖ :=
    norm_pos_iff.mpr (fun u => n (congrArg WithLp.ofLp u))
  exact (not_lt_of_ge p) (by positivity)

lemma cap_unit (h : Cap (1/30) U) : IsUnit (dirac U).det :=
  isUnit_iff_ne_zero.mpr (nonsingular h (by norm_num))

theorem inverse_norm (h : Cap (1/30) U) :
    ‖(dirac U)⁻¹‖ ≤ √2 := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  have a : act (dirac U) (act (dirac U)⁻¹ x) = x := by
    change (act (dirac U) * act (dirac U)⁻¹) x = x
    rw [act,act,← map_mul,Matrix.mul_nonsing_inv _ (cap_unit h),map_one]
    rfl
  have e := cap_gap h (act (dirac U)⁻¹ x)
  rw [a] at e
  apply le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  change ‖act (dirac U)⁻¹ x‖ ^ 2 ≤ _
  linarith

end LocalDet

#print axioms LocalDet.Cap.rotate
#print axioms LocalDet.nonsingular
#print axioms LocalDet.cap_unit
#print axioms LocalDet.inverse_norm

end FiveBox
end YMCS.Marked.FiniteLevel
