import LoopTimeChargeTwoRotations
/-!
# Exact character recurrence from two Haar identities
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

lemma relation_mean (m : ℕ) (U : SU) :
    (∫ g, relation m (conjugate g U) ∂haar) = 0 := by
  have a := (variation_cont 1 m).comp (orbit_cont U)
  have b := (variation_cont Complex.I m).comp (orbit_cont U)
  have A : Continuous (fun g => variation 1 m (conjugate g U)) := a
  have B : Continuous (fun g => Complex.I * variation Complex.I m (conjugate g U)) :=
    continuous_const.mul b
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [← integral_const_mul]
  simp_rw [← two_rotations]
  rw [integral_sub (A.integrable_of_hasCompactSupport (.of_compactSpace _))
    (B.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_const_mul,identity (q:=1) (by simp),identity (q:=Complex.I) (by simp)]
  ring

lemma recurrence (m : ℕ) (U : SU) :
    ((m:ℂ)+2) * character (m+1) U =
      ((m:ℂ)+1) * U.val.trace * character m U - m * character (m-1) U := by
  have h := relation_mean m U
  have z (g : SU) : (conjugate g U).val.trace = U.val.trace := conjugated_trace _ _
  have a (j : ℕ) (s : ℂ) : Integrable (fun g => s * monomial j (conjugate g U)) haar :=
    (continuous_const.mul ((monomial_cont j).comp (orbit_cont U))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [relation,z] at h
  have y : Integrable (fun g => ((m:ℂ)+1)*U.val.trace*monomial m (conjugate g U) -
      m*monomial (m-1) (conjugate g U)) haar :=
    (a m (((m:ℂ)+1)*U.val.trace)).sub (a (m-1) m)
  rw [integral_sub y (a _ _),integral_sub (a _ _) (a _ _),
    integral_const_mul,integral_const_mul,integral_const_mul,sub_eq_zero] at h
  exact h.symm

end Charge

#print axioms Charge.relation_mean
#print axioms Charge.recurrence

end YMCS.Torus.WilsonLoop.Time
