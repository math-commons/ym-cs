import SchurRecursion
/-!
# Real linearity of the normalized horizontal Fourier response
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells YMCS.FourierMinimum
variable {M : Shape} {β : ℝ} {C : Schur.Cov M}

theorem force_add (h : Axis → ℝ) (k a b : Axis → ℂ) (i : Axis) :
    force h k (a+b) i = force h k a i + force h k b i := by
  simp only [force,adjust,YMCS.FourierMinimum.moment,Pi.add_apply,mul_add,sum_add_distrib,add_div]
  ring

theorem force_smul (h : Axis → ℝ) (k a : Axis → ℂ) (r : ℝ) (i : Axis) :
    force h k (r • a) i = r • force h k a i := by
  have e : YMCS.FourierMinimum.moment h k (r • a) = r * YMCS.FourierMinimum.moment h k a := by
    rw [YMCS.FourierMinimum.moment,YMCS.FourierMinimum.moment,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply,Complex.real_smul]
    ring
  simp only [force,adjust,e,Pi.smul_apply,Complex.real_smul]
  ring

lemma angle_scale (r : ℝ) (A : Fields M) (i : Axis) :
    angle (r • A) i = r • angle A i := by
  funext x j
  simp [angle,Complex.real_smul]

theorem norm_scale (r : ℝ) (A : Angle M) :
    normalized β (r • A) = r • normalized β A := by
  funext p i
  have e : (∑ x, p (-x) * (r • A) x i) = r * (∑ x, p (-x) * A x i) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Pi.smul_apply,Pi.smul_apply,Complex.real_smul]
    ring
  rw [normalized, coeff, e, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, normalized, coeff]
  ring

def responseMap (β : ℝ) (C : Schur.Cov M) (i : Axis) : Fields M →ₗ[ℝ] Schur.Data M where
  toFun A := Schur.current C (normalized β (angle A i))
  map_add' A B := by
    rw [angle_add,Schur.add]
    funext p j
    by_cases h : p = 0
    · simp [Schur.current,h]
    simp only [Schur.current,h,if_false,Pi.add_apply,force_add]
  map_smul' r A := by
    rw [angle_scale,norm_scale]
    funext p j
    by_cases h : p = 0
    · simp [Schur.current,h]
    simp only [Schur.current,h,if_false,Pi.smul_apply,force_smul,RingHom.id_apply]

#print axioms force_add
#print axioms force_smul
#print axioms angle_scale
#print axioms norm_scale
#print axioms responseMap

end YMCS.Curvature.Block
