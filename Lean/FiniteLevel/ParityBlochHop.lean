import ParityBlochFrame
/-!
# Transfer momentum on a directed edge

Both orientations carry the same normalized Fourier coefficient of
the real link field. The forward exponential uses the input momentum.
The reverse exponential uses minus the output momentum.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Bloch
open YMCS.Torus YMCS.Terminal.Band
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier hiding Color
variable {L : ℕ+}

lemma cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

lemma cis_neg (x : ℝ) : cis (-x) * cis x = 1 := by
  rw [← cis_add,neg_add_cancel]
  simp [cis]

lemma unit_mode (p : Grid L) (x : Point L) : bra p x * ket p x = 1 := by
  rw [same_site,← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one]

theorem bra_step (p : Grid L) (x : Point L) (i : Axis) :
    seam x i * bra p (Torus.step x i) = cis (-q p i) * bra p x := by
  apply mul_right_cancel₀ (show seam x i * ket p (Torus.step x i) ≠ 0 by
    rw [ket_step]
    exact mul_ne_zero (Complex.exp_ne_zero _) (by
      intro h
      have m := unit_mode p x
      rw [h,mul_zero] at m
      exact zero_ne_one m))
  rw [mul_mul_mul_comm,WilsonFree.sign_sq,unit_mode,ket_step,mul_mul_mul_comm (cis _),
    cis_neg,unit_mode]

variable (p r : Grid L)

def coeff (f : Point L → ℂ) := ∑ x, bra p x * weight L * f x * ket r x

lemma coeff_periodic (f : Point L → ℂ) :
    coeff p r f = weight L * ∑ x, charOf p (-x) * charOf r x * f x := by
  rw [coeff,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← same_site]
  ring

lemma coeff_unit :
    coeff p r (fun _ => 1) = if p = r then 1 else 0 := by
  let a : Color × Spin := (0,0)
  have h := congrArg (fun A : Kernel L => A (p,a) (r,a)) (orthonormal L)
  simpa only [Matrix.mul_apply,Fintype.sum_prod_type (α₁:=Point L),waves,modes,Matrix.of_apply,
    ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,Matrix.one_apply,Prod.mk.injEq,and_true,
    coeff,mul_one] using h

def edge (i : Axis) (f : Point L → ℂ) (x y : Point L) :=
  if Torus.step x i = y then seam x i * f x else 0

theorem edge_forward (i : Axis) (f : Point L → ℂ) :
    element p r (edge i f) = cis (q r i) * coeff p r f := by
  simp only [element,edge,mul_ite,ite_mul,mul_zero,zero_mul,sum_ite_eq,mem_univ,ite_true,
    coeff,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [show bra p x * weight L * (seam x i * f x) * ket r (Torus.step x i) =
        bra p x * weight L * f x * (seam x i * ket r (Torus.step x i)) by ring,
    ket_step]
  ring

theorem edge_back (i : Axis) (f : Point L → ℂ) :
    element p r (fun x y => edge i f y x) = cis (-q p i) * coeff p r f := by
  rw [element,sum_comm]
  simp only [edge,mul_ite,ite_mul,mul_zero,zero_mul,sum_ite_eq,mem_univ,ite_true,
    coeff,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [show bra p (Torus.step x i) * weight L * (seam x i * f x) * ket r x =
      (seam x i * bra p (Torus.step x i)) * weight L * f x * ket r x by ring,bra_step]
  ring

lemma element_add (f g : Point L → Point L → ℂ) :
    element p r (fun x y => f x y + g x y) = element p r f + element p r g := by
  simp only [element,mul_add,add_mul,sum_add_distrib]

lemma element_neg (f : Point L → Point L → ℂ) :
    element p r (fun x y => -f x y) = -element p r f := by
  simp only [element,mul_neg,neg_mul,sum_neg_distrib]

lemma element_scale (z : ℂ) (f : Point L → Point L → ℂ) :
    element p r (fun x y => z * f x y) = z * element p r f := by
  simp only [element,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma element_sum (f : Axis → Point L → Point L → ℂ) :
    element p r (fun x y => ∑ i, f i x y) = ∑ i, element p r (f i) := by
  simp only [element,mul_sum,sum_mul]
  rw [sum_comm (f:=fun i x => ∑ y, bra p x * weight L * f i x y * ket r y)]
  exact sum_congr rfl fun _ _ => sum_comm

#print axioms bra_step
#print axioms coeff_periodic
#print axioms coeff_unit
#print axioms edge_forward
#print axioms edge_back
end YMCS.Curvature.Block.Wilson.Bloch
end
