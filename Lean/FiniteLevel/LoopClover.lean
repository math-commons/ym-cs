import LoopLeaf
/-!
# An exact finite sum of Wilson loops for every clover stress component
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

lemma inverse_trace (a b : SU) :
    ((a⁻¹).val * (b⁻¹).val).trace = (a.val * b.val).trace := by
  change ((a⁻¹ * b⁻¹).val).trace = _
  rw [← _root_.mul_inv_rev,show ((b*a)⁻¹).val = (b*a).valᴴ from rfl,
    trace_conjTranspose,real_trace]
  exact trace_mul_comm _ _

def difference (C D : Contour N) (same : C.point = D.point) (U : Field N) : ℂ :=
  (C.chain D.reverse same).value U - (C.chain D same).value U

lemma sine_product (C D : Contour N) (same : C.point = D.point) (U : Field N) :
    (leafSine (C.hol U) * leafSine (D.hol U)).trace = -4 * difference C D same U := by
  simp only [difference,Contour.value,Contour.hol_chain,Contour.hol_reverse]
  have q := inverse_trace (C.hol U) (D.hol U)⁻¹
  rw [inv_inv] at q
  rw [leafSine,leafSine,sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub,q,inverse_trace]
  change _ = -4 * (((C.hol U).val * ((D.hol U)⁻¹).val).trace / 2 -
      ((C.hol U).val * (D.hol U).val).trace / 2)
  ring

def term (x : Site N) (i : Axis) (s t : Bool) := petal x (i+1) (i+2) s t

def combination (x : Site N) (p : Label) (U : Field N) : ℂ :=
  ∑ s : Bool, ∑ t : Bool, ∑ u : Bool, ∑ v : Bool,
    difference (term x p.val.1 s t) (term x p.val.2 u v) rfl U

theorem clover_eq (β : ℝ) (x : Site N) (p : Label) (U : Field N) :
    Y β U x p = (β : ℂ)/32 * combination x p U := by
  have h (i j : Axis) (s t u v : Bool) :
      (leafSine (leaf U x (i+1) (i+2) s t) * leafSine (leaf U x (j+1) (j+2) u v)).trace =
        -4 * difference (term x i s t) (term x j u v) rfl U := by
    simpa only [term,petal_hol] using sine_product (term x i s t) (term x j u v) rfl U
  simp only [Y,clover,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul]
  simp only [Matrix.mul_sum,trace_smul,smul_eq_mul,trace_sum,h]
  simp only [← Finset.mul_sum]
  change (β : ℂ)/2 * ((8*Complex.I)⁻¹ * ((8*Complex.I)⁻¹ * (-4 * combination x p U))) = _
  have scalar : (8 * Complex.I)⁻¹ * (8 * Complex.I)⁻¹ = -1/64 := by
    rw [← _root_.mul_inv_rev,show (8 * Complex.I) * (8 * Complex.I) = -64 by
      linear_combination 64 * Complex.I_mul_I]
    norm_num
  linear_combination -2 * (β : ℂ) * combination x p U * scalar

theorem centered_eq (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Label) (x : Site N) (U : Field N) :
    Q a β k m p x U = ((β : ℂ)/32 * combination x p U - center β k m p) / (a:ℂ)^3 := by
  rw [Q,clover_eq]

#print axioms inverse_trace
#print axioms sine_product
#print axioms clover_eq
#print axioms centered_eq

end YMCS.Torus.WilsonLoop
