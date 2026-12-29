import CloverResponseSigned
/-! The sole obstruction to Wilson replacement is a conditional covariance with the determinant. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}

def charge (S : Set (Site N)) (β : ℝ) (k : ℤ) (f : Field N → ℂ) (U : Field N) :=
  relax S β (fun V => determinant k V * f V) U -
    relax S β (determinant k) U * relax S β f U

lemma charge_eq (S : Set (Site N)) (β : ℝ) (k : ℤ) (f : Field N → ℂ) (U : Field N) :
    defect S β k f U = patch S (density β 0) U * charge S β k f U := by
  have h (V : Field N) : density β 0 V * determinant k V = density β k V := by
    rw [zero_density]
    rfl
  rw [charge,mul_sub,← mul_assoc (patch S (density β 0) U) (relax S β (determinant k) U)]
  simp only [relax,mul_div_cancel₀ _ (denominator S β U),← mul_assoc,h,defect]

lemma free_patch (q : Detached S (determinant k)) (β : ℝ) (f : Field N → ℂ) (U : Field N) :
    defect S β k f U = 0 := by
  have h (V : Field N) : density β k V = density β 0 V * determinant k V := by
    rw [zero_density]
    rfl
  have x : density (N:=N) β k = fun V => density β 0 V * determinant k V := funext h
  rw [defect,x]
  simp only [mul_right_comm (density β 0 _) (determinant k _),patch_mul q]
  rw [mul_right_comm _ (determinant k U),relax,mul_div_cancel₀ _ (denominator S β U),sub_self]

end YMCS.Marked.Replicas
end
