import CellChange
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Rigid
open WilsonFree
variable {N M : Shape}

lemma spin_left (D : Kernel N) (S : Two) (x y : Point N) (s t : Spin) :
    (spin N S * D) (state x s) (state y t) =
      ∑ k, S s k * D (state x k) (state y t) := by
  simp [spin,state,mul_apply,Fintype.sum_prod_type,ite_and,ite_mul]

lemma spin_right (D : Kernel N) (S : Two) (x y : Point N) (s t : Spin) :
    (D * spin N S) (state x s) (state y t) =
      ∑ k, D (state x s) (state y k) * S k t := by
  simp [spin,state,mul_apply,Fintype.sum_prod_type,ite_and,mul_ite]

lemma spin_map {p : Order} {S : Two} {b : Bool}
    (e : ∀ i, S * gamma i = change b (gamma (p i)) * S) (U : Field N) :
    spin (N ∘ p) S * dirac (axisMap p U) =
      (partner b U).submatrix (sites p N) (sites p N) * spin (N ∘ p) S := by
  ext ⟨x,c,s⟩ ⟨y,d,t⟩
  let u : Point (N ∘ p) := (x,c)
  let v : Point (N ∘ p) := (y,d)
  have h := congrArg (fun A : Two => A s t) (intertwines e U u v)
  change (spin (N ∘ p) S * dirac (axisMap p U)) (state u s) (state v t) =
    ((partner b U).submatrix (sites p N) (sites p N) * spin (N ∘ p) S) (state u s) (state v t)
  rw [spin_left _ _ u v s t,spin_right _ _ u v s t]
  simp only [mul_apply, fiber_entry, partner_entry b U] at h
  exact h

theorem partner_order (p : Order) :
    ∃ b, ∀ U : Field N, (dirac (axisMap p U)).det = (partner b U).det := by
  obtain ⟨S,R,b,q,w⟩ := cover p
  refine ⟨b,fun U => ?_⟩
  have r : spin (N ∘ p) S * spin (N ∘ p) R = 1 := by rw [spin_mul,q,spin_one]
  have u := congrArg Matrix.det r
  rw [det_mul,det_one] at u
  have y := congrArg Matrix.det (spin_map w U)
  rw [det_mul,det_mul,det_submatrix_equiv_self,mul_comm (partner b U).det] at y
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one u) y

theorem det_order (p : Order) (U : Field N) :
    ‖(dirac (axisMap p U)).det‖ = ‖(dirac U).det‖ := by
  obtain ⟨b,t⟩ := partner_order (N := N) p
  rw [t]
  cases b <;> simp [partner]

end Rigid

end
end YMCS.Torus
