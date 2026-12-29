import ForceEnvelope
/-!
# A norm bound for products of locally normalized tests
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {β A B c D : ℝ} {k : ℤ} {f g u v : Field N → ℂ}
open Vacuum.Forest

structure Budget (f : Field N → ℂ) (A : ℝ) : Prop where
  pos : 0 < A
  ok : Factor (fun U => f U / (A:ℂ))

lemma Budget.mul (h : Budget f A) (y : Budget g B) :
    Budget (fun U => f U * g U) (A*B) := by
  refine ⟨mul_pos h.pos y.pos,?_⟩
  simpa only [Complex.ofReal_mul,div_mul_div_comm] using h.ok.mul y.ok

lemma Budget.cont (h : Budget f A) : Continuous f := by
  have a : f = fun U => f U / (A:ℂ) * (A:ℂ) := by
    funext U
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.pos.ne')]
  rw [a]
  exact h.ok.cont.mul continuous_const

lemma Budget.localize (i : Place N) (p : 0 < A) (y : Continuous f)
    (d : ∀ U V, Facet.agree i U V → f U = f V)
    (a : ∀ U, ‖f U‖ ≤ A * Real.exp (β/2*mark true i U)) :
    Budget (fun U => f U * damp (β/2) i U) A := by
  have h : Continuous (damp (β/2) i) :=
    Complex.continuous_ofReal.comp ((continuous_const.mul (mark_cont true i)).neg.rexp)
  refine ⟨p,Factor.basic i ((y.mul h).div_const _) (fun U => ?_) (fun U V w => ?_)⟩
  · rw [norm_div,norm_mul,damp,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos p,abs_of_pos (Real.exp_pos _),div_le_one p,
      Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    exact a U
  · rw [d U V w,damp,damp,Facet.agree_mark w]

#print axioms Budget.mul
#print axioms Budget.cont
#print axioms Budget.localize

end Pulse
end YMCS.Torus.WilsonLoop.Time
