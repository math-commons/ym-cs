import LoopTimeChargePowers
/-!
# A unitary increment measured by the fundamental winding deficit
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
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

variable {R : E →L[ℂ] E}

lemma increment (h : R ∈ unitary (E →L[ℂ] E)) (x : E) (n : ℕ) :
    ‖(R^n) x - x‖ ≤ n * ‖R x - x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ ((R^n) x) _)
    have q := power_norm h (R x - x) n
    rw [map_sub] at q
    exact le_trans (add_le_add q.le ih) (add_comm _ _).le

lemma first_change {i : ℕ} (b : R + star R = A.M i + A.M i)
    (h : R ∈ unitary (E →L[ℂ] E)) (x : E) :
    ‖(R^2) x - x‖^2 = 4 * (‖x‖^2 - ‖A.M i x‖^2) := by
  have q : (R^2) x + x = R (A.M i x + A.M i x) := by
    have d := DFunLike.congr_fun b x
    rw [_root_.add_apply,_root_.add_apply] at d
    rw [← d,map_add,pow_two,← mul_apply_eq_comp R (star R),h.2]
    rfl
  have r := parallelogram_law_with_norm ℂ ((R^2) x) x
  have y : ‖R (A.M i x + A.M i x)‖ = ‖A.M i x + A.M i x‖ := by
    simpa using power_norm h (A.M i x + A.M i x) 1
  rw [q,y,← two_smul ℂ,norm_smul,show ‖(2:ℂ)‖ = 2 by simp,power_norm h] at r
  linarith

end Charge

#print axioms Charge.increment
#print axioms Charge.first_change

end YMCS.Torus.WilsonLoop.Time
