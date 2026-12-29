import DualGauge
/-!
# The four inverse-adjoint trials in a common determinant inequality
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

lemma reverse_compare (a : Cap (1/30) U) {g : Site N → Frames N} (h : ∀ x, g x x = 1) :
    reverseRatio U ≤ exp (∑ j : State N, loss (output (Torus.rotate (g j.1) U)) j) := by
  have v := relative (response U * counter g)
  rw [counter_ratio a h] at v
  refine v.trans (Real.exp_le_exp.mpr (sum_le_sum ?_))
  intro j _
  rw [loss,output_weight]
  exact le_rfl

lemma reverse_spin (a : Cap (1/30) U) {g : Site N → Frames N}
    (h : ∀ x, g x x = 1) (p : Fin 4) :
    reverseRatio U ≤ exp (∑ j : State N, loss (output (rotated (Torus.rotate (g j.1) U) p)) j) := by
  have c : Cap (1/30) (pulse (palette p) U) := a.rotate _
  have v := reverse_compare c (g:=fun x y => palette p * g x y * (palette p)⁻¹)
    (by intro x; simp [h])
  simp_rw [pulse_swap] at v
  unfold reverseRatio at *
  rwa [show (dirac (pulse (palette p) U)).det = (dirac U).det from gauge_det _ _] at v

theorem inverse_compare (a : Cap (1/30) U) {g : Site N → Frames N}
    (h : ∀ x, g x x = 1) :
    (reverseRatio U)^4 ≤ exp (∑ j : State N, ∑ p,
      loss (output (rotated (Torus.rotate (g j.1) U) p)) j) := by
  have e := prod_le_prod (s:=univ) (fun (_ : Fin 4) _ =>
    (show 0 ≤ reverseRatio U by unfold reverseRatio; positivity)) (fun p _ => reverse_spin a h p)
  rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_sum,sum_comm] at e
  exact e

end LocalDet

#print axioms LocalDet.reverse_compare
#print axioms LocalDet.reverse_spin
#print axioms LocalDet.inverse_compare

end FiveBox
end YMCS.Marked.FiniteLevel
