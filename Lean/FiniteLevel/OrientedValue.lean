import OrientedSpin
/-!
# Proper lattice changes preserve the complex unpaired integral
The proof uses one invertible spin transform. No absolute value or
complex conjugate enters the equality of partition functions.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Lattice
open Matrix MeasureTheory Torus.Vacuum.Forest.Coupling Torus.Bridge
open scoped ComplexConjugate
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
variable {d : Steps S} {D : Steps T} {p : Rigid.Order} {v : Axis → Bool}

open Rigid (Two)

structure Proper (p : Rigid.Order) (v : Axis → Bool) : Prop where
  one : ∀ i j, v i = true → v j = true → i = j
  spin : ∃ A B : Two, A * B = 1 ∧ ∀ i, A * gamma i = Rigid.change (v i) (gamma (p i)) * A

namespace Change
variable (a : Change d D p v)

omit [Fintype T] in
theorem spin_map {A : Two} (h : ∀ i, A * gamma i = Rigid.change (v i) (gamma (p i)) * A)
    (U : Links T) :
    lift S A * dirac d 1 (a.field U) =
      (dirac D 1 U).submatrix a.states a.states * lift S A := by
  ext ⟨x,c,s⟩ ⟨y,b,t⟩
  let u : Point S := (x,c)
  let r : Point S := (y,b)
  have z := congrArg (fun X : Two => X s t) (a.intertwines h U u r)
  change (lift S A * dirac d 1 (a.field U)) (state u s) (state r t) =
    ((dirac D 1 U).submatrix a.states a.states * lift S A) (state u s) (state r t)
  rw [lift_left _ _ u r s t,lift_right _ _ u r s t]
  simp only [mul_apply,fiber_entry] at z
  exact z

theorem determinant (h : Proper p v) (U : Links T) :
    (dirac d 1 (a.field U)).det = (dirac D 1 U).det := by
  obtain ⟨A,B,j,o⟩ := h.spin
  have r : lift S A * lift S B = 1 := by rw [lift_mul,j,lift_one]
  have u := congrArg Matrix.det r
  rw [det_mul,det_one] at u
  have z := congrArg Matrix.det (a.spin_map o U)
  rw [det_mul,det_mul,det_submatrix_equiv_self,mul_comm (dirac D 1 U).det] at z
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one u) z

include a in
theorem preserves (h : Proper p v) (β : ℝ) (j r : ℕ) :
    partition d β j r = partition D β j r := by
  rw [partition,partition,reading,reading,← Momentum.rearranged a.haar (weight_int d 1 β j r)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [weight,a.gauge_eq h.one,a.determinant h]

end Change
end Lattice

#print axioms Lattice.Change.spin_map
#print axioms Lattice.Change.determinant
#print axioms Lattice.Change.preserves

end FiveBox
end YMCS.Marked.FiniteLevel
