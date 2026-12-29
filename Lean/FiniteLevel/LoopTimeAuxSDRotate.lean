import LoopTimeAuxSDBounds
/-!
# Intertwining of adjugates and individual directional hops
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

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

open Torus.Rigid WilsonFree

lemma adj_commute (S R B C : Mat I) (u : S * R = 1) (h : S * B = C * S) :
    S * B.adjugate = C.adjugate * S := by
  have d : S.det ≠ 0 := left_ne_zero_of_mul_eq_one
    (show S.det * R.det = 1 by rw [← det_mul,u,det_one])
  have w := congrArg Matrix.adjugate h
  rw [adjugate_mul_distrib,adjugate_mul_distrib] at w
  have y := congrArg (fun U => S * U * S) w
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ S.adjugate,adjugate_mul,Matrix.mul_smul,
    Matrix.mul_one,← Matrix.mul_assoc,mul_adjugate,Matrix.smul_mul,Matrix.one_mul,
    Matrix.smul_mul] at y
  ext i j
  exact mul_left_cancel₀ d (congrArg (fun A : Mat I => A i j) y)

lemma kick_entry (U : Field N) (i : Axis) (x y : Rigid.Point N) (s t : Torus.Spin) :
    kick false i (jump U i x y) (conj (jump U i y x)) s t =
      stepOp i U (state x s) (state y t) := by
  simp only [stepOp,of_apply,state,Torus.hop,kick,Rigid.change,Bool.false_eq_true,if_false,
    Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,jump,Complex.star_def,Matrix.sub_apply]
  ring

lemma move_step {S : Rigid.Two}
    (e : ∀ i, S * gamma i = Rigid.change false (gamma (cycle i)) * S)
    (i : Axis) (U : Field N) :
    WilsonFree.spin (N ∘ cycle) S * stepOp i (axisMap cycle U) =
      (stepOp (cycle i) U).submatrix (sites cycle N) (sites cycle N) *
        WilsonFree.spin (N ∘ cycle) S := by
  ext ⟨x,c,s⟩ ⟨y,d,t⟩
  let u : Rigid.Point (N ∘ cycle) := (x,c)
  let v : Rigid.Point (N ∘ cycle) := (y,d)
  have q : S * kick false i (jump (axisMap cycle U) i u v)
      (conj (jump (axisMap cycle U) i v u)) =
      kick false (cycle i) (jump U (cycle i) (Rigid.act cycle N u) (Rigid.act cycle N v))
        (conj (jump U (cycle i) (Rigid.act cycle N v) (Rigid.act cycle N u))) * S := by
    rw [jump_act,jump_act,kick_move e]
  change (WilsonFree.spin (N ∘ cycle) S * stepOp i (axisMap cycle U)) (state u s) (state v t) =
    ((stepOp (cycle i) U).submatrix (sites cycle N) (sites cycle N) *
      WilsonFree.spin (N ∘ cycle) S) (state u s) (state v t)
  rw [spin_left _ _ u v s t,spin_right _ _ u v s t]
  have w := congrArg (fun A : Rigid.Two => A s t) q
  simp only [Matrix.mul_apply] at w
  simp only [kick_entry] at w
  exact w

end Aux
end Charge

#print axioms Charge.Aux.adj_commute
#print axioms Charge.Aux.kick_entry
#print axioms Charge.Aux.move_step

end YMCS.Torus.WilsonLoop.Time
