import LoopTimeAuxSDRotate
/-!
# Spin similarity preserves the local color-spin trace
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

lemma spin_trace {S R : Rigid.Two} (u : S*R=1) {A B : Mat (State N)}
    (h : WilsonFree.spin N S * A = B * WilsonFree.spin N S) (z : Site N) :
    diagBlock z A = diagBlock z B := by
  have q : WilsonFree.spin N S * WilsonFree.spin N R = 1 := by
    rw [WilsonFree.spin_mul,u,WilsonFree.spin_one]
  have b : B = WilsonFree.spin N S * A * WilsonFree.spin N R := by
    rw [h,Matrix.mul_assoc,q,Matrix.mul_one]
  have w : R * S = 1 := mul_eq_one_comm.mp u
  rw [b,diagBlock,diagBlock]
  apply Finset.sum_congr rfl
  intro c _
  let x : Rigid.Point N := (z,c)
  let F := A.submatrix (state x) (state x)
  have d (i : Torus.Spin) :
      (WilsonFree.spin N S * A * WilsonFree.spin N R) (state x i) (state x i) =
      (S * F * R) i i := by
    rw [spin_right _ _ x x i i,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [spin_left _ _ x x i j,Matrix.mul_apply]
    rfl
  change trace F = ∑ i, (WilsonFree.spin N S * A * WilsonFree.spin N R) (state x i) (state x i)
  simp only [d]
  change trace F = trace (S * F * R)
  rw [trace_mul_comm,← Matrix.mul_assoc,w,Matrix.one_mul]

end Aux
end Charge

#print axioms Charge.Aux.spin_trace

end YMCS.Torus.WilsonLoop.Time
