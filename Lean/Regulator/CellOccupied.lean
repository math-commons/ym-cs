import CellSampler
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

open Plane
variable {N : Shape} {n : ℕ}

variable (h : (N 2).val = n+1) {f : Probe}


theorem single (z : block r 2 f) (c : r ≤ n) (U : Field N) :
    (probe N r f).f (crop r (start h U) 0) = f.f (input U) := by
  apply z
  intro x i p q
  cases i using Fin.lastCases
  · have e : Fin.last 2 = (2:Axis) := rfl
    have a := q e
    rw [e,tape_time,read_eq _ _ a,← finds_time h U x (by omega)]
    simp [crop]
  · rename_i i
    rw [tape_space,read_eq _ _ (by omega),← finds_space h U x i (by omega)]
    simp [crop]

theorem direct (z : block r 2 f) (c : 2*(j+1)*(r+1) ≤ n+1) (U : Field N) :
    (probe N r f).f (crop r (start h U) (2*j*(r+1))) =
      f.f (view r j false 2 (input U)) := by
  apply z
  intro x i p q
  have a := lands x i false p q c
  cases i using Fin.lastCases
  · have e : Fin.last 2 = (2:Axis) := rfl
    have b := q e
    have t := a.2 e
    rw [e] at t ⊢
    simp only [view,Bool.false_eq_true,false_and,if_false,tape_time,read_eq _ _ b,
      ← finds_time h U _ t,base_row]
    rfl
  · rename_i i
    simp only [view,Bool.false_eq_true,false_and,if_false,tape_space,read_eq _ _
      (show x 2 < r+1 by omega),← finds_space h U _ i a.1,base_row]
    rfl

end Chart

end Bridge

end
end YMCS.Torus
