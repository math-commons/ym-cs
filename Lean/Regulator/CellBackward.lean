import CellOccupied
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


theorem backward (z : block r 2 f) (c : 2*(j+1)*(r+1) ≤ n+1) (U : Field N) :
    (probe N r f).f (mirror (crop r (start h U) ((2*j+1)*(r+1)))) =
      f.f (view r j true 2 (input U)) := by
  apply z
  intro x i p q
  have a := lands x i true p q c
  cases i using Fin.lastCases
  · have e : Fin.last 2 = (2:Axis) := rfl
    have b := q e
    have t := a.2 e
    rw [e] at t ⊢
    simp only [view,true_and,if_true,tape_time,read_eq _ _ b,← finds_time h U _ t,base_row]
    have m : (Fin.rev (⟨x 2,b⟩ : Fin r)).val = r-x 2-1 := by simp [Fin.rev]; omega
    simp only [mirror,crop,m,atRow,if_true,Pi.inv_apply]
  · rename_i i
    have w : i.castSucc ≠ (2:Axis) := Fin.castSucc_ne_last _
    have b : x 2 < r+1 := by omega
    simp only [view,true_and,if_neg w,tape_space,read_eq _ _ b,← finds_space h U _ i a.1,
      base_row]
    have m : (Fin.rev (⟨x 2,b⟩ : Fin (r+1))).val = r-x 2 := by simp [Fin.rev]
    simp only [mirror,crop,m,atRow,if_true,if_neg w,Nat.sub_zero]

lemma array (z : block r 2 f) {i : ℕ} (hn : n+1 = 2*i*(r+1)) (U : Field N) :
    (∏ j ∈ range i, piece (probe N r f) (start h U) j) =
      (expand r 2 i f).f (input U) := by
  refine prod_congr rfl fun j w => ?_
  have c : 2*(j+1)*(r+1) ≤ n+1 := by
    rw [hn]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mem_range.mp w))
  rw [piece,direct h z c,backward h z c]

end Chart

end Bridge

end
end YMCS.Torus
