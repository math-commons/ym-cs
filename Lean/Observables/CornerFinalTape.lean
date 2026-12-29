import CornerLast

/-!
# Place the reversed transfer insertion flush with the last slice
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



open Real Cyclic
open Torus.Vacuum Torus.Vacuum.Comparison
variable {P : Rigid.Order} {o : Axis} {L K : Axis → ℕ}
variable {R U : Axis → ℕ}

open Clover (endRow endView end_view end_cont mirrorField twice)
variable {D : Gate (model p j h) I} {A : WilsonSlice.Mat I} {q : Interior N r → ℂ}

lemma end_base (x : Index) (i : Axis) (n r : ℕ) :
    ground N (endRow n r 2 x i) = ground N x := by
  simp [ground,endRow]

theorem final_tape (h₀ : (N 2).val = n+1) (z : Local r 2 f) (c : r ≤ n) (U : Field N) :
    (f ∘ tape N) (mirror (crop r (Chart.start h₀ U) (n-r))) =
      f (endView n r 2 (input U)) := by
  apply z
  intro x i p q
  have a : endRow n r 2 x i 2 ≤ n ∧ (i = 2 → endRow n r 2 x i 2 < n) := by
    simp only [endRow,if_true]
    by_cases l : i=2
    · have := q l
      rw [if_pos l]
      omega
    rw [if_neg l]
    exact ⟨by omega,fun e => (l e).elim⟩
  cases i using Fin.lastCases
  · have e : Fin.last 2 = (2:Axis) := rfl
    have b := q e
    have t := a.2 e
    rw [e] at t ⊢
    simp only [endView,if_true,tape_time,read_eq _ _ b,← finds_time h₀ U _ t,end_base]
    have m : (Fin.rev (⟨x 2,b⟩ : Fin r)).val = r-x 2-1 := by simp [Fin.rev]; omega
    simp only [mirror,crop,m,endRow,if_true,Pi.inv_apply]
  · rename_i i
    have w : i.castSucc ≠ (2:Axis) := Fin.castSucc_ne_last _
    have b : x 2 < r+1 := by omega
    simp only [endView,if_neg w,tape_space,read_eq _ _ b,← finds_space h₀ U _ i a.1,
      end_base]
    have m : (Fin.rev (⟨x 2,b⟩ : Fin (r+1))).val = r-x 2 := by simp [Fin.rev]
    simp only [mirror,crop,m,endRow,if_true,if_neg w,Nat.sub_zero]

#print axioms end_base
#print axioms final_tape

end YMCS.Marked.Corner
