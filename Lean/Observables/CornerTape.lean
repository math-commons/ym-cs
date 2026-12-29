import CornerTiles

/-!
# Identify the two orientations of a complex probe on the transfer strip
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
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



variable (h₀ : (N 2).val = n+1)

theorem initial (z : Local r 2 f) (c : r ≤ n) (U : Field N) :
    (f ∘ tape N) (crop r (Chart.start h₀ U) 0) = f (input U) := by
  apply z
  intro x i p q
  cases i using Fin.lastCases
  · have e : Fin.last 2 = (2:Axis) := rfl
    have a := q e
    rw [e,tape_time,read_eq _ _ a,← finds_time h₀ U x (by omega)]
    simp [crop]
  · rename_i i
    rw [tape_space,read_eq _ _ (by omega),← finds_space h₀ U x i (by omega)]
    simp [crop]

theorem forward (z : Local r 2 f) (c : 2*(j+1)*(r+1) ≤ n+1) (U : Field N) :
    (f ∘ tape N) (crop r (Chart.start h₀ U) (2*j*(r+1))) =
      f (view r j false 2 (input U)) := by
  apply z
  intro x i p q
  have a := lands x i false p q c
  cases i using Fin.lastCases
  · have e : Fin.last 2 = (2:Axis) := rfl
    have b := q e
    have t := a.2 e
    rw [e] at t ⊢
    simp only [view,Bool.false_eq_true,false_and,if_false,tape_time,read_eq _ _ b,
      ← finds_time h₀ U _ t,base_row]
    rfl
  · rename_i i
    simp only [view,Bool.false_eq_true,false_and,if_false,tape_space,read_eq _ _
      (show x 2 < r+1 by omega),← finds_space h₀ U _ i a.1,base_row]
    rfl


theorem reverse (z : Local r 2 f) (c : 2*(j+1)*(r+1) ≤ n+1) (U : Field N) :
    (f ∘ tape N) (mirror (crop r (Chart.start h₀ U) ((2*j+1)*(r+1)))) =
      f (view r j true 2 (input U)) := by
  apply z
  intro x i p q
  have a := lands x i true p q c
  cases i using Fin.lastCases
  · have e : Fin.last 2 = (2:Axis) := rfl
    have b := q e
    have t := a.2 e
    rw [e] at t ⊢
    simp only [view,true_and,if_true,tape_time,read_eq _ _ b,← finds_time h₀ U _ t,base_row]
    have m : (Fin.rev (⟨x 2,b⟩ : Fin r)).val = r-x 2-1 := by simp [Fin.rev]; omega
    simp only [mirror,crop,m,atRow,if_true,Pi.inv_apply]
  · rename_i i
    have w : i.castSucc ≠ (2:Axis) := Fin.castSucc_ne_last _
    have b : x 2 < r+1 := by omega
    simp only [view,true_and,if_neg w,tape_space,read_eq _ _ b,← finds_space h₀ U _ i a.1,
      base_row]
    have m : (Fin.rev (⟨x 2,b⟩ : Fin (r+1))).val = r-x 2 := by simp [Fin.rev]
    simp only [mirror,crop,m,atRow,if_true,if_neg w,Nat.sub_zero]

#print axioms initial
#print axioms forward
#print axioms reverse

end YMCS.Marked.Corner
