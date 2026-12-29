import FreezePlateau

/-!
# The product of two opposing insertions is a single fixed local probe
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.FrozenRank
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

open Five.Exterior.Counts (Thermodynamic)
variable {μ H B : ℝ} {x y z : ℕ}

open Clover (endRow endView end_cont mirrorField twice)
variable {X : Chart.Index}

variable {D : ℝ} {m₀ K₀ : ℕ}

variable {ξ : ℂ} {ι : Type} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}


open Freeze
open Quantize (Fits Pairs Table)
open CrossTrace (Grid)
open Stress (bareList)
open Five.Exterior.Slab.AlongTime
variable {G : Gate (model p j h) I} {M₀ M₁ : WilsonSlice.Mat I}
variable {L₀ : Fin m → Input → ℂ} {i₀ : Fin m}

lemma face_with (v : With d r f) (w : With d r g) :
    With d (r+1+r) (face d r 0 f g) := by
  refine ⟨v.1.face w.1 d r 0,fun U V a => ?_⟩
  refine congrArg₂ (· * ·) (v.2 _ _ ?_) ((w.back.2.widen (by omega : r ≤ r+1+r)) U V a)
  intro x i s t
  apply a (Freeze.row d (r+0+1) x) i
  · simp only [Freeze.row,if_true];omega
  intro e
  have := t e
  simp only [Freeze.row,if_true];omega

lemma read_second (v : Local r 2 f) (X : Interior N (r+1+r)) :
    f (tape N (crop r X (r+1))) = push 2 (r+1) f (tape N X) := by
  apply v
  intro x i a b
  cases i using Fin.lastCases
  · have e : Fin.last 2 = (2:Axis) := rfl
    have t := b e
    rw [e,tape_time,read_eq _ _ t,tape_time,row_ground]
    simp only [crop,Freeze.row,if_true]
  · rename_i i
    rw [tape_space,read_eq _ _ (by omega),tape_space,row_ground]
    simp only [crop,Freeze.row,if_true]

lemma read_first (v : Local r 2 g) (X : Interior N (r+1+r)) :
    g (tape N (mirror (crop r X 0))) = g (endView r r 2 (tape N X)) := by
  apply v
  intro x i a b
  cases i using Fin.lastCases
  · have e : Fin.last 2 = (2:Axis) := rfl
    have t := b e
    rw [e]
    simp only [endView,if_true,tape_time,read_eq _ _ t,end_base]
    have m : (Fin.rev (⟨x 2,t⟩ : Fin r)).val = r-x 2-1 := by simp [Fin.rev];omega
    simp only [mirror,crop,m,endRow,if_true,Nat.sub_self,zero_add,Pi.inv_apply]
  · rename_i i
    have w : i.castSucc ≠ (2:Axis) := Fin.castSucc_ne_last _
    have t : x 2 < r+1 := by omega
    simp only [endView,if_neg w,tape_space,read_eq _ _ t,end_base]
    have m : (Fin.rev (⟨x 2,t⟩ : Fin (r+1))).val = r-x 2 := by simp [Fin.rev]
    simp only [mirror,crop,m,endRow,if_true,if_neg w,Nat.sub_zero,Nat.sub_self,zero_add]

lemma product (v : Local r 2 f) (w : Local r 2 g)
    (a : Encodes G (sides N) (f ∘ tape (r:=r) N) M₀)
    (b : Encodes G (sides N) (g ∘ tape (r:=r) N) M₁) :
    Encodes G (sides N) (face 2 r 0 f g ∘ tape (r:=r+1+r) N) (M₀ * M₁ᴴ) := by
  have y := Sewing.Encodes.multiply rfl b.reverse a
  convert y using 1
  funext X
  simp only [Function.comp_apply,match_left,match_right,read_first w,read_second v]
  exact mul_comm _ _

#print axioms face_with
#print axioms read_second
#print axioms read_first
#print axioms product

end YMCS.Marked.Corner.FrozenRank
