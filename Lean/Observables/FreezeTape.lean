import FreezeDrop

/-!
# Reading arbitrary empty lengths between two facing local probes
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.Freeze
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

variable {ξ : ℂ} {ι : Type*} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}

open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
variable {V : Cutoff.Panel} {A : WilsonSlice.Mat V.J} {W : Fin m → WilsonSlice.Mat V.J}
variable {Y : ℕ → Cutoff.Panel} {q δ ε : ℝ} {k₀ K₁ : ℕ}

variable {c₀ : Fin m → ℂ}

variable {C₁ C₂ : ℝ}

def row (d : Axis) (s : ℕ) (x : Chart.Index) (k : Axis) :=
  if k = d then s + x k else x k

def push (d : Axis) (s : ℕ) (f : Input → ℂ) (U : Input) :=
  f (fun z => U (row d s z.1,z.2))

def back (d : Axis) (r : ℕ) (f : Input → ℂ) (U : Input) :=
  conj (f (endView r r d U))

def face (d : Axis) (r s : ℕ) (f g : Input → ℂ) :=
  push d (r+s+1) f * back d r g

lemma row_ground (x : Chart.Index) (s : ℕ) :
    ground N (row 2 s x) = ground N x := by simp [ground,row]

lemma read_push (h₀ : (N 2).val = n+1) (z : Local r 2 f) (c : s+r ≤ n) (U : Field N) :
    (f ∘ tape N) (crop r (Chart.start h₀ U) s) = push 2 s f (input U) := by
  apply z
  intro x i a b
  have t : row 2 s x 2 ≤ n ∧ (i = 2 → row 2 s x 2 < n) := by
    simp only [row,if_true]
    exact ⟨by omega,fun e => by have := b e;omega⟩
  cases i using Fin.lastCases
  · have e : Fin.last 2 = (2:Axis) := rfl
    have v := b e
    have y := t.2 e
    rw [e,tape_time,read_eq _ _ v,← finds_time h₀ U _ y,row_ground]
    simp [crop,row]
  · rename_i i
    rw [tape_space,read_eq _ _ (by omega),← finds_space h₀ U _ i t.1,row_ground]
    simp [crop,row]

lemma read_back (h₀ : (N 2).val = n+1) (z : Local r 2 f) (c : r ≤ n) (U : Field N) :
    (f ∘ tape N) (mirror (crop r (Chart.start h₀ U) 0)) =
      f (endView r r 2 (input U)) := by
  apply z
  intro x i a b
  have t : endRow r r 2 x i 2 ≤ n ∧ (i = 2 → endRow r r 2 x i 2 < n) := by
    simp only [endRow,if_true]
    by_cases k : i=2
    · have := b k
      rw [if_pos k]
      omega
    rw [if_neg k]
    exact ⟨by omega,fun e => (k e).elim⟩
  cases i using Fin.lastCases
  · have e : Fin.last 2 = (2:Axis) := rfl
    have v := b e
    have y := t.2 e
    rw [e] at y ⊢
    simp only [endView,if_true,tape_time,read_eq _ _ v,← finds_time h₀ U _ y,end_base]
    have m : (Fin.rev (⟨x 2,v⟩ : Fin r)).val = r-x 2-1 := by simp [Fin.rev]; omega
    simp only [mirror,crop,m,endRow,if_true,Nat.sub_self,zero_add,Pi.inv_apply]
  · rename_i i
    have w : i.castSucc ≠ (2:Axis) := Fin.castSucc_ne_last _
    have v : x 2 < r+1 := by omega
    simp only [endView,if_neg w,tape_space,read_eq _ _ v,← finds_space h₀ U _ i t.1,end_base]
    have m : (Fin.rev (⟨x 2,v⟩ : Fin (r+1))).val = r-x 2 := by simp [Fin.rev]
    simp only [mirror,crop,m,endRow,if_true,if_neg w,Nat.sub_zero,Nat.sub_self,zero_add]

#print axioms row_ground
#print axioms read_push
#print axioms read_back

end YMCS.Marked.Corner.Freeze
