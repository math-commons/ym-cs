import CornerWidth

/-!
# Sorted whole-cell counts and arbitrary unfilled strips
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

open Five.Exterior Five.Exterior.Slab.AlongTime
open Five.Exterior.Counts (Ready)
variable {M : ℝ} {z : ℕ}

def copies (s : ℕ) (L : Axis → ℕ) : Axis → ℕ := fun i => L i / lengthOf s

structure Fitting (s : ℕ) (L U : Axis → ℕ) : Prop where
  positive : ∀ a, 0 < U a
  short : ∀ a, edge (cell s) U a ≤ L a
  long : ∀ a, L a ≤ 2 * edge (cell s) U a

lemma fitting (a : ∀ i, lengthOf s ≤ L i) : Fitting s L (copies s L) := by
  have b (i : Axis) : 0 < copies s L i := Nat.div_pos (a i) (by unfold lengthOf; omega)
  refine ⟨b,fun i => ?_,fun i => ?_⟩
  · rw [edge_cell]
    exact Nat.div_mul_le_self _ _
  rw [edge_cell]
  have c := Nat.le_mul_of_pos_left (lengthOf s) (b i)
  have d := Nat.div_add_mod (L i) (lengthOf s)
  rw [mul_comm] at d
  have e := Nat.mod_lt (L i) (show 0 < lengthOf s by unfold lengthOf; omega)
  unfold copies at *
  omega

lemma Fitting.min (h : Fitting s L U) (a : Axis) : lengthOf s ≤ edge (cell s) U a :=
  (Nat.le_mul_of_pos_left _ (h.positive a)).trans_eq (edge_cell _ _ _).symm

lemma Fitting.mono (s : ℕ) (h : U d ≤ U e) :
    edge (cell s) U d ≤ edge (cell s) U e := by
  rw [edge_cell,edge_cell]
  exact Nat.mul_le_mul_right _ h

lemma arranged (U : Axis → ℕ) :
    ∃ d e o, d ≠ e ∧ d ≠ o ∧ e ≠ o ∧ U o ≤ U e ∧ U e ≤ U d := by
  rcases le_total (U 0) (U 1) with a|a
  · rcases le_total (U 1) (U 2) with b|b
    · exact ⟨2,1,0,by decide,by decide,by decide,a,b⟩
    rcases le_total (U 0) (U 2) with c|c
    · exact ⟨1,2,0,by decide,by decide,by decide,c,b⟩
    exact ⟨1,0,2,by decide,by decide,by decide,c,a⟩
  rcases le_total (U 0) (U 2) with b|b
  · exact ⟨2,0,1,by decide,by decide,by decide,a,b⟩
  rcases le_total (U 1) (U 2) with c|c
  · exact ⟨0,2,1,by decide,by decide,by decide,c,b⟩
  exact ⟨0,1,2,by decide,by decide,by decide,c,a⟩

#print axioms fitting
#print axioms Fitting.min
#print axioms Fitting.mono
#print axioms arranged

end YMCS.Marked.Corner
