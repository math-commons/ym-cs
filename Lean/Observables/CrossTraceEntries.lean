import SlabRankSigned

/-!
# Rearrangement of four matrix indices for one crossed thermal trace
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.CrossTrace
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Padding
variable {u v w c d : ℕ}

abbrev Cell (I : Type) := (I × I) × (I × I)

def turn (x : Cell I) : Cell I := ((x.1.1,x.2.2),(x.2.1,x.1.2))

def tensor (A B : Mat I) (x : Cell I) :=
  A x.1.1 x.1.2 * conj (B x.2.2 x.2.1)

lemma turn_sum (f : Cell I → ℂ) :
    ∑ x, f (turn x) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.mk turn turn (fun _ => rfl) (fun _ => rfl)) f

lemma gram_entries (A B : Mat I) :
    gram A B = ∑ a, ∑ b, A a b * conj (B a b) := by
  simp only [LengthChange.gram,trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def]
  rw [sum_comm]
  simp only [mul_comm]

lemma straight (A B C D : Mat I) :
    ∑ x, tensor A B x * conj (tensor C D x) = gram A C * conj (gram B D) := by
  rw [Fintype.sum_prod_type,gram_entries,gram_entries]
  simp only [tensor,Fintype.sum_prod_type,map_mul,map_sum,starRingEnd_self_apply,
    Finset.sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring

lemma crossed (A B C D : Mat I) :
    ∑ x, tensor A B x * conj (tensor C D (turn x)) = gram (A*D) (C*B) := by
  rw [gram_entries]
  simp only [tensor,turn,Fintype.sum_prod_type,map_mul,map_sum,starRingEnd_self_apply,
    Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun d _ => by ring

#print axioms turn_sum
#print axioms gram_entries
#print axioms straight
#print axioms crossed

end YMCS.Marked.CrossTrace
