import CornerSum

/-!
# Evaluate an arbitrary sum with integer coordinates inside the first octant
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Corner.Clover
open Torus Torus.Bridge Torus.Rigid
open Chart Half Reversal
open InfiniteBox InfiniteBox.Discrete
variable {N : Shape} {d e o i j : Axis} {x : Chart.Index} {r s n m l : ℕ}
variable {P : Pattern m} {U V : Input} {f g : Input → ℂ}
variable {w : Mesh 1} {L : Axis → ℕ}

variable {I J : Type} [Fintype I] [Fintype J]
variable {α : Type*} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
variable {B : Batch I} {X : B.Sites}

def Batch.Room (B : Batch I) (X : B.Sites) (r : ℕ) :=
  ∀ i j d, 2 ≤ X i j d ∧ X i j d+2 < (r:ℤ)

def Batch.pattern (B : Batch I) (X : B.Sites) (i : I) : Pattern (B.width i) :=
  ⟨(B.plan i).labels,fun j d => (X i j d).toNat⟩

def Batch.test (B : Batch I) (X : B.Sites) (w : Mesh 1) (l : ℕ) (U : Input) :=
  ∑ i, B.coeff i * word w l (B.pattern X i) U

lemma Batch.test_cont (B : Batch I) (X : B.Sites) (w : Mesh 1) (l : ℕ) :
    Continuous (B.test X w l) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (word_cont ..)

omit [Fintype I] in
lemma Batch.Room.place (h : B.Room X r) (i : I) : Placed (B.pattern X i) r := by
  intro j d
  simp only [pattern]
  have := h i j d
  omega

lemma Batch.Room.local_test (h : B.Room X r) (w : Mesh 1) (l : ℕ) (d : Axis) :
    Local r d (B.test X w l) := by
  intro U V e
  exact sum_congr rfl fun i _ => congrArg (B.coeff i * ·)
    (word_local w l (h.place i) d U V e)

lemma Batch.Room.on_field (h : B.Room X r) (w : Mesh 1) (l : ℕ) (N : Shape) :
    B.test X w l ∘ input = B.read X N w l := by
  funext A
  refine sum_congr rfl fun i _ => congrArg (B.coeff i * ·) ?_
  have g : embed N (B.pattern X i) = B.nodes X N i := by
    funext j d
    change ((X i j d).toNat : ZMod (N d).val) = (X i j d : ZMod (N d).val)
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by have := h i j d; omega)]
  rw [word_eval w l (h.place i),g]
  rfl

#print axioms Batch.test_cont
#print axioms Batch.Room.place
#print axioms Batch.Room.local_test
#print axioms Batch.Room.on_field

end YMCS.Marked.Corner.Clover
