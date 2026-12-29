import PatchRate

/-!
# Matrix estimates at one chart anchor
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}

variable {R : Family p α} {f g : Scalars R} {A B C D : Blocks R} {U V W Z : Spins R}


def cell (A : Blocks R) (i j : Color) : Scalars R := fun a U => A a U i j
def Fast (R : Family p α) (n : ℕ) (A : Blocks R) := ∀ i j, Holds R n (cell A i j)

lemma Fast.weaken (x : Fast R n A) (e : m ≤ n) : Fast R m A :=
  fun i j => (x i j).weaken e

lemma Fast.add (x : Fast R n A) (y : Fast R n B) : Fast R n (A+B) :=
  fun i j => (x i j).add (y i j)

lemma Fast.sub (x : Fast R n A) (y : Fast R n B) : Fast R n (A-B) :=
  fun i j => (x i j).sub (y i j)

lemma Fast.neg (x : Fast R n A) : Fast R n (-A) :=
  fun i j => (x i j).neg

lemma Fast.mul (x : Fast R n A) (y : Fast R m B) : Fast R (n+m) (A*B) := by
  intro i j
  have eq : cell (A*B) i j = ∑ z, cell A i z * cell B z j := by
    funext a U
    simp only [cell,Pi.mul_apply,Finset.sum_apply,Matrix.mul_apply]
  rw [eq]
  exact holds_sum _ fun z _ => (x i z).mul (y z j)

lemma Fast.right (x : Fast R n A) (y : Fast R 0 B) : Fast R n (A*B) := x.mul y

lemma Fast.left (x : Fast R 0 A) (y : Fast R n B) : Fast R n (A*B) := by
  simpa only [Nat.zero_add] using x.mul y

lemma Fast.scale (x : Fast R n A) (z : ℂ) : Fast R n (z • A) :=
  fun i j => (x i j).scale z

lemma Fast.congr (x : Fast R n A)
    (e : ∀ᶠ a in R.along, ∀ U, InPatch p U → A a U = B a U) : Fast R n B := by
  intro i j
  apply (x i j).congr
  filter_upwards [e] with a h U z
  rw [cell,cell,h _ z]

lemma fast_zero (R : Family p α) (n : ℕ) : Fast R n 0 :=
  fun _ _ => holds_zero _ _

lemma fast_one (R : Family p α) : Fast R 0 1 :=
  fun i j => holds_scalar R ((1:Block) i j)

lemma fast_sum {ι : Type} {f : ι → Blocks R} (s : Finset ι)
    (h : ∀ i ∈ s, Fast R n (f i)) : Fast R n (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact fast_zero R n
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i e => h i (mem_insert_of_mem e))

def traceOn (A : Blocks R) : Scalars R := fun a U => (A a U).trace

lemma Fast.trace (x : Fast R n A) : Holds R n (traceOn A) := by
  rw [show traceOn A = cell A 0 0 + cell A 1 1 by
    funext a U;exact Matrix.trace_fin_two _]
  exact (x 0 0).add (x 1 1)

def factor (R : Family p α) (f : Scalars R) : Blocks R := fun a U => f a U • (1:Block)

lemma Holds.factor (x : Holds R n f) : Fast R n (LocalLift.factor R f) := by
  intro i j
  exact (x.mul (holds_scalar R ((1:Block) i j)))

#print axioms Fast.weaken
#print axioms Fast.add
#print axioms Fast.sub
#print axioms Fast.neg
#print axioms Fast.mul
#print axioms Fast.right
#print axioms Fast.left
#print axioms Fast.scale
#print axioms Fast.congr
#print axioms fast_zero
#print axioms fast_one
#print axioms fast_sum
#print axioms Fast.trace
#print axioms Holds.factor

end YMCS.Marked.XJ.Match.Compatible.LocalLift
