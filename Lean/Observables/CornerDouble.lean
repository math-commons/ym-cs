import CornerIndex

/-!
# Three successive reflection products give the octet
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

def twice (d : Axis) (F : Field N → ℂ) (A : Field N) :=
  F A * conj (F (mirrorField d A))

lemma first_view (r : ℕ) (d : Axis) (U : Input) : view r 0 false d U = U := by
  funext a
  have p : atRow r 0 false d a.1 a.2 = a.1 := by
    funext i
    simp [atRow]
  simp [Chart.view,p]

lemma pair_eval (h : (N d).val = lengthOf r) (b : Local r d f) :
    (tile r d 1 f ∘ input) = twice d (f ∘ input) (N:=N) := by
  funext A
  rw [Function.comp_apply,tile,prod_range_one,first_view,
    b _ _ (fun _ _ a c => input_view h A a c)]
  rfl

lemma triple_eval (h : ∀ d, (N d).val = lengthOf r) (b : ∀ d, Local r d f) :
    (octet (cell r) 0 1 2 f ∘ input) =
      twice 2 (twice 1 (twice 0 (f ∘ input))) (N:=N) := by
  have y (i : Axis) (a : i ≠ 0) : Local r i (tile r 0 1 f) :=
    (b i).tile_other a.symm r 1
  have z := (y 2 (by decide)).tile_other (show (1:Axis) ≠ 2 by decide) r 1
  change (tile r 2 1 (tile r 1 1 (tile r 0 1 f)) ∘ input) = _
  rw [pair_eval (h 2) z,pair_eval (h 1) (y 1 (by decide)),pair_eval (h 0) (b 0)]

lemma triple_single (r : ℕ) (β : ℝ) (l : ℕ) (b : ∀ d, Local r d f) :
    single β l (cell (lengthOf r)) (octet (cell r) 0 1 2 f) =
      ‖expectation β l (twice 2 (twice 1 (twice 0 (f ∘ input)))
        (N:=dim (lengthOf r) (lengthOf r) (lengthOf r)))‖ := by
  rw [single,value,chart]
  have h (d : Axis) : ((dim (lengthOf r) (lengthOf r) (lengthOf r)) d).val = lengthOf r := by
    fin_cases d <;> exact ShortTrace.length_val (by unfold lengthOf; omega)
  exact congrArg (fun g => ‖expectation β (l:ℤ) g‖) (triple_eval h b)

#print axioms first_view
#print axioms pair_eval
#print axioms triple_eval
#print axioms triple_single

end YMCS.Marked.Corner.Clover
