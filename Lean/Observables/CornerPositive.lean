import CornerOdd

/-!
# Link positivity for a signed local function without an even time assumption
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

lemma both_eq (e : (N 2).val = n+1) (c : r ≤ n) (z : Local r 2 f) :
    both n r f ∘ input = twice 2 (f ∘ input) (N:=N) := by
  funext U
  have a : f (endView n r 2 (input U)) = f (input (mirrorField 2 U)) :=
    z _ _ (fun _ _ i j => end_view e c U i j)
  simp only [both,Clover.twice,Function.comp_apply,a]

theorem arbitrary_time (v : 0 ≤ β) (l : ℕ) (c : 2*(r+1) < (N 2).val)
    (z : Local r 2 f) (w : Continuous f) :
    0 ≤ expectation β l (twice 2 (f ∘ input) (N:=N)) := by
  let n := (N 2).val - 1
  have h : (N 2).val = n+1 := by unfold n; omega
  have a : 2*(r+1) ≤ n := by omega
  have b := ge_of_tendsto (marked_limit v l N (both_cont w n r))
    (Eventually.of_forall (both_nonneg h a z w v l))
  rw [← both_eq h (by omega) z]
  exact Torus.Rigid.divide b _ v _

#print axioms both_eq
#print axioms arbitrary_time

end YMCS.Marked.Corner
