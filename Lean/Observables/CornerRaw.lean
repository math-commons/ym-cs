import CornerChain

/-!
# One insertion and every alternating trace on the very same gate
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



variable {D : Gate (model p j h) I} {A : Mat I} {q : Interior N r → ℂ}

def raw (β : ℝ) (l j : ℕ) (N : Shape) (f : Input → ℂ) :=
  ∫ U : Field N, charge β j l U * f (input U) ∂prior N

variable [DecidableEq I]

theorem occupied (e : (N 2).val = n+1) (c : r < n) (z : Local r 2 f)
    (g : Encodes D (sides N) (f ∘ tape (r:=r) N) A) :
    trace (A * D.heat (sides N) ^ (n-r)) = raw β l j N f := by
  let k := n-r-1
  have m : n = r+1+k := by omega
  have t := Sewing.Encodes.multiply m g (Sewing.blank D (sides N) k)
  rw [show n-r=k+1 by omega,trace_mul_comm,Sewing.trace_marked e t]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [mul_one,match_left]
  exact congrArg (charge β j l U * ·) (initial e z c.le U)

theorem repeated (e : (N 2).val = n+1) (z : Local r 2 f)
    (g : Encodes D (sides N) (f ∘ tape (r:=r) N) A)
    (hi : 0 < i) (hn : n+1 = 2*i*(r+1)) :
    trace ((Aᴴ*A)^i) = raw β l j N (tile r 2 i f) := by
  rw [Sewing.trace_marked e (chain g hi hn)]
  refine integral_congr_ae (.of_forall fun U => congrArg (charge β j l U * ·) ?_)
  refine prod_congr rfl fun j w => ?_
  have c : 2*(j+1)*(r+1) ≤ n+1 := by
    rw [hn]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mem_range.mp w))
  exact congrArg₂ (· * ·) (forward e z c U) (congrArg (⇑(starRingEnd ℂ)) (reverse e z c U))

#print axioms occupied
#print axioms repeated

end YMCS.Marked.Corner
