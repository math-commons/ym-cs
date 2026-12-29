import WallRoot
/-!
# Trace preservation under square-root splitting with singular endpoint factors
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open TimeCycle
variable [DecidableEq J] [Group G] [MeasurableSpace G] {ν : Measure G}
  (W : Open X G J ν) {n : ℕ} (a : Orbit X G n)

def blocks (i : Fin (n+1)) := (symmetric W).run (a.1 (finRotate _ i)) (a.1 i) (a.2 i)
def original (i : Fin (n+1)) := W.P (a.1 (finRotate _ i)) (a.1 i) (a.2 i) * W.M (a.1 i)

lemma exposed (t : Fin (n+1)) :
    ∃ B : Mat J, partialProduct (blocks W a) t =
        root (W.M (a.1 (finRotate _ t))) * B * root (W.M (a.1 0)) ∧
      partialProduct (original W a) t = B * W.M (a.1 0) := by
  induction t using Fin.induction with
  | zero =>
    exact ⟨W.P (a.1 (finRotate _ 0)) (a.1 0) (a.2 0),rfl,rfl⟩
  | succ i ih =>
    obtain ⟨B,p,q⟩ := ih
    rw [first,first,p,q,show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    refine ⟨original W a i.succ * B,?_,by rw [Matrix.mul_assoc]⟩
    have z := root_mul (W.positive (a.1 i.succ))
    simp only [blocks,symmetric,original]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (root _) (root _),z]

theorem rotate_trace : (symmetric W).circuit a = W.walk a.1 a.2 := by
  obtain ⟨B,p,q⟩ := exposed W a (Fin.last n)
  rw [finRotate_last] at p
  change trace (partialProduct (blocks W a) _) = trace (partialProduct (original W a) _)
  rw [p,q,trace_mul_cycle,root_mul (W.positive _),trace_mul_comm]

#print axioms exposed
#print axioms rotate_trace

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
