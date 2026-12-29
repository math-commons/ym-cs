import ClosedHalf
/-!
# Split the full trace into two closed segments at opposite sites
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder
open Torus.Bridge Torus.Bridge.Strip Torus.Bridge.Plane
open WilsonSlice
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]
  [Group G] [MeasurableSpace G] {ν : Measure G}
  (W : Open X G J ν)

variable [Group X]
def endIndex (n : ℕ) := n+2+1+n

omit [Group X] in
lemma close_chain (x : ℕ → X) (v : ℕ → G) (n : ℕ) (p : x (endIndex n + 1) = x 0) :
    W.P (x 0) (x (endIndex n)) (v (endIndex n)) * chain W x v (endIndex n) =
      segment W (fun i => x (n+2+i)) (fun i => v (n+2+i)) n *
        W.M (x (n+2)) * segment W x v n * W.M (x 0) := by
  rw [endIndex,Strip.append,cut_chain]
  have a : x (n+2+(n+2)) = x 0 := by rw [show n+2+(n+2) = endIndex n+1 by unfold endIndex; omega,p]
  conv_rhs => rw [segment]
  rw [a]
  simp only [add_zero,Matrix.mul_assoc,Nat.add_assoc,Nat.add_comm 1 n]

theorem closed_trace (x : ℕ → X) (v : ℕ → G) (n : ℕ) (p : x (endIndex n + 1) = x 0) :
    W.walk (n:=endIndex n) (fun i => x i.val) (fun i => v i.val) =
      trace (segment W (fun i => x (n+2+i)) (fun i => v (n+2+i)) n *
        W.M (x (n+2)) * segment W x v n * W.M (x 0)) := by
  let a : Orbit X G (endIndex n) := (fun i => x i.val,fun i => v i.val)
  have b : core W (openAt a) = chain W x v (endIndex n) := by
    refine eq_chain W ?_ ?_
    · intro i h
      rw [read_eq _ _ (by omega)]
      rfl
    · intro i h
      rw [read_eq _ _ h]
      rfl
  rw [← close_chain W x v n p,← b]
  exact orbit_walk W a

end SiteCut

#print axioms SiteCut.close_chain
#print axioms SiteCut.closed_trace

end FiveBox
end YMCS.Marked.FiniteLevel
