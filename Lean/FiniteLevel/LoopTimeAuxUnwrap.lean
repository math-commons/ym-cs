import LoopTimeAuxSince
/-!
# Reduction to the active segment between ordered dates
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

variable (W M : T n → Mat I) (p : Bool) (s t : T n) (V H : Mat I)

lemma read_split :
    readOp W 1 p s t V H =
      trace ((Bridge.product (afterAt t (fun r => W r * hit s V r))) * H *
        partialProduct (fun r => W r * hit s V r) t) := by
  rw [readOp,Bridge.product,Bridge.product]
  have e (r : T n) : tick p (W r) ((1:T n → Mat I) r) (hit s V r) = W r * hit s V r := by
    simp [tick]
  simp_rw [e]
  rw [split_hit _ _ _ _ (Fin.le_last _)]

lemma unwrapped (d : ∀ i, V * W i = V) (a : ∀ i, W i * H = H) (l : s ≤ t) :
    readOp W 1 p s t V H = trace (H * (partialProduct (since s W) t * V)) := by
  have b (r : T n) : (afterAt t (fun i => W i * hit s V i) r) * H = H := by
    by_cases u : t < r
    · simp [afterAt,u,hit,(l.trans_lt u).ne',a]
    simp [afterAt,u]
  have q (r : T n) :
      partialProduct (afterAt t (fun i => W i * hit s V i)) r * H = H := by
    induction r using Fin.induction with
    | zero => exact b 0
    | succ i ih => rw [first,Matrix.mul_assoc,ih,b]
  rw [read_split,Bridge.product,q,hit_since _ _ _ _ d,if_pos l]

end Aux
end Charge

#print axioms Charge.Aux.read_split
#print axioms Charge.Aux.unwrapped

end YMCS.Torus.WilsonLoop.Time
