import LoopTimeAuxUnwrap
/-!
# The active segment crossing the periodic time seam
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

lemma wrapped (d : ∀ i, V * W i = V) (l : t < s) :
    readOp W 1 p s t V H =
      trace (H * ((partialProduct W t * Bridge.product (since s W)) * V)) := by
  have b : afterAt t (fun i => W i * hit s V i) = fun i => afterAt t W i * hit s V i := by
    funext r
    by_cases u : t < r
    · simp [afterAt,u]
    simp [afterAt,u,hit,((not_lt.mp u).trans_lt l).ne]
  have q : since s (afterAt t W) = since s W := by
    funext r
    by_cases u : s ≤ r
    · simp [since,u,afterAt,l.trans_le u]
    simp [since,u]
  have c (i : T n) : V * afterAt t W i = V := by
    by_cases u : t < i <;> simp [afterAt,u,d]
  rw [read_split,b,Bridge.product,hit_since _ _ _ _ c,if_pos (Fin.le_last _),q,
    hit_since _ _ _ _ d,if_neg l.not_ge]
  rw [Matrix.mul_assoc _ H,trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,
    Bridge.product]

end Aux
end Charge

#print axioms Charge.Aux.wrapped

end YMCS.Torus.WilsonLoop.Time
