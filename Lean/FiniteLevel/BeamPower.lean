import TrackOpen
import LoopTimeAuxSince
/-!
# Counting powers on each side of an endpoint, including the seam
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


variable [DecidableEq I] {n : ℕ}
variable (A V H : Mat I) (p : Bool) (t : Aux.T n)

def delay (p : Bool) (t : Aux.T n) := if p then t.val + 1 else t.val

def start (r : Aux.T n) : Mat I :=
  if p then A * hit 0 V r else hit 0 V r * A

lemma start_later {r : Aux.T n} (h : 0 < r) : start A V p r = A := by
  simp [start,hit,h.ne']

lemma early :
    partialProduct (start A V p) t = A ^ delay p t * V * A^(t.val+1-delay p t) := by
  induction t using Fin.induction with
  | zero => cases p <;> simp [partialProduct,start,delay,hit]
  | succ i ih =>
    rw [first,ih,start_later A V p (Fin.succ_pos _)]
    cases p <;> simp only [delay,Bool.false_eq_true,if_false,if_true,
      Fin.val_castSucc,Fin.val_succ,
      Nat.sub_self,pow_zero,Matrix.mul_one] <;>
      simp [pow_succ' A,Matrix.mul_assoc]

lemma late (j : Aux.T n) :
    partialProduct (afterAt t (start A V p)) j = A ^ (j.val-t.val) := by
  induction j using Fin.induction with
  | zero => simp [partialProduct,afterAt]
  | succ i ih =>
    rw [first,ih,afterAt]
    split
    · rename_i h
      rw [start_later A V p (Fin.succ_pos _),← pow_succ']
      congr 1
      simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at h ⊢
      omega
    · rename_i h
      rw [Matrix.one_mul]
      congr 1
      simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at h ⊢
      omega

#print axioms early
#print axioms late

end Beam
end YMCS.Torus.WilsonLoop.Time
