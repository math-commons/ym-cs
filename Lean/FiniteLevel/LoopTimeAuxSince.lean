import LoopTimeAuxSplitHit
/-!
# Eliminate the singlet factors preceding the source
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

lemma hit_since (d : ∀ i, V * W i = V) :
    partialProduct (fun r => W r * hit s V r) t =
      if s ≤ t then partialProduct (since s W) t * V else partialProduct W t := by
  induction t using Fin.induction with
  | zero =>
    by_cases h : 0=s
    · subst s; simp [partialProduct,hit,since]
    have z := lt_of_le_of_ne (Fin.zero_le _) h
    simp [partialProduct,hit,h,z.not_ge]
  | succ i ih =>
    rw [first,ih]
    rcases lt_trichotomy s i.succ with h|h|h
    · have l : s ≤ i.castSucc := by simpa [Fin.le_def,Fin.lt_def] using h
      rw [if_pos h.le,if_pos l,first,since,if_pos h.le,hit,if_neg h.ne',Matrix.mul_one,
        Matrix.mul_assoc]
    · subst s
      have l : i.castSucc < i.succ := Fin.castSucc_lt_succ
      rw [if_pos le_rfl,if_neg l.not_ge,hit,if_pos rfl,first,since,if_pos le_rfl,
        since_one _ _ _ l,Matrix.mul_one,Matrix.mul_assoc]
      have u (r : T n) : V * partialProduct W r = V := by
        induction r using Fin.induction with
        | zero => exact d _
        | succ j k => rw [first,← Matrix.mul_assoc,d,k]
      rw [u]
    have l : i.castSucc < s := Fin.castSucc_lt_succ.trans h
    rw [if_neg h.not_ge,if_neg l.not_ge,hit,if_neg h.ne,Matrix.mul_one,first]

end Aux
end Charge

#print axioms Charge.Aux.hit_since

end YMCS.Torus.WilsonLoop.Time
