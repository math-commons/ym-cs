import LoopTimeAuxReadTensor
/-!
# Factor a temporal product at an arbitrary sink date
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

def since (s : T n) (W : T n → Mat I) (r : T n) := if s ≤ r then W r else 1
def afterAt (s : T n) (W : T n → Mat I) (r : T n) := if s < r then W r else 1

lemma later_one (h : t ≤ s) : partialProduct (afterAt s W) t = 1 := by
  induction t using Fin.induction with
  | zero => simp [partialProduct,afterAt,h.not_gt]
  | succ i ih =>
    rw [first,ih (Fin.castSucc_lt_succ.le.trans h),afterAt,if_neg h.not_gt,Matrix.mul_one]

lemma since_one (h : t < s) : partialProduct (since s W) t = 1 := by
  induction t using Fin.induction with
  | zero => simp [partialProduct,since,h.not_ge]
  | succ i ih =>
    rw [first,ih (Fin.castSucc_lt_succ.trans h),since,if_neg h.not_ge,Matrix.mul_one]

lemma split_hit (le : s ≤ t) :
    partialProduct (fun r => hit s V r * W r) t =
      partialProduct (afterAt s W) t * V * partialProduct W s := by
  induction t using Fin.induction with
  | zero =>
    obtain rfl := le_antisymm le (Fin.zero_le _)
    rw [later_one _ _ _ le_rfl,Matrix.one_mul]
    simp [partialProduct,hit]
  | succ i ih =>
    rcases le.eq_or_lt with e | l
    · subst s
      rw [later_one _ _ _ le_rfl,Matrix.one_mul,first,first,hit,if_pos rfl,
        Matrix.mul_assoc]
      have a : partialProduct (fun r => hit i.succ V r * W r) i.castSucc =
          partialProduct W i.castSucc := by
        generalize e : i.castSucc = u
        have p : u < i.succ := e ▸ Fin.castSucc_lt_succ
        clear e
        induction u using Fin.induction with
        | zero => simp [partialProduct,hit,p.ne]
        | succ j h => rw [first,first,h (Fin.castSucc_lt_succ.trans p),hit,
            if_neg p.ne,Matrix.one_mul]
      rw [a]
    rw [first,ih (by simpa [Fin.le_def,Fin.lt_def] using l),first,afterAt,if_pos l,hit,
      if_neg l.ne',Matrix.one_mul]
    simp only [Matrix.mul_assoc]

end Aux
end Charge

#print axioms Charge.Aux.later_one
#print axioms Charge.Aux.since_one
#print axioms Charge.Aux.split_hit

end YMCS.Torus.WilsonLoop.Time
