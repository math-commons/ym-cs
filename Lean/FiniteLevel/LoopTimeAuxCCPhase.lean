import LoopTimeAuxCCClock
/-!
# The antiperiodic sign on the complementary interval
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

variable (e : (N 2).val = n+1)

lemma phase_slice (x : Base N) (s t : T n) :
    Rigid.phase (Plane.point e (0,t)) (Plane.point e (x,s)) =
      (if s.val + t.val < n+1 then (1:ℂ) else -1) := by
  rw [Rigid.phase,Fin.prod_univ_three]
  have z {m : ℕ} [NeZero m] (y : ZMod m) : Rigid.crossing y 0 = 1 := by
    simp [Rigid.crossing,y.val_lt]
  change Rigid.crossing x.1 0 * Rigid.crossing x.2 0 *
    Rigid.crossing (Plane.clock e s) (Plane.clock e t) = _
  rw [z,z,one_mul,one_mul,Rigid.crossing,Plane.clock_val,Plane.clock_val,e]

def seamPair (n a : ℕ) : ℂ := if a=0 ∨ a=n+1 then 1 else -1

lemma phase_start (x : Base N) (a : ℕ) :
    Rigid.phase (timeShift e a) (Plane.point e (x,0)) = 1 := by
  rw [timeShift,phase_slice,Fin.val_zero,zero_add,if_pos (cyc n a).isLt]

lemma phase_stop (x : Base N) (a : ℕ) (h : a ≤ n+1) :
    Rigid.phase (timeShift e (n+1-a)) (Plane.point e (x,cyc n a)) = seamPair n a := by
  rw [timeShift,phase_slice,cyc_val,cyc_val,seamPair]
  by_cases j : a=0
  · subst a; simp
  by_cases k : a=n+1
  · subst a; simp
  rw [Nat.mod_eq_of_lt (lt_of_le_of_ne h k),Nat.mod_eq_of_lt (show n+1-a<n+1 by omega),
    if_neg (by omega),if_neg (by omega)]

end Aux
end Charge

#print axioms Charge.Aux.phase_slice
#print axioms Charge.Aux.phase_start
#print axioms Charge.Aux.phase_stop

end YMCS.Torus.WilsonLoop.Time
