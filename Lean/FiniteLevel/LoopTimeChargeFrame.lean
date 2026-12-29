import LoopTimeChargeShiftLaw
/-!
# Prefix frame and holonomy inverse to the Haar coordinate map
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

variable {G : Type} [Group G] {n : ℕ}

def follow (a : G) (v : Fin (n+1) → G) (i : Fin (n+1)) : G :=
  Fin.induction a (fun j b => b * v j.castSucc) i

def closing (a : G) (v : Fin (n+1) → G) :=
  follow a v (Fin.last n) * v (Fin.last n) * a⁻¹

lemma follow_zero (a : G) (v : Fin (n+1) → G) : follow a v 0 = a := rfl

lemma follow_succ (a : G) (v : Fin (n+1) → G) (i : Fin n) :
    follow a v i.succ = follow a v i.castSucc * v i.castSucc := by
  simp [follow]

lemma restore (h : Fin (n+1) → G) (g : G) :
    follow (h 0) (between h g) = h := by
  ext i
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih => rw [follow_succ,ih,between_edge,mul_inv_cancel_left]

lemma seal_restore (h : Fin (n+1) → G) (g : G) : closing (h 0) (between h g) = g := by
  rw [closing,restore,between_end,mul_inv_cancel_left,mul_inv_cancel_right]

lemma recover (a : G) (v : Fin (n+1) → G) :
    between (follow a v) (closing a v) = v := by
  ext i
  cases i using Fin.lastCases with
  | cast j => rw [between_edge,follow_succ,inv_mul_cancel_left]
  | last => rw [between_end,closing,follow_zero,inv_mul_cancel_right,inv_mul_cancel_left]

end Charge

#print axioms Charge.follow_zero
#print axioms Charge.follow_succ
#print axioms Charge.restore
#print axioms Charge.seal_restore
#print axioms Charge.recover

end YMCS.Torus.WilsonLoop.Time
