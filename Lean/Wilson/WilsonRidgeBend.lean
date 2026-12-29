import WilsonRidgeNorm
/-!
# Symmetry across all interior lattice times
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Time
open scoped ComplexOrder
variable (C : Spatial N) (e : EvenBox N) (f : 1 ≤ β)


lemma ridge_word (u : ℤ) :
    ridge β k C u = Time.moment β k (mark C) (once ++ move u once) := by
  rw [ridge,pair,once_reverse]

lemma ridge_neg (u : ℤ) : ridge β k C (-u) = ridge β k C u := by
  rw [ridge_word,ridge_word,← moment_move _ _ _ u (once ++ move (-u) once),
    move_append,move_move,neg_add_cancel,move_zero,moment_comm]

lemma ridge_turn (u : ℤ) : ridge β k C ((N 2).val-u) = ridge β k C u := by
  rw [← ridge_neg _ u,ridge_eq,ridge_eq,Int.cast_sub,Int.cast_natCast,ZMod.natCast_self,
    zero_sub,Int.cast_neg]

lemma normAt_turn (u : ℤ) : normAt β k C ((N 2).val-u) = normAt β k C u := by
  rw [normAt,normAt,ridge_turn]

#print axioms ridge_neg
#print axioms ridge_turn
#print axioms normAt_turn
end YMCS.Torus.WilsonLoop.Profile
