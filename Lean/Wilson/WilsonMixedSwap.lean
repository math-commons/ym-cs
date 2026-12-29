import WilsonMixedFamily
/-!
# Swapping contour labels and the direction of translation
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

open Forest.Fold (roomier)
variable {θ t s : ℝ} {l : ℕ+} {h j : ℕ}

open Time YMCS.Marked
open scoped ComplexOrder
variable (e : EvenBox N) (f : 1 ≤ β) (C : ℕ → Spatial N)
    {A : Type} [Fintype A] (L : A → ℕ) (x : A → ℤ)


lemma across_moment (i j : ℕ) (u : ℤ) :
    across β k (C i) (C j) u =
      Time.moment β k C (tagged j ++ move u (tagged i)) /
      (shapeMean β k (C i).toContour * shapeMean β k (C j).toContour) := by
  have r := anti (β:=β) (k:=k) C i j u 0
  rw [move_zero,pair,tagged_reverse,add_zero] at r
  rw [across,r]

lemma across_neg (i j : ℕ) (u : ℤ) :
    across β k (C i) (C j) (-u) = across β k (C j) (C i) u := by
  rw [across_moment,across_moment,← moment_move _ _ _ u (tagged j ++ move (-u) (tagged i)),
    move_append,move_move,neg_add_cancel,move_zero,moment_comm,mul_comm]

theorem across_turn (i j : ℕ) (u : ℤ) :
    across β k (C i) (C j) ((N 2).val-u) = across β k (C j) (C i) u := by
  rw [← across_neg C i j u,across,across,Int.cast_sub,Int.cast_natCast,ZMod.natCast_self,
    zero_sub,Int.cast_neg]

#print axioms across_moment
#print axioms across_neg
#print axioms across_turn
end YMCS.Torus.WilsonLoop.Profile
