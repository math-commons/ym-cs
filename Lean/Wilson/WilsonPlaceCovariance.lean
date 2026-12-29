import WilsonPlaceBase
/-!
# Simultaneous spatial translation covariance, including arbitrary time lags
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

open Bridge Time YMCS.Marked
open scoped ComplexOrder
variable {a' : ℕ} {y x v : Plane.Base N}


lemma slide_commutes (w z : Site N) (U : Field N) :
    Rigid.slide w (Rigid.slide z U) = Rigid.slide z (Rigid.slide w U) := by
  funext a
  simp [Rigid.slide,Rigid.addr,add_right_comm]

lemma slide_insertion (v x : Plane.Base N) (a : ℕ) (u : Stamp N) (U : Field N) :
    (insertion (atPlace x a) u).fn (Rigid.slide (Plane.join v 0) U) =
    (insertion (atPlace (x+v) a) u).fn U := by
  rw [← zero_add u,← shifted_value,← shifted_value,insertion_zero,insertion_zero,shiftBy,
    slide_commutes,slide_place]

lemma move_across (v x y : Plane.Base N) (u : ℤ) :
    across β k (atPlace (x+v) a) (atPlace (y+v) a') u =
      across β k (atPlace x a) (atPlace y a') u := by
  have m := slide_law β k (Plane.join v 0)
    ((atPlace y a').continuous.mul (insertion (atPlace x a) (u:Stamp N)).cont)
  rw [across,across,at_mean,at_mean]
  congr 1
  simp only [Pi.mul_apply,slide_place,slide_insertion] at m
  exact m

lemma displacement (x y : Plane.Base N) (u : ℤ) :
    across β k (atPlace x a) (atPlace y a') u =
      across β k (atPlace (x-y) a) (boxSquare N a') u := by
  simpa only [← sub_eq_add_neg,sub_self,place_origin] using
    (move_across (β:=β) (k:=k) (a:=a) (a':=a') (-y) x y u).symm

theorem normAt_placed (e : EvenBox N) (d : 1 ≤ β) (x : Plane.Base N) (u : ℤ) :
    normAt β k (atPlace x a) u = normAt β k (boxSquare N a) u := by
  rw [← across_re e d,← across_re e d (boxSquare _ _),displacement,sub_self,place_origin]

#print axioms slide_commutes
#print axioms slide_insertion
#print axioms move_across
#print axioms displacement
#print axioms normAt_placed
end YMCS.Torus.WilsonLoop.Profile
