import LoopTimeTileLag
import LoopTimePortBound
import StripHistory
import StripRatio
/-!
# A reflected short-box test costs at most its equal-time second moment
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

open YMCS.Marked.FiniteLevel.Flow
open LengthChange (Port)
variable {a b r : ℕ}
variable {F : Plane.Links (LengthChange.rect a b r r) → ℂ}

def test (F : Plane.Links (LengthChange.rect a b r r) → ℂ) (x : Port a b r) := F (x.1 0)

lemma test_cont (u : Continuous F) : Continuous (test F) := u.comp (show Continuous (fun x : Port a b r => x.1 0) by fun_prop)

lemma at_zero (F : Plane.Links (LengthChange.rect a b r r) → ℂ) (U : Field (LengthChange.rect a b r s)) :
    test F (LengthChange.front (N:=LengthChange.rect a b r s) (LengthChange.count a b r s) U) =
      F (slice (N:=LengthChange.rect a b r s) 0 U) := by
  change F (Plane.links (N:=LengthChange.rect a b r s) (LengthChange.count a b r s) U 0) = _
  rw [Bath.clock_short]
  simp

lemma short_sq (l : ℕ) (d : EvenBox (LengthChange.rect a b r r)) (p : 1 ≤ β) (u : Continuous F) :
    LengthChange.square (LengthChange.count a b r r) β l (test F) ≤ lag β l F 0 := by
  rw [Padding.square_identify _ _ _ _ _ (at_zero F)]
  refine le_trans (le_of_eq ?_) (lag_one l d p u)
  rw [XJ.innerRP,← stationary β l (1:Stamp (LengthChange.rect a b r r))
    (F:=fun U => F (slice 0 U) * conj (F (slice 0 (LinkRP.reflectField U)))) ?_]
  · simp only [link_mirror,slice_shift,neg_zero,zero_sub,neg_add_cancel,zero_add,
      lag,Nat.cast_one,mul_comm]
  simp only [link_mirror]
  exact (u.comp (slice_cont _)).mul (Complex.continuous_conj.comp (u.comp (slice_cont _)))

end Tile

#print axioms Tile.test_cont
#print axioms Tile.at_zero
#print axioms Tile.short_sq

end YMCS.Torus.WilsonLoop.Time
