import LoopTimeTileShort
/-!
# An equal-time short-box moment controls every two-sided history across a temporal gap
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

variable {L : Strips.History (LengthChange.rect a b r s)}

def across (β : ℝ) (l : ℕ) (F : Plane.Links (LengthChange.rect a b r r) → ℂ)
    (L : Strips.History (LengthChange.rect a b r s)) :=
  expectation β l (fun U => F (slice (N:=LengthChange.rect a b r s) 0 U) * Layer.eval L U)

theorem bridge (e : EvenBox (LengthChange.rect a b r r))
    (d : EvenBox (LengthChange.rect a b s s))
    (p : 1 ≤ β) (l : ℕ) (h : Continuous F) (u : Strips.behind r L) :
    ‖across β l F L‖^2 ≤ lag β l F 0 * Strips.weight β l a b r s := by
  have v : 0 ≤ β := zero_le_one.trans p
  obtain ⟨g,c,z,y⟩ := Strips.back_test d β l u
  have t := test_cont h
  have m := Strips.schwarz v l t c
  have j : Strips.joinMean (LengthChange.count a b r s) β l (test F) g = across β l F L := by
    rw [Strips.joinMean,across]
    refine congrArg _ (funext fun U => ?_)
    rw [at_zero,z]
  rw [j] at m
  exact m.trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (Strips.square_nn v l t) y).trans (short_sq l e p h))
    (Strips.weight_pos v ..).le)

end Tile

#print axioms Tile.bridge

end YMCS.Torus.WilsonLoop.Time
