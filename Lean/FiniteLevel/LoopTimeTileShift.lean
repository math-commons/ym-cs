import LoopTimeTileCost
/-!
# Uniform estimates with arbitrary bounded coplanar spectators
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

open Vacuum.Forest
variable {D cost : ℝ} (d : EvenBox N) (b : 4 ≤ β) (g : Prices 1 D)
    (w : Mirror.Funded N β l D cost) (y : i ≠ j) (x : Site N)

def variation (β : ℝ) (l : ℕ) (F H : Field N → ℂ) :=
  max (‖expectation β l (fun U => F U * H U)‖^2)
    ‖expectation β l (fun U => (F U)^2 * H U)‖

variable (a : i ≠ k) (t : j ≠ k) {H : Field N → ℂ}
    (h : On k x H) (p : Continuous H) (q : ∀ U, ‖H U‖ ≤ 1)
include d b a t h p q

lemma compare (l : ℕ) (s : ℕ) :
    variation β l (jump i j x s) H ≤
      2 * (1 - (expectation β l (rectangle x i j (N i).val s).value).re) := by
  apply max_le_iff.mpr
  exact weighted d (by linarith : 1 ≤ β) l (jump_on a t x s) h (rectangle_on a t x _ s)
    (jump_cont i j x s) p q (jump_sq i j x s)

include g w y
theorem shift (s : ℕ) (e : s ≤ (N j).val) :
    variation β l (jump i j x s) H ≤
      16 * Real.exp cost * ((N i).val * (s:ℝ) / β) :=
  (compare d b x a t h p q l s).trans (strip d b g w y x s e)

theorem tick :
    variation β l (jump i j x 1) H ≤ 4 * Real.exp cost * ((N i).val / β) :=
  (compare d b x a t h p q l 1).trans (step_price d b g w y x)

end Tile

#print axioms Tile.compare
#print axioms Tile.shift
#print axioms Tile.tick

end YMCS.Torus.WilsonLoop.Time
