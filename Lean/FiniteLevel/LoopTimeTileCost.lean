import LoopTimeTileWinding
/-!
# Linear cost of a transverse strip through a whole winding period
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

include d b g w y
theorem strip (s : ℕ) (h : s ≤ (N j).val) :
    2 * (1 - (expectation β l (rectangle x i j (N i).val s).value).re) ≤
      16 * Real.exp cost * ((N i).val * (s:ℝ) / β) := by
  obtain ⟨r,t⟩ := d i
  let c : Cut N := ⟨i,0,r,t⟩
  have u : (N i).val = 2*c.width := c.period_width.trans (two_mul _).symm
  rw [start,u]
  have a := linear_even c d (by linarith : 1 ≤ β) (show j ≠ c.axis from Ne.symm y)
    l s c.width le_rfl
  have m := Bar.long d b g w (Ne.symm y) x s h
  rw [Bar.evaluate] at m
  dsimp only at a
  rw [unit_row] at a
  refine (mul_le_mul_of_nonneg_left
    (a.trans (mul_le_mul_of_nonneg_left m (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  push_cast
  ring

theorem step_price :
    2 * (1 - (expectation β l (rectangle x i j (N i).val 1).value).re) ≤
      4 * Real.exp cost * ((N i).val / β) := by
  obtain ⟨r,t⟩ := d i
  let c : Cut N := ⟨i,0,r,t⟩
  have u : (N i).val = 2*c.width := c.period_width.trans (two_mul _).symm
  rw [u]
  refine (mul_le_mul_of_nonneg_left (Bar.long_even d b g w y x c.width u.symm.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  push_cast
  ring

end Tile

#print axioms Tile.strip
#print axioms Tile.step_price

end YMCS.Torus.WilsonLoop.Time
