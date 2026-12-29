import LoopTimeTileLinear
/-!
# Signed area-linear bounds for rectangles up to a full period in each direction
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

theorem area (n s : ℕ) (q : n ≤ (N i).val) (h : s ≤ (N j).val) :
    1 - (expectation β l (rectangle x i j n s).value).re ≤
      16*((n:ℝ)*s) * (2*Real.exp cost / β) := by
  obtain ⟨k,t⟩ := d i
  let c : Cut N := ⟨i,0,k,t⟩
  rw [start]
  have a := linear c d (by linarith : 1 ≤ β) (show j ≠ c.axis from Ne.symm y) l s n
    (q.trans_eq c.period_width)
  refine a.trans ?_
  have r := Bar.long d b g w (Ne.symm y) x s h
  rw [Bar.evaluate] at r
  rw [unit_row]
  refine (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 4*(n:ℝ))).trans_eq ?_
  ring

theorem area_even (n s : ℕ) (q : 2*n ≤ (N i).val) (h : 2*s ≤ (N j).val) :
    1 - (expectation β l (rectangle x i j (2*n) (2*s)).value).re ≤
      (2*(n:ℝ))*(2*(s:ℝ)) * (2*Real.exp cost / β) := by
  obtain ⟨k,t⟩ := d i
  let c : Cut N := ⟨i,0,k,t⟩
  rw [start]
  have m : (N i).val = c.width + c.width := c.period_width
  have a := linear_even c d (by linarith : 1 ≤ β) (show j ≠ c.axis from Ne.symm y)
    l (2*s) n (by omega)
  refine a.trans ?_
  have r := Bar.long_even d b g w (Ne.symm y) x s h
  rw [Bar.evaluate] at r
  rw [unit_row,mul_assoc (2*(n:ℝ)) (2*(s:ℝ))]
  exact mul_le_mul_of_nonneg_left r (by positivity)

end Tile

#print axioms Tile.area
#print axioms Tile.area_even

end YMCS.Torus.WilsonLoop.Time
