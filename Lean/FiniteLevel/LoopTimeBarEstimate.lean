import LoopTimeTileArm
/-!
# Linear signed Wilson defect for a long rectangle of width one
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

namespace Bar
variable {i j k : Axis} {c : Cut N} {m n l : ℕ} {β : ℝ}

open Vacuum.Forest
variable {D cost : ℝ} (d : EvenBox N) (b : 4 ≤ β) (g : Prices 1 D)
    (w : Mirror.Funded N β l D cost) (y : i ≠ j) (x : Site N)

lemma evaluate (i j : Axis) (x : Site N) (n : ℕ) :
    (expectation β l (rectangle x i j n 1).value).re = row β l i j N n := by
  rw [Tile.narrow,start]

include d b g w y

theorem long (n : ℕ) (q : n ≤ (N i).val) :
    1 - (expectation β l (rectangle x i j n 1).value).re ≤
      4*(n:ℝ) * (2*Real.exp cost / β) := by
  obtain ⟨k,t⟩ := d i
  let c : Cut N := ⟨i,0,k,t⟩
  rw [evaluate]
  have a := linear c d (by linarith : 1 ≤ β) (show j ≠ c.axis from Ne.symm y) l n
    (q.trans_eq c.period_width)
  exact a.trans (mul_le_mul_of_nonneg_left (initial d b g w y) (by positivity))

theorem long_even (n : ℕ) (q : 2*n ≤ (N i).val) :
    1 - (expectation β l (rectangle x i j (2*n) 1).value).re ≤
      2*(n:ℝ) * (2*Real.exp cost / β) := by
  obtain ⟨k,t⟩ := d i
  let c : Cut N := ⟨i,0,k,t⟩
  rw [evaluate]
  have h : (N i).val = c.width + c.width := c.period_width
  have a := linear_even c d (by linarith : 1 ≤ β) (show j ≠ c.axis from Ne.symm y) l n (by omega)
  exact a.trans (mul_le_mul_of_nonneg_left (initial d b g w y) (by positivity))

end Bar

#print axioms Bar.evaluate
#print axioms Bar.long
#print axioms Bar.long_even

end YMCS.Torus.WilsonLoop.Time
