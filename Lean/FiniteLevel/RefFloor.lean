import RefHankel
/-!
# Positive rectangle denominators at fixed level without a small physical length assumption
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

namespace Reference
open Vacuum.Forest
variable {i j : Axis} {m n l s : ℕ} {β : ℝ}


def R (N : Shape) (β : ℝ) (l : ℕ) (i j : Axis) (n m : ℕ) :=
  Tile.row β l i j m N n

theorem turn : R N β l i j n m = R N β l j i m n := by
  unfold R Tile.row
  rw [show (rectangle (0:Site N) i j n m).value =
    (rectangle (0:Site N) j i m n).value from funext (fun U => Tile.flip i j m U 0 n)]

theorem elongate (d : EvenBox N) (b : 1 ≤ β) (p : i ≠ j) (l s : ℕ)
    (h : 2*n ≤ (N i).val) : R N β l i j 1 s ^ (2*n) ≤ R N β l i j (2*n) s := by
  obtain ⟨k,t⟩ := d i
  let c : Cut N := ⟨i,0,k,t⟩
  have hc : (N i).val = c.width + c.width := c.period_width
  exact lower c d b (show j ≠ c.axis from p.symm) l s n (by omega)

theorem area_floor (d : EvenBox N) (b : 1 ≤ β) (p : i ≠ j) (l : ℕ)
    (h : 2*n ≤ (N i).val) (g : 2*m ≤ (N j).val) :
    R N β l i j 1 1 ^ (2*m*(2*n)) ≤ R N β l i j (2*n) (2*m) := by
  have u := elongate d b p.symm l 1 g
  rw [turn (i:=j) (j:=i) (m:=1) (n:=1), turn (i:=j) (j:=i) (m:=1) (n:=2*m)] at u
  rw [pow_mul]
  refine (pow_le_pow_left₀ ?_ u (2*n)).trans (elongate d b p l (2*m) h)
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

variable {D : ℝ}

theorem funded_floor (d : EvenBox N) (b : 4 ≤ β) (p : i ≠ j) (l : ℕ)
    (a : Prices 1 D) (v : Real.log β ≤ LocalDet.BulkFree.volume N)
    (w : 2*Real.exp (Mirror.fee l D) < β)
    (h : 2*n ≤ (N i).val) (g : 2*m ≤ (N j).val) :
    0 < (1-2*Real.exp (Mirror.fee l D)/β)^(2*m*(2*n)) ∧
      (1-2*Real.exp (Mirror.fee l D)/β)^(2*m*(2*n)) ≤ R N β l i j (2*n) (2*m) := by
  have z := Bar.initial d b a (Mirror.fund a (l:ℤ) v) p.symm
  have c : 0 < 1-2*Real.exp (Mirror.fee l D)/β :=
    sub_pos.mpr ((div_lt_one (by linarith : 0 < β)).mpr w)
  refine ⟨pow_pos c _, (pow_le_pow_left₀ c.le ?_ _).trans
    (area_floor d (by linarith) p l h g)⟩
  rw [R,Tile.unit_row]
  linarith

#print axioms elongate
#print axioms area_floor
#print axioms funded_floor

end Reference
end YMCS.Torus.WilsonLoop.Time
