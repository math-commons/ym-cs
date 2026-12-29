import LoopTimeThermalSwap
/-!
# Matched thermal cubes and a single physical unit of time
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

namespace Bath
open InfiniteBox Rigid
open LengthChange (Port rect square)
open BoxControl (full unit cut fine)
open Five.Exterior.LimitRank (Fast pref)
variable {a b c d r s n t l m : ℕ} {w : Mesh 1} {μ z : ℝ} {P : Period → ℝ}

def step (w : Mesh 1) : ℤ := ↑(unit w * 3)
def cube (w : Mesh 1) (n : ℕ) := sheet w (large n) (large n)
def short (w : Mesh 1) (n : ℕ) := sheet w (large n) (3*n)
def bill (l n : ℕ) (w : Mesh 1) := fee l (large n) (3*n) (3*n+3) w

lemma unit_two (w : Mesh 1) : 2 ≤ unit w := by
  unfold BoxControl.unit Orbit.ticks LengthChange.slots LengthChange.side
  omega

lemma count_even (w : Mesh 1) (p : 0 < c) :
    ∃ m, (Chart.length (BoxControl.full w c)).val = endIndex m+1 := by
  have a : 2 ≤ unit w*c := le_trans (unit_two w) (Nat.le_mul_of_pos_right _ p)
  refine ⟨unit w*c-2,?_⟩
  rw [BoxControl.full_eq w p]
  change max 1 (2*(unit w*c)) = endIndex (unit w*c-2)+1
  unfold endIndex
  omega

lemma sheet_even (w : Mesh 1) (x : 0 < a) (y : 0 < c) : EvenBox (sheet w a c) := by
  intro i
  fin_cases i
  · exact count_even w x
  · exact count_even w x
  · exact count_even w y

lemma cube_even (w : Mesh 1) (n : ℕ) : EvenBox (cube w n) :=
  sheet_even w (by unfold large; omega) (by unfold large; omega)

lemma width (w : Mesh 1) (p : 0 < n) : (↑(cut w (3*n)+1):ℤ) = n*step w := by
  rw [BoxControl.cut_eq w (by omega : 0 < 3*n)]
  unfold step
  push_cast
  ring

lemma width_next (w : Mesh 1) (n : ℕ) : (↑(cut w (3*n+3)+1):ℤ) = n*step w + step w := by
  rw [BoxControl.cut_eq w (by omega : 0 < 3*n+3)]
  unfold step
  push_cast
  ring

lemma period_count (w : Mesh 1) (n : ℕ) :
    ((cube w n 2).val:ℤ) = (6*n+2)*step w := by
  have y := LengthChange.count (BoxControl.full w (large n)) (BoxControl.full w (large n))
    (cut w (large n)) (cut w (large n))
  change (cube w n 2).val = _ at y
  rw [y,show cut w (large n)+1+cut w (large n)+1 =
    cut w (large n)+1+(cut w (large n)+1) by omega,
    BoxControl.cut_eq w (by unfold large; omega : 0 < large n)]
  unfold large step
  push_cast
  ring

lemma cut_size (w : Mesh 1) (p : 0 < n) : cut w (large n) =
    cut w (3*n)+1 + (cut w (3*n)+1 + cut w (3*n+3)) := by
  have h := Padding.cut_sum w (by omega : 0 < 3*n) (show 3*n < 3*n+3*n by omega)
  have g := Padding.cut_sum w (by omega : 0 < 3*n+3) (show 3*n+3 < large n by unfold large;omega)
  rw [show 3*n+3*n-3*n = 3*n by omega] at h
  rw [show large n-(3*n+3)=3*n+3*n by unfold large;omega] at g
  omega

end Bath

#print axioms Bath.unit_two
#print axioms Bath.count_even
#print axioms Bath.sheet_even
#print axioms Bath.cube_even
#print axioms Bath.width
#print axioms Bath.width_next
#print axioms Bath.period_count
#print axioms Bath.cut_size

end YMCS.Torus.WilsonLoop.Time
