import MicroInterior
/-!
# One complex disk for both time lengths throughout a thermal band
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb
namespace Micro
variable {z : ℂ} {f : ℂ → ℂ} {R t : ℝ}

def unit (c : ℝ) := 1 / (192 * exp c)
def reach (c : ℝ) (n m j : ℕ) := base j * (unit c / size n m j)

lemma unit_pos (c : ℝ) : 0 < unit c := by unfold unit; positivity

lemma reach_pos (c : ℝ) (n m j : ℕ) : 0 < reach c n m j :=
  mul_pos (base_pos _) (div_pos (unit_pos _) (size_pos _ _ _))

lemma price_id (N : Shape) (β c : ℝ) :
    radius β c (univ : Finset (Place N)).card =
      β / (96 * exp c * BulkFree.volume N) := by
  have e : 1 ≤ (Fintype.card (Place N):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Mirror.Perturb.radius,Mirror.Perturb.relative,card_univ,max_eq_right e]
  simp only [Place,Axis,BulkFree.volume,Fintype.card_prod,Fintype.card_fin]
  push_cast
  ring

lemma fits (h : PeriodBand j β) (c : ℝ)
    (w : BulkFree.volume N ≤ 2 * size n m j) :
    reach c n m j ≤ radius β c (univ : Finset (Place N)).card := by
  have a := base_pos j
  have b := size_pos n m j
  have u : 0 < BulkFree.volume N := by
    unfold BulkFree.volume
    exact_mod_cast Fintype.card_pos (α:=Site N)
  rw [price_id,reach,unit]
  calc
    _ = base j / (96 * exp c * (2 * size n m j)) := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right h.1 (by positivity)).trans
      (div_le_div_of_nonneg_left h.pos.le (by positivity)
        (mul_le_mul_of_nonneg_left w (by positivity)))

lemma fits_one (h : PeriodBand j β) (c : ℝ) (n m : ℕ) :
    reach c n m j ≤ radius β c (univ : Finset (Place (unitBox n m j 1))).card :=
  fits h c (show size n m j ≤ 2 * size n m j by linarith [size_pos n m j])

lemma fits_two (h : PeriodBand j β) (c : ℝ) (n m : ℕ) :
    reach c n m j ≤ radius β c (univ : Finset (Place (unitBox n m j 2))).card :=
  fits h c (copies (regularGrid m) n (j+1)).le

#print axioms reach_pos
#print axioms price_id
#print axioms fits_one
#print axioms fits_two

end Micro

end YMCS.Marked.FiniteLevel.Flow
