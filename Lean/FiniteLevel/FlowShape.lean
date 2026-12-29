import FlowChart
/-!
# Lower volume control uniform over each coupling window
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

open SiteCut.Detour.Sharp

lemma base_top : Tendsto base atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop (by norm_num)

lemma size_pos (n m j : ℕ) : 0 < size n m j := by
  unfold size volume BulkFree.volume
  exact_mod_cast Fintype.card_pos (α:=Site _)

lemma side_ge (n m j i : ℕ) :
    1/4*(2*base j) ≤ ((unitBox n m j i 2).val:ℝ) := by
  change _ ≤ (((regularGrid m).side (j+1) i).val:ℝ)
  simp only [FiveBox.Schedule.side,FiveBox.Schedule.count,regularGrid,pow_succ,base]
  change _ ≤ (↑(max 1 i * (4 * (m+1) * (2^j * 2)) : ℕ) : ℝ)
  push_cast
  have w : (1:ℝ) ≤ max 1 (i:ℝ) := le_max_left _ _
  have b : 1 ≤ (m:ℝ)+1 := by simp
  have e := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le w b)
    (show 0 ≤ (2:ℝ)^j by positivity)
  linarith only [e]

lemma size_top (n m : ℕ) : Tendsto (size n m) atTop atTop := by
  have u := (base_top.const_mul_atTop (by norm_num : (0:ℝ)<2)).const_mul_atTop
    (by norm_num : (0:ℝ)<1/4)
  exact tendsto_atTop_mono (fun j => (side_ge n m j 1).trans (axis_volume _ _)) u

def suitable (N : Shape) (j : ℕ) : Prop :=
  EvenBox N ∧ 4 ≤ base j ∧ log (2*base j) ≤ BulkFree.volume N

theorem sizing (n m i : ℕ) : ∀ᶠ j in atTop, suitable (unitBox n m j i) j := by
  have e := (tendsto_add_atTop_nat 1).eventually
    ((regularGrid m).eventually_even (grid_even m) (panel n i))
  exact e.and ((base_top.eventually (eventually_ge_atTop 4)).and
    (physical (W:=fun j => unitBox n m j i) 2 (base_top.const_mul_atTop
      (by norm_num : (0:ℝ)<2)) (by norm_num : (0:ℝ)<1/4)
        (Eventually.of_forall fun j => side_ge n m j i)))

#print axioms size_pos
#print axioms side_ge
#print axioms size_top
#print axioms sizing

end YMCS.Marked.FiniteLevel.Flow
