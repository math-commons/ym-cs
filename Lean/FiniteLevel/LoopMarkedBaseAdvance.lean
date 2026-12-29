import LoopMarkedBaseInitial
/-!
# The deviation from a nonempty background is priced only by later packets
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable

open scoped Matrix.Norms.L2Operator
open Matrix
namespace Rod
open Ink (slot)
open Panel
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (p : Rule n) (a : ℂ) (e : Fin m → Fin n × Color × Color)
    (U V : Finset (Fin m)) (F G H : Series (Fin m))
open NormedSpace
variable {e} {ι : Type} (s : ι → Piece e) (P Q : Finset ι) (i : ι)
variable (J : Finset ι) (d : ℕ+) (level : ι → ℕ) (debt : ι → ℝ)

variable {Y : Finset ι} {s J d level debt} (t : Budget p (Panel.factor d) s J d level debt)
    (base₀ : Initial p s J Y d level)

include t base₀ in
theorem Initial.advance (h : P ⊆ J) (z : Y ⊆ P) :
    Advanced p (Panel.factor d) s d debt (∑ i ∈ Y, debt i) P ∧
    ‖process p (Panel.factor d) s P ∅ - process p (Panel.factor d) s Y ∅‖ ≤
      Real.exp ((∑ j ∈ P, debt j)-(∑ i ∈ Y, debt i))-1 := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases x : P = Y
    · subst P
      exact ⟨base₀.advanced p,by simp⟩
    have ne : P.Nonempty := nonempty_iff_ne_empty.mpr (by
      intro f
      have w : P ⊆ Y := by rw [f]; exact empty_subset _
      exact x (Subset.antisymm w z))
    obtain ⟨j,g,c⟩ := exists_max_image P level ne
    have nh : j ∉ Y := by
      intro a
      apply x
      exact Subset.antisymm (fun k w => base₀.only k (h w) (Nat.eq_zero_of_le_zero
        ((c _ w).trans (base₀.zero j a).le))) z
    have r : Y ⊆ P.erase j := fun k w =>
      mem_erase.mpr ⟨fun e => nh (e ▸ w),z w⟩
    have y : P.erase j ⊆ J := (erase_subset j P).trans h
    have l : P.erase j ⊆ round J level j :=
      fun i u => mem_filter.mpr ⟨y u,c i (mem_of_mem_erase u)⟩
    obtain ⟨a,v⟩ := ih (P.erase j) (erase_ssubset g) y r
    constructor
    · simpa only [insert_erase g] using a.next _ j t y (h g) (notMem_erase _ _) l
    have b := a.ticket ∅ _ (P.erase j) j t y le_rfl (h g) (notMem_erase _ _) l
    rw [insert_erase g,rebate_empty,show fee s debt ∅ j = debt j by simp [fee,footprint]] at b
    refine (norm_sub_le_norm_sub_add_norm_sub _ (process p (Panel.factor d) s (P.erase j) ∅)
      _).trans ((add_le_add b v).trans ?_)
    rw [← add_sum_erase P debt g,add_sub_assoc,Real.exp_add]
    have w := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (debt j))
      (Real.exp_pos ((∑ i ∈ P.erase j, debt i) - ∑ i ∈ Y, debt i)).le
    linarith only [w]

#print axioms Initial.advance
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

