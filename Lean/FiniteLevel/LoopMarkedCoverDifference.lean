import LoopMarkedCoverRemainder
/-!
# A normalized leading amplitude stays close to the empty contraction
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
variable {s J d level debt} (t : Budget p (Panel.factor d) s J d level debt)

lemma clear_cap : cap s d debt P ∅ = Real.exp (∑ j ∈ P, debt j) := by
  simp [cap,fee,footprint]

lemma clear_base : process p a s ∅ ∅ = p.fn 1 := by
  simp [process,exact_node,Square.key_empty,
    show (atom (0:Fin m →₀ ℕ) 1 : Series (Fin m)) = 1 by
      rw [atom,← AddMonoidAlgebra.one_def,UniformSpace.Completion.coe_one],Panel.blank]

include t in
theorem Budget.deviation (h : P ⊆ J) :
    ‖process p (Panel.factor d) s P ∅ - p.fn 1‖ ≤
      Real.exp (∑ j ∈ P, debt j)-1 := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases x : P = ∅
    · simp [x,clear_base]
    obtain ⟨j,g,c⟩ := exists_max_image P level (nonempty_iff_ne_empty.mpr x)
    have y : P.erase j ⊆ J := (erase_subset j P).trans h
    have l : P.erase j ⊆ round J level j :=
      fun i u => mem_filter.mpr ⟨y u,c i (mem_of_mem_erase u)⟩
    have a := ih (P.erase j) (erase_ssubset g) y
    have b := (t.major p _ y).ticket ∅ _ (P.erase j) j t y le_rfl (h g) (notMem_erase _ _) l
    rw [insert_erase g,clear_cap,show fee s debt ∅ j = debt j by simp [fee,footprint]] at b
    refine (norm_sub_le_norm_sub_add_norm_sub _ (process p (Panel.factor d) s (P.erase j) ∅)
      _).trans ((add_le_add b a).trans ?_)
    rw [← add_sum_erase P debt g,Real.exp_add]
    have v := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (debt j))
      (Real.exp_pos (∑ i ∈ P.erase j, debt i)).le
    linarith only [v]

#print axioms clear_cap
#print axioms clear_base
#print axioms Budget.deviation
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

