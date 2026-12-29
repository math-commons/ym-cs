import LoopMarkedRadiusIdentity
/-!
# Chronological telescoping with a common final majorant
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

lemma chronological (g : Finset ι → ℂ) (rate : ι → ℝ) (price : ℝ)
    (lvl : ι → ℕ) (S : Finset ι) (h : P ⊆ S)
    (pay : ∀ i ∈ S, ∀ Q ⊆ round S lvl i, i ∉ Q →
      ‖g (insert i Q) - g Q‖ ≤ rate i * price) :
    ‖g P - g ∅‖ ≤ (∑ j ∈ P, rate j) * price := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases x : P = ∅
    · simp [x]
    obtain ⟨j,u,c⟩ := exists_max_image P lvl (nonempty_iff_ne_empty.mpr x)
    have y : P.erase j ⊆ S := (erase_subset j P).trans h
    have l : P.erase j ⊆ round S lvl j :=
      fun i v => mem_filter.mpr ⟨y v,c i (mem_of_mem_erase v)⟩
    have a := ih (P.erase j) (erase_ssubset u) y
    have b := pay j (h u) (P.erase j) l (notMem_erase _ _)
    rw [insert_erase u] at b
    refine (norm_sub_le_norm_sub_add_norm_sub _ (g (P.erase j)) _).trans
      ((add_le_add b a).trans ?_)
    rw [← add_sum_erase P rate u,add_mul]

include t in
theorem Budget.fixed_ticket (x : i ∈ J) (q : Q ⊆ round J level i) (z : i ∉ Q) :
    ‖process p (Panel.factor d) s (insert i Q) U - process p (Panel.factor d) s Q U‖ ≤
      fee s debt U i * Real.exp (∑ j ∈ J, debt j) := by
  have y : Q ⊆ J := q.trans (filter_subset _ J)
  have b := (t.major p Q y).ticket U Q Q i t y le_rfl x z q
  have a := t.cap_union ∅ U J (Subset.rfl)
  rw [empty_union,clear_cap] at a
  exact b.trans (mul_le_mul_of_nonneg_left ((t.cap_mono U J Q (Subset.rfl) y).trans a)
    (t.fee_nn U i x))

#print axioms chronological
#print axioms Budget.fixed_ticket
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

