import LoopMarkedRodPass
/-!
# A discrete ordered hard-core bound with no continuous flow hypothesis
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

include t in
theorem Budget.major (h : P ⊆ J) : Major p (Panel.factor d) s d debt P := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases x : P = ∅
    · rw [x]
      exact start p s d debt
    obtain ⟨j,g,c⟩ := exists_max_image P level (nonempty_iff_ne_empty.mpr x)
    have y : P.erase j ⊆ J := (erase_subset j P).trans h
    have l : P.erase j ⊆ round J level j :=
      fun i u => mem_filter.mpr ⟨y u,c i (mem_of_mem_erase u)⟩
    have a := ih (P.erase j) (erase_ssubset g) y
    simpa only [insert_erase g] using a.next _ j t y (h g) (notMem_erase _ _) l

include t in
theorem Budget.all (h : Q ⊆ J) :
    ‖process p (Panel.factor d) s Q U‖ ≤
      Real.exp (∑ i ∈ J, debt i) := by
  have g := t.major p J le_rfl
  have w := t.cap_union (∅ : Finset (Fin m)) U J le_rfl
  simpa [cap,fee,footprint] using ((g Q h (∅ ∪ U)).trans w)

#print axioms Budget.major
#print axioms Budget.all
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

