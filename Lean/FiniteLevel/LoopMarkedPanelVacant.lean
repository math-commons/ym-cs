import LoopMarkedPanelBlocked
/-!
# Squarefree coefficients after fixing prescribed contacts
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
namespace Panel
open Ink
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (p : Rule n) (a : ℂ) (e : Fin m → Fin n × Color × Color)
    (U : Finset (Fin m)) (D : Fin n → Block) (F : Series (Fin m))
    (j : Fin m) (z : ℂ)
open NormedSpace
variable (V : Finset (Fin m))

lemma key_le : Square.key U ≤ Square.key V ↔ U ⊆ V := by
  constructor
  · intro h i hi
    have y := h i
    by_contra z
    simp [Square.key_at,hi,z] at y
  intro h i
  by_cases x : i ∈ U
  · simp [Square.key_at,x,h x]
  simp [Square.key_at,x]

lemma key_less : Square.key V - Square.key U = Square.key (V \ U) := by
  ext i
  by_cases x : i ∈ U <;> by_cases y : i ∈ V <;> simp [Square.key_at,x,y]

lemma fixed_entries :
    entry (Square.key V) (atom (Square.key U) 1 * F) =
      if U ⊆ V then entry (Square.key (V \ U)) F else 0 := by
  rw [High.atom_part,key_less,one_mul]
  simp only [key_le]

theorem vacant :
    decode p a e D (atom (Square.key U) 1 * F) =
      ∑ V : Finset (Fin m) with Disjoint U V,
        weighted p a e (U ∪ V) D * entry (Square.key V) F := by
  rw [decode,collect_eval]
  simp_rw [fixed_entries,mul_ite_zero,← sum_filter]
  symm
  refine sum_bij (fun V _ => U ∪ V) ?_ ?_ ?_ ?_
  · intro V _
    simp
  · intro V h W y r
    have x := congrArg (fun S => S \ U) r
    simpa [(mem_filter.mp h).2.symm.sdiff_eq_left, (mem_filter.mp y).2.symm.sdiff_eq_left,
      union_sdiff_distrib] using x
  · intro V h
    exact ⟨V \ U,by simp [Finset.disjoint_left]; grind,union_sdiff_of_subset (mem_filter.mp h).2⟩
  intro V h
  simp [union_sdiff_distrib,(mem_filter.mp h).2.symm.sdiff_eq_left]

#print axioms key_le
#print axioms key_less
#print axioms fixed_entries
#print axioms vacant
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

