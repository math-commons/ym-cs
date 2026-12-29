import LoopMarkedRodMajor
/-!
# Quantitative deletion of an arbitrary earlier subfamily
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
variable {p a s J d level debt} (b : Budget p a s J d level debt) (h : P ⊆ J)
    (g : Major p a s d debt P) (q : Q ⊆ P)

include b h g q in
lemma Major.erase_one (x : i ∉ Q) (y : i ∈ J) :
    ‖process p a s (insert i Q) U - process p a s Q U‖ ≤
      5*(s i).cost * cap s d debt P U := by
  rw [step _ _ _ _ _ _ x]
  have k := g.insertion U P Q i b h q
  have z := second _ _ _ (g Q q U) k (s i).trace (b.small i y)
  have e := plain _ _ _ (g Q q U) k (s i).trace
  have f := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (b.small i y) (s i).nn) (cap_pos U s P d debt).le
  exact z.trans (by linarith only [e,f])

include b h g in
lemma Major.erase (A : Finset ι) (sub : Q ∪ A ⊆ P) (apart : Disjoint Q A) :
    ‖process p a s (Q ∪ A) U - process p a s Q U‖ ≤
      5*(∑ j ∈ A, (s j).cost) * cap s d debt P U := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert j A y ih =>
    rw [union_insert] at sub ⊢
    obtain ⟨u,v⟩ := insert_subset_iff.mp sub
    obtain ⟨x,z⟩ := Finset.disjoint_insert_right.mp apart
    have k := g.erase_one U P (Q ∪ A) j b h v (by simp [x,y]) (h u)
    rw [sum_insert y]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (process p a s (Q ∪ A) U) _).trans
      ((add_le_add k (ih v z)).trans (by apply le_of_eq; ring))

#print axioms Major.erase_one
#print axioms Major.erase
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

