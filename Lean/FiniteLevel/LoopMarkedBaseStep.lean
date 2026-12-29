import LoopMarkedBaseClear
/-!
# The one-packet increment and the credited extension of the majorant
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

variable {B : ℝ}
variable {p a s J d level debt} (b : Budget p a s J d level debt) (h : P ⊆ J)
    (g : Advanced p a s d debt B P) (q : Q ⊆ P)

include b h g q in
theorem Advanced.ticket (y : i ∈ J) (z : i ∉ Q) (t : P ⊆ round J level i) :
    ‖process p a s (insert i Q) U - process p a s Q U‖ ≤
      fee s debt U i * rebated s d debt B P U := by
  rw [step _ _ _ _ _ _ z,fee]
  have k := g.insertion U P Q i b h q
  have f := second _ _ _ (g Q q U) k (s i).trace (b.small i y)
  have u := plain _ _ _ (g Q q U) k (s i).trace
  have w := (rebate_pos U s P d debt B).le
  split
  next j =>
    rw [add_zero]
    rcases b.paid i y with r|⟨k,r⟩
    · exact f.trans ((add_le_add u le_rfl).trans
        (le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_right r w)))
    have a := g.bracket U P Q i b h q k j
    have c := (s i).nn
    have v := mul_le_mul_of_nonneg_left
      (impact_mono (s:=s) _ _ i (q.trans t)) (show 0 ≤ 10*(s i).cost by positivity)
    exact f.trans ((add_le_add (a.trans (mul_le_mul_of_nonneg_right v w)) le_rfl).trans
      (le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_right r w)))
  next _ =>
    have l := mul_le_mul_of_nonneg_right (b.floor i y) w
    exact f.trans ((add_le_add u l).trans (by apply le_of_eq; ring))

include b h g in
theorem Advanced.next (y : i ∈ J) (z : i ∉ P) (t : P ⊆ round J level i) :
    Advanced p a s d debt B (insert i P) := by
  intro R sub U
  by_cases r : i ∈ R
  · have v : R.erase i ⊆ P := by
      intro j q
      exact (mem_insert.mp (sub (mem_of_mem_erase q))).resolve_left (mem_erase.mp q).1
    have k := g.ticket U P (R.erase i) i b h v y (notMem_erase _ _) t
    rw [insert_erase r] at k
    rw [rebate_next U s P i d debt B z]
    refine (norm_le_norm_sub_add _ (process p a s (R.erase i) U)).trans ?_
    have d₀ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (fee s debt U i))
      (rebate_pos U s P d debt B).le
    rw [add_mul,one_mul] at d₀
    exact (add_le_add k (g _ v U)).trans d₀
  have u : R ⊆ P := by
    intro j hj
    exact (mem_insert.mp (sub hj)).resolve_left (by intro e; exact r (e ▸ hj))
  exact (g R u U).trans (b.rebate_mono U (insert i P) P (insert_subset_iff.mpr ⟨y,h⟩)
    (subset_insert i P))

#print axioms Advanced.ticket
#print axioms Advanced.next
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

