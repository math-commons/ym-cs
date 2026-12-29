import LoopMarkedRodBracket
/-!
# Paying a new activity with the chronological clearing budget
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

lemma Budget.floor (b : Budget p a s J d level debt) (x : i ∈ J) :
    3*‖(s i).scalar‖*(s i).cost ≤ debt i := by
  have n := (s i).nn
  have l := impact_nn s (round J level i) i
  rcases b.paid i x with r|r
  · exact (le_add_of_nonneg_right (by positivity)).trans r
  exact (le_add_of_nonneg_right (by positivity)).trans r.2

include b h g q in
theorem Major.ticket (y : i ∈ J) (z : i ∉ Q) (t : P ⊆ round J level i) :
    ‖process p a s (insert i Q) U - process p a s Q U‖ ≤
      fee s debt U i * cap s d debt P U := by
  rw [step _ _ _ _ _ _ z,fee]
  have k := g.insertion U P Q i b h q
  have f := second _ _ _ (g Q q U) k (s i).trace (b.small i y)
  have u := plain _ _ _ (g Q q U) k (s i).trace
  have w := (cap_pos U s P d debt).le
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

#print axioms Budget.floor
#print axioms Major.ticket
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

