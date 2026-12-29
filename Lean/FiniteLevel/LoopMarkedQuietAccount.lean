import LoopMarkedQuietStep
/-!
# Vacant-to-occupied differences charged only on their physical footprint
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

lemma point_fee :
    fee s debt U i ≤ debt i + ∑ x ∈ footprint e U, toll s x i := by
  refine add_le_add le_rfl ?_
  split
  · exact sum_nonneg fun x _ => toll_nn s i x
  next h =>
    obtain ⟨x,y,z⟩ := Finset.not_disjoint_iff.mp h
    have a := single_le_sum (s:=footprint e U) (f:=fun j => toll s j i)
      (fun j _ => toll_nn s i j) y
    rwa [show toll s x i = 2*(s i).cost by rw [toll,if_pos z]] at a

variable {M : ℝ} (limit : ∀ j, (∑ k ∈ J, toll s j k) ≤ M)
include t limit in
lemma Budget.account (h : P ⊆ J) :
    (∑ j ∈ P, fee s debt U j) ≤
      (∑ j ∈ J, debt j) + (footprint e U).card * M := by
  refine (sum_le_sum_of_subset_of_nonneg h (fun j u _ => t.fee_nn U j u)).trans ?_
  refine (sum_le_sum (s:=J) (fun j _ => point_fee U (s:=s) (debt:=debt) j)).trans ?_
  rw [sum_add_distrib,sum_comm (s:=J) (t:=footprint e U)]
  exact add_le_add le_rfl (by simpa using sum_le_sum (s:=footprint e U) (fun j _ => limit j))

include t limit in
theorem Budget.excursion (h : P ⊆ J) :
    ‖process p (Panel.factor d) s P U - process p (Panel.factor d) s ∅ U‖ ≤
      ((∑ j ∈ J, debt j) + (footprint e U).card * M) * Real.exp (∑ j ∈ J, debt j) := by
  refine (chronological P (fun Q => process p (Panel.factor d) s Q U)
    (fee s debt U) (Real.exp (∑ j ∈ J, debt j)) level J h ?_).trans
      (mul_le_mul_of_nonneg_right (t.account p U P limit h) (Real.exp_pos _).le)
  exact fun i hi Q q z => t.fixed_ticket p U Q i hi q z

#print axioms point_fee
#print axioms Budget.account
#print axioms Budget.excursion
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

