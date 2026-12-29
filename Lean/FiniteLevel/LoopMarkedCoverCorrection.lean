import LoopMarkedCoverDifference
/-!
# Incorporating the mixed and higher central log without losing the empty amplitude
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
variable {ι : Type} {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (s : ι → Piece (Panel.labels g)) (J : Finset ι)
    (D : Fin n → Block) (level : ι → ℕ) (debt : ι → ℝ)

variable {p g D F s J level debt}
    (x : Resolution p g D F s J level debt)

include x in
theorem Resolution.lead :
    ‖discount s J * Panel.ruleAt g p D (exp F) - p.fn 1‖ ≤
      Real.exp (∑ i ∈ J, debt i)-1 := by
  have u := x.pay.deviation p J le_rfl
  have y : indist p (Panel.factor d) (Panel.labels g)
      (Panel.background g D + F) (∑ i ∈ J, (s i).series) :=
    same _ _ _ _ _ x.match_tags
  have v := y.exp 1
  rw [mul_one,mul_one,NormedSpace.exp_add] at v
  rw [process,exact_node,Square.key_empty,
    show (atom (0:Fin m →₀ ℕ) 1 : Series (Fin m)) = 1 by
      rw [atom,← AddMonoidAlgebra.one_def,UniformSpace.Completion.coe_one],
    one_mul,← v] at u
  rw [← Panel.unpack_all]
  exact u

include x in
theorem Resolution.deviation {a₀ : ℝ} (b : ‖G‖ ≤ a₀) :
    ‖discount s J * Panel.ruleAt g p D (exp F * exp G) - p.fn 1‖ ≤
      Real.exp ((∑ i ∈ J, debt i)+a₀)-1 := by
  have h := x.norm (exp G - 1)
  rw [mul_sub_one,map_sub,mul_sub] at h
  have u := h.trans (mul_le_mul_of_nonneg_left ((Ink.exp_rest G).trans
    (sub_le_sub (Real.exp_le_exp.mpr b) le_rfl)) (Real.exp_pos _).le)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (discount s J * Panel.ruleAt g p D (exp F)) _).trans
    ((add_le_add u x.lead).trans ?_)
  rw [Real.exp_add]
  exact le_of_eq (by ring)

#print axioms Resolution.lead
#print axioms Resolution.deviation
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

