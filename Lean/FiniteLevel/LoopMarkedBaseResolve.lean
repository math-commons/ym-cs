import LoopMarkedBaseControl
/-!
# Charging only the difference from a prescribed contractive initial inventory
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

variable {ι : Type} {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (s : ι → Piece (Panel.labels g)) (J : Finset ι)
    (D : Fin n → Block) (level : ι → ℕ) (debt : ι → ℝ)

variable {p g D F s J level debt}
    (x : Resolution p g D F s J level debt)
variable {Y : Finset ι} (b : Initial p s J Y d level)

include x b in
theorem Resolution.head_price :
    ‖discount s J * Panel.ruleAt g p D (exp F) - process p (Panel.factor d) s Y ∅‖ ≤
      Real.exp ((∑ i ∈ J, debt i)-(∑ i ∈ Y, debt i))-1 := by
  have u := (b.advance p J x.pay le_rfl b.small).2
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

include x b in
theorem Resolution.after :
    ‖discount s J * Panel.ruleAt g p D (exp F * H)‖ ≤
      Real.exp ((∑ i ∈ J, debt i)-(∑ i ∈ Y, debt i)) * ‖H‖ := by
  have y : indist p (Panel.factor d) (Panel.labels g)
      (Panel.background g D + F) (∑ i ∈ J, (s i).series) :=
    same _ _ _ _ _ x.match_tags
  rw [← Panel.unpack_all,← mul_assoc,← NormedSpace.exp_add,Panel.ruleAt,y.exp H]
  exact b.control p H J x.pay le_rfl

#print axioms Resolution.head_price
#print axioms Resolution.after
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

