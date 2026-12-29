import LoopMarkedRodSpectator
/-!
# From coefficientwise packet matching to the normalized leading norm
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


structure Resolution (p : Rule n) (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (D : Fin n → Block) (F : Series (Fin m))
    (s : ι → Piece (Panel.labels g)) (J : Finset ι) (level : ι → ℕ)
    (debt : ι → ℝ) : Prop where
  pay : Budget p (Panel.factor d) s J d level debt
  match_tags : ∀ U, injective (Panel.labels g) U →
    entry (Square.key U) (Panel.background g D + F) =
    entry (Square.key U) (∑ i ∈ J, (s i).series)

variable {p g D F s J level debt}
    (x : Resolution p g D F s J level debt)

include x in
theorem Resolution.norm :
    ‖discount s J * Panel.ruleAt g p D (exp F * H)‖ ≤
      Real.exp (∑ i ∈ J, debt i) * ‖H‖ := by
  rw [← Panel.unpack_all,← mul_assoc,← NormedSpace.exp_add]
  exact x.pay.spectator H (same _ _ _ _ _ x.match_tags)

include x in
theorem Resolution.unit :
    ‖discount s J * Panel.ruleAt g p D (exp F)‖ ≤ Real.exp (∑ i ∈ J, debt i) := by
  have a := x.norm 1
  rwa [mul_one,norm_one,mul_one] at a

#print axioms Resolution
#print axioms Resolution.norm
#print axioms Resolution.unit
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

