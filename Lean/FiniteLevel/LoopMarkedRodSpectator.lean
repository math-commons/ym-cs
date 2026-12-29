import LoopMarkedRodEquiv
/-!
# The exponential and the full normalized contraction depend only on usable coefficients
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

variable {p a e F G}
theorem indist.exp (h : indist p a e F G) :
    indist p a e (NormedSpace.exp F) (NormedSpace.exp G) := by
  intro H
  let L := Panel.decode p a e 1
  have e₁ := L.hasSum ((expSeries_summable' (𝕂:=ℝ) F).hasSum.mul_right H)
  have e₂ := L.hasSum ((expSeries_summable' (𝕂:=ℝ) G).hasSum.mul_right H)
  rw [NormedSpace.exp_eq_tsum ℝ]
  apply e₁.unique
  apply e₂.congr_fun
  intro k
  dsimp only [L]
  rw [smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,h.power k _]

theorem indist.add (h : indist p a e F G) : indist p a e (F+H) (G+H) := by
  intro R
  rw [add_mul,add_mul,map_add,map_add,h _]

variable {ι : Type} {s : ι → Piece e} {J : Finset ι} {d : ℕ+} {level : ι → ℕ} {debt : ι → ℝ}
    (t : Budget p (Panel.factor d) s J d level debt)

include t in
theorem Budget.spectator
    (h : indist p (Panel.factor d) e F (∑ i ∈ J, (s i).series)) :
    ‖discount s J * Panel.decode p (Panel.factor d) e 1 (NormedSpace.exp F * H)‖ ≤
      Real.exp (∑ i ∈ J, debt i) * ‖H‖ := by
  rw [h.exp H]
  exact t.control p H J le_rfl

#print axioms indist.exp
#print axioms indist.add
#print axioms Budget.spectator
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

