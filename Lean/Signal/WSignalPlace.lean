import WSignalNorm
/-!
# Separate coordinates and volume of the actual cubic site set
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
open Matrix NormedSpace

namespace Signal

open YMCS.Marked.FiniteLevel.MixedUV.Axial

def place (L : ℕ+) (x y z : ZMod L.val) : Fourier.Point L := ![x,y,z]
def layout (L : ℕ+) : ZMod L.val × ZMod L.val × ZMod L.val ≃ Fourier.Point L where
  toFun p := place L p.1 p.2.1 p.2.2
  invFun u := (u 0,u 1,u 2)
  left_inv := by intro p; rfl
  right_inv := by
    intro q
    funext i
    fin_cases i <;> rfl

lemma volume (L : ℕ+) (f : Fourier.Point L → ℝ) :
    ∑ x, f x = ∑ i, ∑ j, ∑ k, f (place L i j k) := by
  rw [← (layout L).sum_comp f]
  simp only [Fintype.sum_prod_type]
  rfl

lemma site_count (L : ℕ+) :
    Fintype.card (Site (Torus.cube L)) = L.val^3 := by
  rw [← Fintype.card_congr (layout L)]
  simp [ZMod.card,pow_succ,mul_assoc]

#print axioms volume
#print axioms site_count
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
