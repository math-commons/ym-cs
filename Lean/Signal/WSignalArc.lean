import WModeTrial
import WSignalSample
/-!
# A one-sided open coordinate window in the physical torus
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
open YMCS.Torus.Bridge YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
variable {θ : ℝ}

def excluded (θ : ℝ) : Set UnitAddCircle :=
  (fun x : ℝ => (x:UnitAddCircle)) '' Set.Icc (θ/4) 1

lemma excluded_closed (θ : ℝ) : IsClosed (excluded θ) :=
  (isCompact_Icc.image (show Continuous (fun x : ℝ => (x:UnitAddCircle)) by fun_prop)).isClosed

lemma interior (d : 0 < θ) (v : θ < 1/2) :
    ((θ/8:ℝ):UnitAddCircle) ∉ excluded θ := by
  rintro ⟨x,⟨l,h⟩,e⟩
  have t : x ∈ Set.Ioc (0:ℝ) (0+1) := ⟨by linarith,by linarith⟩
  have g : θ/8 ∈ Set.Ioc (0:ℝ) (0+1) := ⟨by linarith,by linarith⟩
  have c := (AddCircle.coe_eq_coe_iff_of_mem_Ioc t g).mp e
  linarith

lemma covered (n : ℕ+) (x : ZMod n.val) (h : θ*n.val/4 ≤ x.val) :
    ZMod.toAddCircle x ∈ excluded θ := by
  have t : 0 < (n.val:ℝ) := by exact_mod_cast n.pos
  refine ⟨(x.val:ℝ) / n.val, ⟨(le_div_iff₀ t).mpr (by linarith),?_⟩,
    (ZMod.toAddCircle_apply x).symm⟩
  rw [div_le_iff₀ t,one_mul]
  exact_mod_cast (ZMod.val_lt x).le

#print axioms excluded_closed
#print axioms interior
#print axioms covered
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
