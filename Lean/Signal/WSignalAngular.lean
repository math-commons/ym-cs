import WSignalTrials
import SchurLayerJoint
/-!
# Velocity in both chart conventions along an arbitrary physical path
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
open YMCS.Curvature.Block
open ScoreRows Propagation.Assembly
variable {M : Shape} {x : Fields M} {U : ℝ → Field M}
    (h : atIdentity U (vel (asSpace x)))

lemma get_jet {V : ℝ → SU} {v : Axis → ℝ}
    (j : Jet (fun s => (V s).val) (Vacuum.algebra v)) :
    HasDerivAt (fun s => Angular.get (V s)) v 0 := by
  have z : V 0 = 1 := Subtype.ext j.1
  have a : HasDerivAt (fun t => ((V t).val 0 0).re) 0 0 := by
    simpa [Vacuum.algebra] using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (j.2 0 0)
  have b (i : Axis) : HasDerivAt (fun t => (color (V t).val i).re) (v i) 0 := by
    fin_cases i
    · simpa [Vacuum.algebra,color] using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (j.2 0 0)
    · simpa [Vacuum.algebra,color] using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (j.2 0 1)
    · simpa [Vacuum.algebra,color] using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (j.2 0 1)
  apply hasDerivAt_pi.mpr
  intro i
  have e := (a.inv (by simp [z])).mul (b i)
  simpa [Angular.get,z] using! e

include h

theorem coord_jet : HasDerivAt (fun s => Vacuum.coord (U s)) (asSpace x) 0 :=
  hasDerivAt_pi.mpr fun e => get_jet (h e)

theorem angle_jet (e : Site M × Axis) :
    HasDerivAt (fun s => Angular.angle (U s e)) (asSpace x e) 0 := by
  have q : HasFDerivAt Angular.undo (ContinuousLinearMap.id ℝ Angular.R)
      (Angular.get (U 0 e)) := by
    rw [zero_of_jet h,Pi.one_apply,Angular.get_one]
    exact Conversion.outgoing.2.2
  exact q.comp_hasDerivAt 0 (get_jet (V:=fun s => U s e) (h e))

#print axioms get_jet
#print axioms coord_jet
#print axioms angle_jet
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
