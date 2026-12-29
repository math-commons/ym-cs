import FrameFraction
import TrueDerivative

open Matrix Filter Topology
open scoped ContDiff
namespace YMCS.Torus.Vacuum.RawFrame
noncomputable section
open Prediction
variable (b v : Angular.R) (i : Axis)

def actual (b y : Angular.R) := Angular.get (Angular.put y * curve b 1)

lemma still : actual b 0 = b := by
  funext i
  rw [actual,Angular.put_zero,one_mul]
  exact (Ward.Link.extract b 1 i).trans (one_mul _)

lemma regular : ContDiffAt ℝ ω (fun y => actual b y i) 0 := by
  have f : ContDiffAt ℝ ω (fun y => fraction b y i) (Angular.test 0) := by
    rw [Angular.test_zero]
    exact smooth b i
  exact (f.comp _ Angular.analytic).congr_of_eventuallyEq
    ((move_read b).mono fun _ e => e i)

theorem velocity :
    HasDerivAt (fun t : ℝ => actual b (t • v) i) ((B b).mulVec v i) 0 := by
  let f := fun y => fraction b y i
  have a := ((smooth b i).differentiableAt (by simp)).hasFDerivAt
  have c : HasFDerivAt f (fderiv ℝ f 0) ((0:ℝ) • v) := by rwa [zero_smul]
  have d : HasFDerivAt f (fderiv ℝ f 0) (Angular.test ((0:ℝ) • v)) := by
    rw [zero_smul,Angular.test_zero]
    exact a
  have g : HasDerivAt (fun t : ℝ => f (t • v)) ((B b).mulVec v i) 0 := by
    simp only [f,along]
    exact derivative b v i
  have k := Slice.ray_linear v
  have p : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using k.continuousAt.tendsto
  exact ((d.comp_hasDerivAt (l := f) (l' := fderiv ℝ f 0) 0 (Angular.ray v)).congr_deriv ((c.comp_hasDerivAt (l := f) (l' := fderiv ℝ f 0) 0 k).unique g)
    ).congr_of_eventuallyEq ((p.eventually (move_read b)).mono fun _ e => e i)

end
end YMCS.Torus.Vacuum.RawFrame
