import LoopMarkedLoss
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Color symmetry of the one-site clipped law
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)

abbrev T := Colour.Triple

def cube (r : ℝ) := YMCS.Conditioned.law (volume : Measure T) r

def factor (r : ℝ) := variance (volume : Measure T) r

lemma isotropic (r : ℝ) (e : T ≃ₗᵢ[ℝ] T) (f : T → ℝ) :
    (∫ x, f (e x) ∂cube r) = ∫ x, f x ∂cube r := by
  rw [cube,YMCS.Conditioned.eval,YMCS.Conditioned.eval,
    ← integral_indicator measurableSet_closedBall,← integral_indicator measurableSet_closedBall]
  congr 1
  let F := (closedBall (0:T) r).indicator (fun x => f x * g x)
  refine Eq.trans ?_ (e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding F)
  apply integral_congr_ae
  filter_upwards with x
  have t : e x ∈ closedBall (0:T) r ↔ x ∈ closedBall (0:T) r := by simp
  by_cases h : x ∈ closedBall (0:T) r
  · unfold F
    rw [Set.indicator_of_mem h,Set.indicator_of_mem (t.mpr h)]
    simp [g]
  unfold F
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt t.mp h)]

def changeSign (i : Axis) : T ≃ₗᵢ[ℝ] T :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j : Axis =>
    if i = j then LinearIsometryEquiv.neg ℝ else .refl ℝ ℝ)

lemma sign (x : T) (i j : Axis) : changeSign i x j = if i = j then -x j else x j := by
  by_cases h : i = j <;> simp [changeSign,h]

lemma coord_mean (r : ℝ) (i : Axis) : (∫ x : T, x i ∂cube r) = 0 := by
  have h := isotropic r (changeSign i) (fun x => x i)
  simp only [sign,if_true,integral_neg] at h
  linarith

lemma orthogonal (r : ℝ) (i j : Axis) (h : i ≠ j) :
    (∫ x : T, x i * x j ∂cube r) = 0 := by
  have e := isotropic r (changeSign i) (fun x => x i * x j)
  simp only [sign,if_true,if_neg h,neg_mul,integral_neg] at e
  linarith

lemma exchange (r : ℝ) (i j : Axis) :
    (∫ x : T, (x i)^2 ∂cube r) = ∫ x : T, (x j)^2 ∂cube r := by
  let e : T ≃ₗᵢ[ℝ] T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have h (x : T) : e x j = x i := by
    change x ((Equiv.swap i j).symm j) = _
    simp
  simpa only [h] using isotropic r e (fun x => (x j)^2)

#print axioms isotropic
#print axioms sign
#print axioms coord_mean
#print axioms orthogonal
#print axioms exchange
end YMCS.Torus.WilsonLoop.Marked.Ball
