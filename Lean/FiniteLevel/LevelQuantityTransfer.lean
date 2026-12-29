import LevelQuantityIntegral
/-!
# The contour shift preserves the full value, including its stationary factor
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Quantity
open Weak

open Bend
open YMCS.Contour
open YMCS.Torus YMCS.Torus.Vacuum Slice Forest Comparison.Window Angular
open YMCS.SignedCover.TiltDisk
variable {l : ℕ+} {M : Shape} {r : ℝ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {p : Free l M → Shift Colour.Triple F} {A : (Free l M → F) → ℂ}
    {P D : Modes l M → ℂ} {z c : ℂ}
variable (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]
theorem equality (hr : 0 < r)
    (m : ∀ i, (p i).K = Metric.closedBall 0 r)
    (h : ∀ w ∈ sweep p (Metric.closedBall 0 r), AnalyticAt ℂ A w)
    (start : ∀ x ∈ balls l M r, A (fun i => (p i).embed (x i)) =
      Bend.weight (fun X => YMCS.SignedCover.TiltDisk.rotate z (P X)) x)
    (finish : ∀ x ∈ balls l M r, A (fun i => (p i).motion 1 (x i)) *
      (∏ i, (1+(p i).slope (x i))) = c * Bend.weight D x) :
    CubeTest.part ν r P z = c * (∫ x, Complex.exp (D x) ∂Conditioned.product ν r) := by
  have e := all_modes ν m h
  have eq : balls l M r = box (Free l M) (Metric.closedBall 0 r) := balls_pi _ _ _
  rw [eq] at start finish
  have ms : MeasurableSet (box (Free l M) (Metric.closedBall (0:Colour.Triple) r)) :=
    MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  rw [setIntegral_congr_fun ms finish,setIntegral_congr_fun ms start,integral_const_mul,
      reference ν hr,reference ν hr] at e
  unfold CubeTest.part
  simp only [Complex.real_smul,Complex.ofReal_pow] at e
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card (Free l M))
    (Complex.ofReal_ne_zero.mpr (mass ν hr).ne'))
  exact e.symm.trans (mul_left_comm _ _ _)

#print axioms equality

end Quantity

end YMCS.Level.PureGuard
