import LoopMarkedLinear
import LoopMarkedInner
import CurlWhite
import JetOddResponse
/-!
# The covariance loss of arbitrary linear forms of the high modes

In the product ball cutoff a single radial variance factor applies
to every coordinate. It is independent of the product dimension.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Classical RealInnerProductSpace
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier (gaussian_inner)
open YMCS.Curvature.Jet.Response
variable {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 < r)
local notation "Noise" => PiLp 2 (fun _ : ι => T)

def weights (w : Noise) (i : ι × Axis) := w i.1 i.2

lemma coordinates (w z : Noise) :
    (∑ i, weights w i * weights z i) = ⟪w,z⟫ := by
  rw [Fintype.sum_prod_type,PiLp.inner_apply]
  exact sum_congr rfl fun _ _ => (unpack _ _).symm

lemma packed (w : Noise) :
    (fun x : ι → T => ⟪w,WithLp.toLp 2 x⟫) = form (weights w) := by
  funext x
  rw [← coordinates]
  simp [form,weights]

include hr in
theorem packed_pair (w z : Noise) :
    cov (product ι r) (fun x => ⟪w,WithLp.toLp 2 x⟫) (fun x => ⟪z,WithLp.toLp 2 x⟫) =
      factor r * ⟪w,z⟫ := by
  rw [packed,packed,cov,mean_zero hr,zero_mul,sub_zero,covariance hr,coordinates]
  simp

local instance modeMeasure : MeasurableSpace Noise := borel _
local instance modeBorel : BorelSpace Noise := ⟨rfl⟩
include hr in
theorem product_factor (f g : Noise →L[ℝ] ℝ) :
    cov (product ι r) (fun x => f (WithLp.toLp 2 x)) (fun x => g (WithLp.toLp 2 x)) =
      factor r * (∫ z, f z * g z ∂@stdGaussian Noise _ _ _ (borel _)) := by
  let a := (InnerProductSpace.toDual ℝ Noise).symm f
  let b := (InnerProductSpace.toDual ℝ Noise).symm g
  have p := packed_pair hr a b
  rw [← gaussian_inner a b] at p
  simpa only [a,b,InnerProductSpace.toDual_symm_apply] using p

#print axioms packed_pair
#print axioms product_factor
end YMCS.Torus.WilsonLoop.Marked.Ball
end
