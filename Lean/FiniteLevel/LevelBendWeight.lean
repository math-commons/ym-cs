import LevelBendAll
import LevelCubeValue
import GaussianChange
/-!
# Putting back the reference Gaussian on a closed product
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Bend
open YMCS.Contour
open YMCS.Torus YMCS.Torus.Vacuum Slice Forest Comparison.Window Angular
open YMCS.SignedCover.TiltDisk
variable {l : ℕ+} {M : Shape} {r : ℝ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {p : Free l M → Shift Colour.Triple F} {A : (Free l M → F) → ℂ}
    {P D : Modes l M → ℂ} {z c : ℂ}
variable (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]
def weight (B : Modes l M → ℂ) (x : Modes l M) := damp x • Complex.exp (B x)

lemma reference (hr : 0 < r) (D : Modes l M → ℂ) :
    (∫ x in box (Free l M) (Metric.closedBall 0 r), weight D x ∂Measure.pi (fun _ => ν)) =
    (Conditioned.Z ν r ^ Fintype.card (Free l M)) •
      ∫ x, Complex.exp (D x) ∂Conditioned.product ν r := by
  rw [box, ← balls_pi]
  refine (remove_gaussian ν hr _).trans ?_
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change restoreGaussian x • (damp x • Complex.exp (D x)) = _
    rw [smul_smul,mul_comm,Angular.inverse,one_smul]

#print axioms reference

end Bend

end YMCS.Level.PureGuard
