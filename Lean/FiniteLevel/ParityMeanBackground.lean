import ParityMeanLeading
import JetMeanJoint
/-!
# The leading high-mode mean on a general low background
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
open Torus.WilsonLoop.Marked
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (tag : α → Option (Fin n)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin n ↪ ι) (hit : Support V j tag)
open MeanSeries

include row hit in
theorem background_mean {J : Type} (a : α → J →₀ ℕ) (u : J → ℂ)
    (hu : ∀ j, ‖u j‖ ≤ 1) (paid : ∀ i, ‖TaylorLog.decorate a u v i‖ ≤ 1) (i : Fin n) :
    meanLow V P j tag v s a i 4 u =
      ∫ X, meanTwo V P tag (TaylorLog.decorate a u v) s i X ∂gaussian ι P := by
  let w := TaylorLog.decorate a u v
  let c := LocalTag.series V (twice P s) j tag volume i w
  have key : meanLow V P j tag v s a i 4 u = prefixAt (highOrder V) c 4 := by
    apply tsum_congr
    intro m
    simp only [c,w,decorated_term V (twice P s) j tag v a i u hu]
  have b := LinearTag.first V (twice P s) j tag w volume Slice.triple_dim row
    (still_open _ s) hit paid i
  have r := bands (highOrder V) c (show Even 2 by decide) b.summable
    (inherited_order V P j tag w s row i)
  exact key.trans (r.2.1.trans ((order_mean V P tag w s row paid j hit i 2).symm.trans
    (order_two V P tag w s row paid j hit i)))

#print axioms background_mean
end YMCS.Curvature.Jet.Response
end
