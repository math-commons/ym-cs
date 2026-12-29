import LoopTimeChargeCross
import ScreenBound
/-!
# Doubling a transverse slice across a perpendicular site cut
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable (c : Cut N) {i : Axis}

lemma transverse (d : i ≠ c.axis) (x : Site N) (j : Axis) :
    (c.edge (x,j)).1 i = x i := by
  simp only [Cut.edge,Cut.foot]
  split
  · rw [c.image_ne _ d]
    simp [Torus.step,d]
  · exact c.image_ne _ d

def doubled (d : i ≠ c.axis) (L : Layer N i) : Layer N i where
  atSite := L.atSite
  fn := square c L.fn
  cont := square_cont c L.cont
  bound U := by
    rw [square,norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (L.bound U) (norm_nonneg _) (L.bound _)
  depends U V h := by
    rw [square,square,L.depends U V h]
    have a : L.fn (c.mirror U) = L.fn (c.mirror V) := by
      refine L.depends _ _ fun x j e p => ?_
      have k := h (c.edge (x,j)).1 j ((transverse c d x j).trans e) p
      change U (c.edge (x,j)) = V (c.edge (x,j)) at k
      simp only [Cut.mirror,k]
    rw [a]

lemma layer_bound (d : EvenBox N) (β : ℝ) (k : ℤ) (L : Layer N i) :
    ‖integralC k (weighted β L.fn)‖ ≤ ‖Z N β k‖ := by
  rw [weighted_eq]
  simpa [Layer.eval] using (Layer.probes d β k [L]).read

end Charge

#print axioms Charge.transverse
#print axioms Charge.layer_bound

end YMCS.Torus.WilsonLoop.Time
