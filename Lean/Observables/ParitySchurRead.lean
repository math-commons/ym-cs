import ParityResponseRead
import ParitySchurList
/-!
# The unrestricted increment on the exact high coordinates of the edge
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route

def Frame.transfer {f g : Frame r X z} (a : f = g) (u : g.Response) : f.Response := a.symm ▸ u

theorem SchurEdge.transfer {f g f' g' : Frame r X z} (a : f = f') (b : g = g')
    {K : SchurEdge f g} {K' : SchurEdge f' g'} (c : HEq K K') (u : f'.Response) :
    u.increment K'.K = (Frame.transfer a u).increment K.K := by
  subst f' g'
  cases eq_of_heq c
  rfl

namespace Passage
variable (v : Passage r X z ρ) (T : v.Core) (ht : 0 < τ)
open YMCS.Conditioned

def high (Y : Modes l v.w.M) : v.first.Tangent := filled (Slice.offset T v.w.ε Y)

theorem eval_origin (g : v.first.Tangent → ℝ) :
    ((v.edgeOf ht (v.form T)).K.law 0).eval g =
      ∫ Y, g (v.high T Y) ∂YMCS.Conditioned.full (Free l v.w.M) Colour.Triple := by
  change (v.edgeOf ht (v.form T)).K.mean g 0 = _
  rw [v.same_stage T ht,full_eval_borel]
  refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
  change g (lowLift v.w.E (0 : Fields v.w.M) + offsetAt T v.w.ε (WithLp.toLp 2 Y)) = _
  rw [map_zero,zero_add]
  rfl

theorem increment (u : v.first.Response) :
    u.increment (v.edgeOf ht (v.form T)).K =
      (u.fields (v.high T)).read (YMCS.Conditioned.full (Free l v.w.M) Colour.Triple) :=
  u.read _ _ _ (v.eval_origin T ht)
end Passage

#print axioms SchurEdge.transfer
#print axioms Passage.eval_origin
#print axioms Passage.increment
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
