import ParityMarkJoint
import ParityFullThird
import ParityRouteCondition
import SchurLayerMatch
/-!
# Identifying the exact unrestricted comparison at the first cut

The chosen pair source determines a whitening operator. Its action
on the high Gaussian agrees with the Schur stage at retained field zero.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
open YMCS.Curvature.Block
variable {s : PairStep 1}
open Response Matching Conditioned
variable {r : PairStep.Inherited s} (v : Resolution r)

abbrev AtStep (s : PairStep 1) :=
  Form (Slice.bare s.l s.M s.τ (normalizedAction s.β s.A) 1 1)

theorem high_schur :
    ∃ W : AtStep s, W.op = (pairCore v).op ∧
      ∀ X, highField (pairCore v) X = Route.highMap W (WithLp.toLp 2 X) := by
  obtain ⟨W,a,h⟩ := link_at s.cut s.pos s.sq (pairCore v)
  refine ⟨W,a,fun X => ?_⟩
  have p := h 0 (WithLp.toLp 2 X)
  rw [map_zero,map_zero,zero_add,zero_add] at p
  exact p

def unrestricted (v : Resolution r) (h f g : Fields (fine s.l s.M) → ℝ) :=
  let A := highField (pairCore v)
  third (full (Free s.l s.M) Colour.Triple)
    (fun X => h (A X)) (fun X => f (A X)) (fun X => g (A X))

theorem unrestricted_stage {W : AtStep s}
    (w : ∀ X, highField (pairCore v) X = Route.highMap W (WithLp.toLp 2 X))
    (h f g : Fields (fine s.l s.M) → ℝ) :
    unrestricted v h f g = ((Route.condition s.B W).law 0).third h f g := by
  have e := full_borel (fun X => h (Route.highMap W X))
    (fun X => f (Route.highMap W X)) (fun X => g (Route.highMap W X))
  simp only [unrestricted,w]
  refine e.trans ?_
  simp only [Route.condition,Stage.gaussian,Average.pushed,map_zero,zero_add,
    Average.third,Average.cov,third,cov]

#print axioms high_schur
#print axioms unrestricted_stage
end YMCS.Torus.ParityClover.Bare
end
