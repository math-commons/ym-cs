import ParityHighSchur
import ParityRouteTelescope
import JetShadeTrace
import SchurLayerSolved
/-!
# A Schur stage between successive recorded signed frames

The map on Gaussian histories prepends this precise branch and high form.
Its action on the scalar increments holds for every polynomial response.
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

abbrev Frame.Cov (f : Frame r X z) := Schur.Cov f.grid
abbrev Frame.Noise (f : Frame r X z) (C : f.Cov) := Roll f.grid f.scale C
abbrev Frame.Tangent (f : Frame r X z) := Fields f.grid
def Frame.ready (f : Frame r X z) (C : f.Cov) := Solved τ f.grid f.scale C f.action

structure SchurEdge (f g : Frame r X z) where
  K : Stage f.Tangent g.Tangent
  next : f.Cov → g.Cov
  positive : 0 < f.scale
  continuous : Continuous f.action
  solves : ∀ C, f.ready C → Continuous g.action → g.ready (next C)
  follows : ∀ C, f.ready C → Schur.History g.grid g.scale (next C)
  prepend : ∀ C, f.ready C → g.Noise (next C) → f.Noise C
  ledger : ∀ C (old : f.ready C) (R : g.Noise (next C)) (u : ResponseState f.Tangent),
    (prepend C old R).ledger u =
      (u.increment K :: (R.ledger (u.advance K)).1,(R.ledger (u.advance K)).2)

namespace Passage
variable (v : Passage r X z ρ)
abbrev Core := CoreForm v.w.E p.t 0
abbrev SchurForm := Form (Slice.bare l v.w.M τ (normalizedAction v.w.β v.w.Y) 1 1)

def edgeOf (ht : 0 < τ) (W : v.SchurForm) : SchurEdge v.first v.last where
  K := YMCS.Curvature.Block.Route.condition v.w.D W
  next := Schur.step l v.w.M τ
  positive := v.w.prev.pos
  continuous := input_continuous v.w.cut
  solves _ old := solves_output v.w.D old ht r.block
  follows _ old := .advance (solved_history old) ht
  prepend _ old R := .move v.w.D old ht W R
  ledger _ _ _ _ := rfl

theorem accepts (T : v.Core) :
    ∃ W : v.SchurForm, W.op = T.op ∧
    ∀ y a, lowLift v.w.E y + offsetAt T v.w.ε a =
      lowLift v.w.D y + highLift W a :=
  link_at v.w.cut v.w.he v.w.sq T

def form (T : v.Core) : v.SchurForm := (v.accepts T).choose

lemma same_op (T : v.Core) : (v.form T).op = T.op :=
  (v.accepts T).choose_spec.1

theorem same_stage (T : v.Core) (ht : 0 < τ) (f : v.first.Tangent → ℝ) (y : v.last.Tangent) :
    ((v.edgeOf ht (v.form T)).K.mean f) y =
      ∫ a, f (lowLift v.w.E y + offsetAt T v.w.ε a)
        ∂(@ProbabilityTheory.stdGaussian (Space2 l v.w.M) _ _ _ (borel _)) := by
  rw [show ((v.edgeOf ht (v.form T)).K.mean f) y = _ from
    YMCS.Curvature.Block.Route.condition_eq v.w.D (v.form T) f y]
  exact integral_congr_ae (Eventually.of_forall fun a =>
    congrArg f ((v.accepts T).choose_spec.2 y a).symm)

#print axioms edgeOf
#print axioms same_op
#print axioms same_stage
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
