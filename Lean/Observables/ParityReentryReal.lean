import ParityReentryConstant
import ParityInitialIdentity
/-!
# Exact real connected field at the second input

The first reference pair differs from the true clovers by constants.
The real stationary bond at its output therefore agrees on the full
reentry patch with the real part of the true connected insertion.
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
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
variable {F G : Frame r X z}

def RealBond.exactOn (a : RealBond F) :=
  ∀ V, InPatch p V → a.ψ V = evenPart F.state.ψ V

theorem RealBond.exact_move (u : F = G) {a : RealBond F} (b : a.exactOn) :
    (RealBond.move u a).exactOn := by
  subst G
  exact b

namespace Linked
variable (t : Linked r X ρ initial h)
    (c : ∀ j U V, (t.tests 0).ref.δ j U = (t.tests 0).ref.δ j V)

include c in
theorem principal_exact :
    (t.tests 0).ref.principal = evenPart (t.system 0).covariance := by
  rw [PairStep.ReferencePair.principal,PairStep.cross_eq]
  apply congrArg evenPart
  ext1 V
  exact ((t.system 0).cross_agree V _ _ ((t.system 0).valid 1).1
    ((t.tests 0).ref.fixed 0).valid.1 ((t.tests 0).ref.fixed 1).valid.1 (c 0) (c 1)).symm

variable (empty : t.Empty)
include c empty

theorem first_real :
    ((t.edge 0).w.nextBond (t.edge 0).d (t.edge 0).e (t.onInput 0)
      (t.priorBond 0) (t.edge 0).exactStep).exactOn := by
  intro V hv
  let v := t.edge 0
  change v.w.refBond v.d (t.onInput 0) (t.priorBond 0) V = evenPart v.e.ψ V
  have eq (X) : v.w.added v.d (t.onInput 0) (t.priorBond 0) X =
      evenPart (t.system 0).covariance X := by
    rw [Layer.added,t.initial_prior empty,zero_add]
    exact congrFun (t.principal_exact c) X
  rw [v.w.bond_read v.d (t.onInput 0) (t.priorBond 0) hv,eq,eq]
  change _ = (((t.edge 0).e.ψ V).re:ℂ)
  rw [t.first_exact empty V (in_patch hv),Complex.sub_re,Complex.ofReal_sub]
  rfl

theorem second_real (j : Fin (h.n+1)) (hj : j.val = 1) :
    (t.priorBond j).exactOn := by
  apply RealBond.exact_move
  have w (m : ℕ) (a : m = 1) (e : m ≤ h.n+1) : (t.bondAt m e).exactOn := by
    subst m
    rw [bondAt,pushBond]
    exact RealBond.exact_move (t.after 0) (t.first_real c empty)
  exact w _ hj _

#print axioms principal_exact
#print axioms first_real
#print axioms second_real
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
