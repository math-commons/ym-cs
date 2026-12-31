import ParityReentryMove
import ParityReentryProfile
/-!
# Gaussian conditional cumulants in the retained coordinates of the signed step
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

theorem Frame.transfer_fields {f g : Frame r X z} (e : f = g)
    (u : g.Response) (a : ℝ) {Ω : Type} (R : Ω → g.Tangent) :
    (u.physical a).fields R =
      ((Frame.transfer e u).physical a).fields (fun ω => Frame.pullTangent e (R ω)) := by
  subst g
  rfl

#print axioms Frame.transfer_fields
end Carry
end YMCS.Marked.XJ.Match.Compatible
end

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)
variable (ht : 0 < τ) (q : t.Readings)
open Flow
open YMCS.Curvature.Block
variable (i j : Fin (A.h.n+1))

def centeredFree : ResponseFields (t.High i) :=
  ((A.gaussState t ht q i).physical (A.markScale t)).fields
    ((t.edge i).high (t.pairCores q i))

theorem gaussian_input (n : i.val+1 = j.val) :
    A.centeredFree t ht q j =
    (((A.gaussState t ht q i).advance (t.kernel ht q i)).physical (A.markScale t)).fields
      (t.reentry i j n q) := by
  unfold centeredFree gaussState
  rw [Frame.transfer_fields (t.join i j n),t.local_next ht q i j n]
  rfl

theorem second_gaussian (hj : j.val = 1) :
    ∃ x : Fin 2 → Site (t.edge 0).first.grid,
      A.gaussState t ht q 0 = state x ∧
      A.centeredFree t ht q j = (t.kernel ht q 0).atInput (A.markScale t)
        (Wilson.quadratic _) (fun B => Clover.leading B (x 0) diagonal)
        (fun B => Clover.leading B (x 1) shear) (t.reentry 0 j hj.symm q) := by
  obtain ⟨x,k⟩ := A.start_state t ht q
  refine ⟨x,k,?_⟩
  rw [A.gaussian_input t ht q 0 j hj.symm,k,state]
  exact ResponseState.from_start _ _ _ _ _ _

#print axioms gaussian_input
#print axioms second_gaussian
end Aligned
end YMCS.Torus.ParityClover.Grid
end
