import ParityFieldCost
/-!
# Moving both old Gaussian mixed terms to the right of the comparison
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
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray
open ScoreRows.Propagation Retained
namespace Passage
variable (v : Passage r X z ρ) (T : v.Core) (ht : 0 < τ)
    (u : AngleSlot v.w.M → ℝ)
    {f g : v.first.Tangent → ℝ}
open Phase YMCS.Curvature.Jet.Response
variable (a : Reference v.first) (m : v.first.Response)
    (b : Paired a m α) (y : RealBond v.first)
    (q : (v.w.splitTests v.d a y).Terms) (shared : q.Shared)
    (F : Account v.first) (tracks : Phase.Tracks F v.w.J m) (e : m.Quadratic) (i : Fin 2)
open YMCS.Degrees YMCS.SeriesGradient
open PairStep.Inherited.Resolution


open YMCS.Curvature
variable (hu : Propagation.Box u)
attribute [local instance] cutMeasure cutBorel
open YMCS.Conditioned

variable {h : v.first.Tangent → ℝ}

open ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open Retained
variable {γ D K : ℝ} (s₀ : Phase.Spatial p γ D) (a₀ : 0 ≤ K) (c₀ : BoundedLift l τ K)
variable (wide : 2 * radialCost p ≤ v.w.F)
local notation "LiftR" => YMCS.Curvature.Block.Route.highMap (v.form T)
local notation "LiftL" => YMCS.Curvature.Block.Route.lowMap v.w.D
local notation "Low" => localLow (v.w.step v.d) u
local notation "Chart" => coarse (v.w.step v.d) u


def refold (i : Fin 2) (α : ℝ) (f : v.first.Tangent → ℝ) :=
  crossTerm f Low (α • v.pushHigh T _ (v.insertion_quad m e i) u)

def oldPart (α : ℝ) (P : Fin 2 → v.first.Tangent → ℝ) :=
  v.refold T u m e 0 α (P 1) + v.refold T u m e 1 α (P 0)

variable (P₀ : Fin 2 → v.first.Tangent → ℝ)

def shifted (α : ℝ) (j : Fin 2) (B : v.first.Tangent) :=
  mixedGap (D:=v.first) m α (some j) B + P₀ j B

include e in
theorem shifted_identity (α : ℝ) :
    v.pairedError T ht u m α + v.oldPart T u m e α P₀ =
      v.refold T u m e 0 α (v.shifted m P₀ α 1) +
      v.refold T u m e 1 α (v.shifted m P₀ α 0) := by
  rw [pairedError,v.odd_read T ht u m e 0 α 1,v.odd_read T ht u m e 1 α 0]
  unfold oldPart refold shifted crossTerm
  ring

set_option maxHeartbeats 1200000 in
include b shared tracks e hu s₀ a₀ c₀ in
theorem shifted_cost {C B : ℝ} (h : v.SmallGap (pairGap y m α) C)
    (k : ∀ j, AngularBound p.t (v.shifted m P₀ α j) 1 B) :
    v.releasePrice T ht u m y F α +
      |v.fieldDefect T ht u m y F α + v.oldPart T u m e α P₀| ≤
        v.fieldPrice γ D K C + 2 * (v.couplingFactor D K * B) := by
  have d := v.local_cost T ht u a m b y q shared F tracks e hu s₀ a₀ c₀ h
  have j : |v.pairedError T ht u m α + v.oldPart T u m e α P₀| ≤ 2 * (v.couplingFactor D K * B) := by
    rw [v.shifted_identity T ht u m e P₀ α,two_mul]
    exact (abs_add_le _ _).trans (add_le_add
      (v.clover_price T u a m b e 0 hu s₀ a₀ c₀ (k 1))
      (v.clover_price T u a m b e 1 hu s₀ a₀ c₀ (k 0)))
  refine le_trans ?_ (add_le_add d j)
  rw [add_assoc (v.releasePrice _ _ _ _ _ _ _)]
  apply add_le_add_right
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  rw [← add_assoc,sub_add_cancel]

#print axioms shifted_identity
#print axioms shifted_cost
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
