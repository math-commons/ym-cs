import ParityDriftTaylor
/-!
# No low-order term in the correction of the smaller incoming difference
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
open ScoreRows.Propagation
namespace Retained
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)
    {C : Schur.Cov (Cells.fine s.l s.M)} (old : Solved s.τ _ s.β C s.A)
    (ht : 0 < s.τ) (T : CoreForm s.E s.p.t 0)
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M)
open scoped ContDiff
open Torus.Vacuum.Germ
open Phase
local notation "phaseOf" => YMCS.Torus.ParityClover.Bare.turn
local notation "physicalSource" => YMCS.Torus.Vacuum.Slice.Continuation.response
variable {f : Fields (Cells.fine s.l s.M) → ℝ} (e : MeasuresPhase s.laws.a f)
variable (c : v.Shared) (hu : Propagation.Box u)
    (hy : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))
open YMCS.Curvature.Jet Flow Drift

open YMCS.Degrees
variable (i : Fin 2)

set_option maxHeartbeats 1100000 in
theorem mark_below : v.markAt i 2 u = 0 := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free s.l s.M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let p := TwoFields.corners s.l s.M
  have t := v.ok.toTuning
  have old := TwoFields.joint_row s.p.s₂ p v.G v.anchor t
  have row := YMCS.Marked.Rows.attach_row _ _ Prod.fst v.P v.spare old
    (BoundMarks.small s.p.s₂ v.P p v.D s.q t.radius v.pair.1)
  unfold Resolution.markAt
  apply mul_eq_zero_of_right
  unfold BoundMarks.meanBelow meanLow
  apply tsum_zero_of
  intro m
  split
  next h =>
    apply mul_eq_zero_of_right
    by_contra live
    exact (not_le.mpr h) (inherited_order v.probes v.P YMCS.Marked.Rows.right BoundMarks.tag
      (BoundMarks.factor s.p.s₂ p s.q) v.spare row i m live).1
  rfl

include v in
theorem generated_small :
    ∃ F : Series (AngleSlot s.M), MeanError s i 1 F ∧
      ∀ u : AngleSlot s.M → ℝ, Propagation.Box u →
        Tendsto (fun t => (Probe.second (fun t : ℝ => Resolution.meanChange s (s.φ i)
          (expPoint s.p.t (t • u))) t).im) (𝓝[≠] 0) (𝓝 (Degrees.ray u F 1).im) := by
  obtain ⟨F,h,k,d⟩ := v.mean_second s.valid s.wp v.pair i 1
  refine ⟨F,⟨h,k⟩,?_⟩
  intro u hu
  have a := (Complex.continuous_im.tendsto _).comp (d u hu)
  apply a.congr
  intro t
  change (_ - Probe.second (fun r : ℝ => v.markAt i 2 (r • u)) t).im = _
  simp [mark_below,Probe.second]

theorem MeanError.bound {F : Series (AngleSlot s.M)} {i : Fin 2} {N : ℕ}
    (h : MeanError s i N F) (a : Propagation.Box u) :
    |(Degrees.ray u F 1).im| ≤ Resolution.meanBudget s (s.w i) N := by
  rw [Degrees.unit u a]
  exact (Complex.abs_im_le_norm _).trans
    ((Evaluation.contract _ _).trans ((SpatialCost.boundNorm _ _).trans h.2))

#print axioms mark_below
#print axioms generated_small
#print axioms MeanError.bound
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
