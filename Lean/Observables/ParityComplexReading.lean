import ParityComplexBound
import ParityOrderWilson
/-!
# Local signed matching reduces to a fixed list of conditioned quadratic moments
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

def responseAt (α : ℝ) :=
  scalarResponse T u (v.w.splitTests v.d a y) α (F.actual m) m.X m.Y

include ht b shared tracks hu in
theorem compare_actual :
    |(Retained.jet (v.generated none) (coarse (v.w.step v.d) u)).im -
      v.responseAt T u a m y F α| ≤ scalarCharge r * z := by
  obtain ⟨C,k⟩ := v.w.edge.solved
  let s := v.w.step v.d
  let o := v.w.old v.d
  let d := v.w.splitTests v.d a y
  have z := measures F tracks (has_gate s.move).pos (r.threshold_floor.trans v.w.start)
  have h₀ : ReferenceLead (d.ref.g 0) m.X α := b.left
  have h₁ : ReferenceLead (d.ref.g 1) m.Y α := b.right
  have w := produced_split (s:=s) (p₀:=d) (C:=C) k ht T u hu q shared z h₀ h₁ v.w.common
  have h : v.generated none = produced o := by
    funext U
    exact add_sub_right_comm _ _ _
  have j := (Complex.continuous_im.tendsto _).comp (v.probe_exact ht u)
  rw [show v.exactProbe u = Probe.second (fun t : ℝ => produced o (expPoint p.t (t • u))) by
    unfold exactProbe; rw [h]; rfl] at j
  exact (w.limit j).trans (v.scalar_bound a y)

def scalarTest (α δ : ℝ) :=
  let K := (v.edgeOf ht (v.form T)).K
  ∀ u : AngleSlot v.w.M → ℝ, (∀ j, |u j| ≤ 1) →
    |v.responseAt T u a m y F α - α^2 *
      (m.coupled K none (coarse (v.w.step v.d) u) - m.coupled K none 0)| ≤ δ

include b shared tracks in
theorem response_test (v₀ : (v.w.old v.d).Resolution) {δ : ℝ}
    (c : v.scalarTest T ht a m y F α δ) :
    v.connectedTest T ht m v₀ α (r.error 1 z v.w.x + scalarCharge r*z + δ) := by
  intro u hu
  have p := v.compare_actual T ht u a m b y q shared F tracks hu
  have s := (Complex.abs_im_le_norm _).trans (v.prefix_control ht u v₀ hu).2
  rw [Complex.sub_im,abs_sub_comm] at s
  exact (abs_sub_le _ (v.responseAt T u a m y F α) _).trans
    (add_le_add ((abs_sub_le _ _ _).trans (add_le_add s p)) (c u hu))

#print axioms compare_actual
#print axioms response_test
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
