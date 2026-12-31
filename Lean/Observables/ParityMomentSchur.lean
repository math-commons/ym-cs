import ParityMomentRead
/-!
# The three exact two-field Gaussian contributions to the incoming response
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


def incomingAt (α : ℝ) :=
  let K := (v.edgeOf ht (v.form T)).K
  let A := coarse (v.w.step v.d) u
  let R := realJet y.ψ
  let H := F.actual m
  let B := fun i => v.retainedMark (some i)
  (K.pair H R A - K.pair H R 0) +
    α * (K.pair m.X (B 1) A - K.pair m.X (B 1) 0) +
    α * (K.pair m.Y (B 0) A - K.pair m.Y (B 0) 0)

theorem retained_quad (i : Fin 2) : QuadPoly (v.retainedMark (some i)) := by
  have t := (has_gate (v.w.step v.d).move).pos
  have l₀ := r.threshold_floor.trans v.w.start
  obtain ⟨w,D,_,d⟩ := (v.d.marks i).here l₀
  change QuadPoly (fun A => (Retained.jet (v.d.φ i) A).im)
  simp_rw [jet_eq t p.room.live (chart_small p).le (v.d.regular i).2 d]
  exact RootJet.quad D (directionMap p.t)

include hu b q e in
theorem read_incoming :
    let d := v.w.splitTests v.d a y
    bondResponse T u d (F.actual m) + mixedResponse T u d =
      Ball.factor v.radius * v.incomingAt T ht u m y F α := by
  let s := v.w.step v.d
  let d := v.w.splitTests v.d a y
  have t := (has_gate s.move).pos
  obtain ⟨C,k⟩ := v.w.edge.solved
  have r₀ : ReferenceLead (d.ref.g 0) m.X α := b.left
  have r₁ : ReferenceLead (d.ref.g 1) m.Y α := b.right
  have i := read_mixed (s:=s) (p₀:=d) (C:=C) k ht T u hu q r₀ r₁
  have h := v.mixed_cutoff T ht u (v.actual_quad m F e)
    (quad_jet (p:=p) t y.valid.2 (y.size.here (r.threshold_floor.trans v.w.start)))
  have h₀ := v.cutoff_formula T ht u m.x e.x (v.retained_quad 1).1 (v.retained_quad 1).2
  have h₁ := v.cutoff_formula T ht u m.y e.y (v.retained_quad 0).1 (v.retained_quad 0).2
  dsimp only at h h₀ h₁
  change bondResponse T u d (F.actual m) + mixedResponse T u d = _
  rw [i]
  unfold incomingAt
  dsimp only
  erw [show bondResponse T u d (F.actual m) = _ from h,h₀,h₁]
  unfold realJet
  ring

#print axioms retained_quad
#print axioms read_incoming
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
