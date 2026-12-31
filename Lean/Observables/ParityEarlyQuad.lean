import ParityEarlyStep
/-!
# Quadraticity of all three discrepancies, including the retained value at a cut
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


include e in
theorem mixed_poly (α : ℝ) (k : Option (Fin 2)) :
    QuadPoly (mixedGap (D:=v.first) m α k) := by
  have t := (has_gate (v.w.step v.d).move).pos
  have l₀ := r.threshold_floor.trans v.w.start
  have y : QuadPoly (fun B => (Retained.jet (v.first.insertion k) B).im) := by
    obtain ⟨x,g,B,a⟩ : ∃ x, GaugeFixed (v.first.insertion k) ∧
        ∃ B, Rated p x (v.first.insertion k) B := by
      cases k with
      | some j => exact ⟨_,(v.d.regular j).2,_,(v.d.marks j).here l₀⟩
      | none => exact ⟨_,v.d.valid.2,_,v.d.bond.here l₀⟩
    obtain ⟨w,D,_,d⟩ := a
    simp_rw [jet_eq t p.room.live (chart_small p).le g d]
    exact RootJet.quad D (directionMap p.t)
  have q₀ : QuadPoly (m.mixedField k) := by
    cases k with
    | none => exact ⟨m.hxy,e.hxy⟩
    | some j =>
      fin_cases j
      · exact ⟨m.hx,e.hx⟩
      exact ⟨m.hy,e.hy⟩
  have q₁ : QuadPoly (fun _ : v.first.Tangent => m.mixedField k 0) :=
    ⟨.const _,by intro x y; ring⟩
  exact y.sub ((q₀.sub q₁).scale (mixedScale α k))

#print axioms mixed_poly
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
