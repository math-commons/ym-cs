import ParityTraceOrders
/-!
# A scalar test on the unit ball for the connected update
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

variable (v₀ : (v.w.old v.d).Resolution)


def connectedTest (α : ℝ) (δ : ℝ) :=
  let K := (v.edgeOf ht (v.form T)).K
  ∀ u : AngleSlot v.w.M → ℝ, (∀ j, |u j| ≤ 1) →
    |(v.prefixValue u v₀).im - α^2 *
      (m.coupled K none (coarse (v.w.step v.d) u) - m.coupled K none 0)| ≤ δ

local instance traceSpace {M : Shape} : MeasurableSpace (Space2 l M) := borel _
local instance traceSpaceBorel {M : Shape} : BorelSpace (Space2 l M) := ⟨rfl⟩

include e in
theorem fresh_scale (α : ℝ) (A : v.last.Tangent) (t : ℝ) :
    v.fresh T ht m α none (t • A) = t^2 * v.fresh T ht m α none A := by
  let K := (v.edgeOf ht (v.form T)).K
  let L := YMCS.Curvature.Block.Route.lowMap v.w.D
  have z := (v.mixed_poly m e α none).pull L
  have k : (m.advance K).Quadratic :=
    ResponseState.Quadratic.advance L (YMCS.Curvature.Block.Route.highMap (v.form T)) e
  have c := (has_gate (v.w.step v.d).move).pos
  obtain ⟨u,D,_,a⟩ := v.e.bond.here (r.threshold_floor.trans v.w.floor)
  have f : QuadPoly (fun B => (Retained.jet v.e.ψ B).im) := by
    simp_rw [jet_eq c p.room.live (chart_small p).le v.e.valid.2 a]
    exact RootJet.quad D (directionMap p.t)
  have g₀ : QuadPoly (m.advance K).HXY := ⟨(m.advance K).hxy,k.hxy⟩
  have j : QuadPoly (fun _ : v.last.Tangent => (m.advance K).HXY 0) :=
    ⟨.const _,by intro x y; ring⟩
  have b : QuadPoly (mixedGap (D:=v.last) (m.advance K) α none) :=
    f.sub ((g₀.sub j).scale (α^2))
  have h : QuadPoly (v.fresh T ht m α none) := by
    have h₁ : (fun B => mixedGap (D:=v.last) (m.advance K) α none B -
        mixedGap (D:=v.first) m α none (L B)) = v.fresh T ht m α none := by
      funext B
      exact sub_eq_of_eq_add' (v.mixed_update none T ht B m α e)
    rw [← h₁]
    exact b.sub z
  have h₀ : v.fresh T ht m α none 0 = 0 := by
    simp [fresh]
    exact congrArg Complex.im (jet_vanish (v.generated none))
  simpa only [h₀,sub_zero] using h.2.scale h.1 A t

include e in
theorem connected_step {δ : ℝ} (c : v.connectedTest T ht m v₀ α δ) (A : v.last.Tangent) :
    |v.fresh T ht m α none A| ≤ (r.error 1 z v.w.x + δ) * ‖direction p.t A‖^2 := by
  let s := v.w.step v.d
  obtain ⟨u,d,k⟩ := normalize_box (direction p.t A)
  let w := ‖direction p.t A‖
  have g : w • coarse s u = A := by
    erw [← coarse_smul,show w • u = direction s.p.t A from k,coarse_direction]
  have b := v.prefix_control ht u v₀ d
  have j := (Complex.abs_im_le_norm _).trans b.2
  rw [Complex.sub_im] at j
  have h : |v.fresh T ht m α none (coarse s u)| ≤ r.error 1 z v.w.x + δ :=
    (abs_sub_le _ (v.prefixValue u v₀).im _).trans (add_le_add j (c u d))
  have q := v.fresh_scale T ht m e α (coarse s u) w
  erw [g] at q
  rw [q,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

#print axioms fresh_scale
#print axioms connected_step
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
