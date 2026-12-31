import ParityEarlyFaded
/-!
# One power of the blocking factor saved on each classical transport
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

variable {a : Fin 2} {n : ℕ} {D E : Frame r X z}

namespace Passage
variable (v : Passage r X z ρ) (ht : 0 < τ) (b : Fin 2)
variable (f : v.first.Tangent → ℝ)
open Phase

lemma faded_price (n : ℕ) :
    (r.oddD + r.oddH) * (z*v.first.scale)^3 / (l.val:ℝ)^n / (l.val:ℝ)^4 =
    (r.oddD + r.oddH) * (z*v.last.scale)^3 / (l.val:ℝ)^(n+1) := by
  rw [← v.ratio,pow_succ]
  field_simp
  ring

include ht in
theorem faded_next (u : v.first.Faded a n f) :
    v.last.Faded a (n+1) (fun B => f (lowLift v.w.D B)) := by
  obtain ⟨φ,g,c,k⟩ := u
  have e : OnOrbits p (φ ∘ v.w.lift) := center_orbits (v.w.step v.d).move v.w.edge.center g
  have d := (c.advance v.w.edge).agree (g:=push v φ) 0 (by
    intro U h
    rw [sub_zero]
    exact extend_on e h)
  rw [v.faded_price n] at d
  refine ⟨_,extend_fixed e,d,fun B => ?_⟩
  have w : ∀ᶠ U in 𝓝 (1 : Field v.w.M), push v φ U = φ (v.w.E.center U) := by
    filter_upwards [near_chart (p:=p) (has_gate (v.w.step v.d).move)] with U h
    refine (extend_on e h).trans ?_
    obtain ⟨y,b,rfl⟩ := h
    exact v.w.edge.center.read g b
  have r₀ := Clover.path_tangent B
  have o := probe_germ ((show push v φ =ᶠ[𝓝 1] fun U => φ (v.w.E.center U) from w).comp_tendsto
    (identity_limit r₀))
  have j := jet_read (p:=p) g (has_gate (v.w.step v.d).move).pos
    (c.here (r.threshold_floor.trans v.w.start)) (v.accepted_move ht r₀)
  exact (congrArg Complex.im (j.congr' o.symm).limUnder_eq).trans (k _)

#print axioms faded_price
#print axioms faded_next
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
