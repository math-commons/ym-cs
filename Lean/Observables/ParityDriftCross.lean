import ParityDriftIncoming
/-!
# The first high and first low coefficient equals the phase cross term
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

def mixedSlope (t : ℝ) :=
  Drift.slope v.G v.P.t (atSource s.p.s₂ v.P Y) u t

def relativeTurn (t : ℝ) := sourceTurn v u Y t / sourceTurn v 0 Y t

include c hu hy in
theorem slope_angle :
    AngleLimit (relativeTurn v u Y) (mixedSlope v u Y 0).im := by
  let x := atSource s.p.s₂ v.P Y
  let g := Drift.changeAt v.G v.P.t x u
  have q := v.at_box Y hy
  refine ⟨fun t => (g t).im * t^2,?_,?_⟩
  · have a := Drift.change_limit (G:=v.G) (ε:=v.P.t) hu q
    apply (((Complex.continuous_im.tendsto _).comp a).mono_left
      (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (mul_div_cancel_right₀ (g t).im (pow_ne_zero 2 (show t ≠ 0 from ht))).symm
  have a := Drift.mixed_turn (ε:=v.P.t) v.anchor hu q (Common.moving c)
  filter_upwards [a] with t h
  rw [relativeTurn,sourceTurn,sourceTurn,smul_zero]
  exact h

include old ht e in
theorem incoming_angle :
    AngleLimit (relativeTurn v u Y) (crossTerm f (localLow s u) (Bare.highField T Y)) := by
  have z : localLow s 0 = 0 := by
    simp only [localLow,atField,map_zero,smul_zero]
    funext c y j
    simp [filled,fill]
  have a := physical_difference v old ht T u Y e
  have b := physical_difference v old ht T 0 Y e
  rw [z,zero_add] at b
  exact a.ratio b (Eventually.of_forall fun _ => rfl)

include old ht e c hu hy in
theorem phase_cross :
    (mixedSlope v u Y 0).im = crossTerm f (localLow s u) (Bare.highField T Y) :=
  (slope_angle v u Y c hu hy).unique (incoming_angle v old ht T u Y e)

#print axioms slope_angle
#print axioms incoming_angle
#print axioms phase_cross
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
