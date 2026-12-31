import ParityDriftPath
import ParityDriftPhysical
/-!
# Phase of the physical relative source along a joint ray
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
namespace Phase
open scoped ContDiff
open Torus.Vacuum.Germ Torus.WilsonLoop.Marked.Ball.Slot
local notation "phaseOf" => Torus.ParityClover.Bare.turn
variable {V : ℝ → Field N} {A : Fields N}
variable {d : Frame r X z} {J : Laws d.grid} {m : d.Response}
open Retained Flow

lemma MeasuresPhase.distinct {D : Field N → ℂ} {f : Fields N → ℝ}
    (e : MeasuresPhase D f) : phaseOf (D 1) ≠ 0 := by
  obtain ⟨_,_,k⟩ := e _ 0 (Clover.path_tangent _) (smooth_path _)
  obtain ⟨t,h⟩ := k.exists
  intro z
  simp only [z,div_zero] at h
  exact Complex.exp_ne_zero _ h.symm

#print axioms MeasuresPhase.distinct
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end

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

def sourceTurn (t : ℝ) :=
  phaseOf (physicalSource v.G v.P.t (t • u) (t • atSource s.p.s₂ v.P Y))

include old ht e in
theorem physical_difference :
    AngleLimit (sourceTurn v u Y)
      (f (localLow s u + Bare.highField T Y) - f (localLow s u)) := by
  obtain ⟨V,a,b,k⟩ := smooth_joint old ht T u Y
  have m := e V _ a b
  have h : atIdentity (movingCenter s u) (vel (asSpace (localLow s u))) :=
    chart_ray s.cut old ht (has_gate s.move) u
  have d := e _ _ h (smooth_low u)
  rw [← sub_sub_sub_cancel_right _ _ (f 0)]
  apply m.ratio d
  have l : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear u).continuousAt.tendsto
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [k,l.eventually (Metric.closedBall_mem_nhds 0 s.p.room.live),
    shrink_box Y (div_pos s.p.room.scale s.pos)] with t eq q y
  have small : ‖t • u‖ ≤ s.p.c := by simpa using q
  obtain ⟨R⟩ := Resolution.low_form (s:=s) (t • u) small
  have g : t • atSource s.p.s₂ v.P Y = atSource s.p.s₂ v.P (t • Y) := by
    rw [atSource,atSource,smul_comm]
    rfl
  rw [sourceTurn,g,v.relative_phase _ small R _ y,div_div_div_cancel_right₀ e.distinct,eq R]
  rfl

#print axioms physical_difference
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
