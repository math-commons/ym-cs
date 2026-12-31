import ParityBondHistory
/-!
# The three imaginary fields on arbitrary tangents

The two marks use the unmodified conditional means. The connected field
uses the full conditional covariance and inherited mean. A constant
subtraction from the latter disappears in the symmetric difference.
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
open Retained Torus.WilsonLoop.Marked
variable {D : Frame r X z} (k : Option (Fin 2))

def Frame.insertion (d : Frame r X z) (k : Option (Fin 2)) : Field d.grid → ℂ :=
  match k with
  | some i => d.state.φ i
  | none => d.state.ψ

theorem Frame.read_insertion (h : 0 < p.t) (b : r.threshold ≤ D.scale)
    {V : ℝ → Field D.grid} {A : D.Tangent}
    (a : atIdentity V (vel (asSpace A))) :
    Tendsto (Probe.second (fun t => D.insertion k (V t))) (𝓝[≠] 0)
      (𝓝 (jet (D.insertion k) A)) := by
  have m := r.threshold_floor.trans b
  cases k with
  | some i => exact jet_read (p:=p) (D.state.regular i).2 h ((D.state.marks i).here m) a
  | none => exact jet_read (p:=p) D.state.valid.2 h (D.state.bond.here m) a

namespace Passage
variable (v : Passage r X z ρ) (T : v.Core) (ht : 0 < τ) (A : v.last.Tangent)

def outgoing (k : Option (Fin 2)) : Field v.w.M → ℂ :=
  match k with
  | some i => v.w.means v.d i
  | none => v.w.connected v.d

def generated (k : Option (Fin 2)) (U : Field v.w.M) : ℂ :=
  v.outgoing k U - v.first.insertion k (v.w.E.center U)

theorem insertion_near :
    ∃ b : ℂ, v.last.insertion k =ᶠ[𝓝 1] fun U => v.outgoing k U - b := by
  have d := near_chart (N:=v.w.M) (p:=p) (has_gate (v.w.step v.d).move)
  cases k with
  | some i =>
    refine ⟨0,?_⟩
    filter_upwards [d] with U hU
    rw [sub_zero]
    exact v.exactStep.raw i U (in_patch hU)
  | none =>
    exact ⟨v.w.connected v.d 1,d.mono fun U hU => v.exactStep.centered U (in_patch hU)⟩

include ht in
theorem insertion_step :
    jet (v.last.insertion k) A = jet (v.first.insertion k) (lowLift v.w.D A) +
      jet (v.generated k) A := by
  have b := Clover.path_tangent A
  have t := (has_gate (v.w.step v.d).move).pos
  have m := Frame.read_insertion (D:=v.first) k t v.w.start (v.accepted_move ht b)
  have n := Frame.read_insertion (D:=v.last) k t v.w.floor b
  obtain ⟨c,e⟩ := v.insertion_near k
  have d := probe_germ (e.comp_tendsto (identity_limit b))
  simp only [Function.comp_def,probe_const] at d
  have h : jet (v.generated k) A = jet (v.last.insertion k) A -
      jet (v.first.insertion k) (lowLift v.w.D A) := by
    apply Tendsto.limUnder_eq
    apply ((n.congr' d).sub m).congr
    intro u
    exact Probe.second_sub
  rw [h,add_sub_cancel]

#print axioms Frame.read_insertion
#print axioms insertion_near
#print axioms insertion_step
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
