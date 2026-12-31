import ParityDriftGrid
import ParityPhasePush
/-!
# The imaginary field retained at a cut keeps the fourth-order transport estimate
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
def Frame.Faded (D : Frame r X z) (a : Fin 2) (n : ℕ) (f : D.Tangent → ℝ) :=
  ∃ φ : Field D.grid → ℂ, GaugeFixed φ ∧
    Runs p r.a D.action D.scale X a φ ((r.oddD + r.oddH) * (z*D.scale)^3 / (l.val:ℝ)^n) ∧
    ∀ B, (Retained.jet φ B).im = f B

lemma Frame.Faded.move (e : D = E) (f : D.Tangent → ℝ) (u : D.Faded a n f) :
    E.Faded a n (fun B => f (Frame.pullTangent e B)) := by
  subst E
  exact u

namespace Passage
variable (v : Passage r X z ρ) (ht : 0 < τ) (b : Option (Fin 2))

def retainedMark (B : v.first.Tangent) := (Retained.jet (v.first.insertion b) B).im

private lemma odd_second (φ : ℝ → ℂ) (x : ℝ) :
    (Probe.second (fun t => Complex.I * (φ t).im) x).im = (Probe.second φ x).im := by
  simp [Probe.second,Complex.div_im,pow_two]

theorem retained_faded : v.first.Faded (b.getD 0) 0 (v.retainedMark b) := by
  have t := (has_gate (v.w.step v.d).move).pos
  have a₀ : GaugeFixed (oddPart (v.first.insertion b)) := by
    cases b with
    | some i => exact (valid_parts (v.d.regular i)).2.2
    | none => exact (valid_parts v.d.valid).2.2
  have u : Runs p r.a v.first.action v.first.scale X (b.getD 0)
      (oddPart (v.first.insertion b)) ((r.oddD+r.oddH) * (z*v.first.scale)^3) := by
    have a₁ : 0 < z * v.first.scale := mul_pos v.w.hz v.w.prev.pos
    cases b with
    | some i =>
      exact (v.odd.one i).weaken (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right r.oddH_pos.le) (pow_nonneg a₁.le _))
    | none =>
      refine v.odd.two.weaken (le_trans (mul_le_of_le_one_right
        (mul_nonneg r.oddH_pos.le (pow_nonneg a₁.le 3)) ?_) ?_)
      · exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg r.decay.le a₁.le))
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left r.oddD_pos.le) (pow_nonneg a₁.le _)
  refine ⟨oddPart (v.first.insertion b),a₀,by rw [pow_zero,div_one]; exact u,fun B => ?_⟩
  have l₀ := r.threshold_floor.trans v.w.start
  have j := (Complex.continuous_im.tendsto _).comp
    (jet_read (p:=p) a₀ t (u.here l₀) (Clover.path_tangent B))
  have k := (Complex.continuous_im.tendsto _).comp
    (Frame.read_insertion (D:=v.first) b t v.w.start (Clover.path_tangent B))
  apply tendsto_nhds_unique j
  exact k.congr fun x => (odd_second (fun y => v.first.insertion b (Wilson.path B y)) x).symm

#print axioms Frame.Faded.move
#print axioms retained_faded
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
