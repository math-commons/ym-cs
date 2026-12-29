import FrameSlope
import PulseMatrix

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable (y v : Space2 l M)

def turn (y v : Space2 l M) : Space2 l M :=
  WithLp.toLp 2 fun e => WithLp.toLp 2 (RawFrame.actual (y e) (v e))

lemma turn_origin : turn y 0 = y := by
  apply PiLp.ext
  intro e
  apply PiLp.ext
  intro c
  exact congrFun (RawFrame.still (y e)) c

lemma turn_raw :
    turn y v = rawCoord l M (displace l M (rawPoint y) v.ofLp) := by
  apply PiLp.ext
  intro e
  apply PiLp.ext
  intro c
  change RawFrame.actual (y e) (v e) c = coord (displace l M (rawPoint y) v.ofLp) e.val c
  simp only [coord,displace,e.property,rawPoint,lift,fill]
  rfl

lemma smooth_turn : ContDiffAt ℝ ω (turn y) 0 := by
  rw [contDiffAt_piLp]
  intro e
  rw [contDiffAt_piLp]
  intro c
  have p : ContDiffAt ℝ ω (fun v : Space2 l M => (v e).ofLp) 0 :=
    contDiffAt_pi.mpr fun j => (contDiffAt_piLp 2).mp ((contDiffAt_piLp 2).mp
      (contDiffAt_id (𝕜 := ℝ) (n := ω) (x := (0 : Space2 l M))) e) j
  exact ContDiffAt.comp (g := fun z => RawFrame.actual (y e) z c) _
    (RawFrame.regular (y e) c) p

def frame : Op l M := (fderiv ℝ (turn y) 0).toLinearMap

lemma frame_entry : frame y v i.1 i.2 =
    (RawFrame.B (y i.1)).mulVec (v i.1) i.2 := by
  let p := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℝ) i.2).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Free l M => Colour.Triple) i.1)
  have a : HasFDerivAt (turn y) (fderiv ℝ (turn y) 0) ((0:ℝ) • v) := by
    rw [zero_smul]
    exact ((smooth_turn y).differentiableAt (by simp)).hasFDerivAt
  have d := (p.hasFDerivAt.comp _ a).comp_hasDerivAt (l := p ∘ turn y)
    (l' := p.comp (fderiv ℝ (turn y) 0)) 0 (ray_linear v)
  exact d.unique (RawFrame.velocity (y i.1) (v i.1) i.2)

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
