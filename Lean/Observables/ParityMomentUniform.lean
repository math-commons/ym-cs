import ParityMomentVolume
/-!
# Uniform anchor budget from the tuning and Gaussian ball radius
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
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M) (i : Fin 2)

open YMCS.Curvature.Jet Torus.ParityClover.Flow
variable (hu : disk (atLow u)) (hy : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))
    {b : ℝ} (a₀ : s.TestField i (s.φ i) b)

open YMCS.Degrees PairStep.Inherited.Resolution
variable (d : Propagation.Box u)

open Phase
variable {p₀ : PairStep.Split a} (q : p₀.Terms) (shared : q.Shared)
    {f g h : Fields (Cells.fine s.l s.M) → ℝ} (e : MeasuresPhase s.laws.a h)
    (m : ReferenceLead (p₀.ref.g 0) f α) (n : ReferenceLead (p₀.ref.g 1) g α)

open YMCS.Conditioned Drift
variable (unit : ∀ j, ‖Y j‖ ≤ 1)

open YMCS.Degrees

def anchorCap (p : Setup l τ 1) :=
  (1/4 * highRadius p.s₂ / p.ε) / (rootPrice p.s₂ * weightLoss p.s₂)

theorem anchor_cap : v.C ≤ anchorCap s.p := by
  have p := s.p.s₂.disk.data.pos
  have e : 0 < s.p.s₂.r/2 := by positivity
  have z : 0 < rootPrice s.p.s₂ := by
    have t : 0 < 1 - exp (-(s.p.s₂.r/2)/3) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    unfold rootPrice YMCS.RootCount.price
    positivity
  have r := mul_pos z (weightLoss_pos s.p.s₂)
  have h := (div_le_iff₀ v.P.rp).mp v.P.ball
  have w := v.P.tp.trans_le v.P.td
  rw [v.width] at w
  rw [v.width,v.ok.radius] at h
  rw [anchorCap,le_div_iff₀ r,le_div_iff₀ w]
  refine le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ v.ok.price) w.le) h
  rw [supportPrice,mul_comm v.C,← mul_assoc (rootPrice s.p.s₂) (weightLoss s.p.s₂) (max 1 v.C)]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) r.le

def phaseCap (s : PairStep 1) :=
  (Fintype.card (RootIndex s.l s.M):ℝ) * ((1+s.output) * anchorCap s.p)

theorem phase_cap : phaseBox v ≤ phaseCap s := by
  have h : 0 < s.output :=
    pos_of_mul_pos_left (zero_lt_one.trans_eq s.scale.symm) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (anchor_cap v) (by positivity : 0 ≤ 1+s.output))
    (Nat.cast_nonneg _)

#print axioms anchor_cap
#print axioms phase_cap
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
