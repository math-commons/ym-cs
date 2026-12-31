import ParityBondSize
import JetRelayCharge
/-!
# A common scale weight for the two errors in real-pair matching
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
open Retained Torus.WilsonLoop.Marked YMCS.SeriesGradient

def radialCost (p : Setup l τ 1) := 64 / (3*p.ε^2)

lemma radial_pos (p : Setup l τ 1) : 0 < radialCost p := by
  have := p.room.scale
  unfold radialCost
  positivity

namespace Passage
variable (v : Passage r X z ρ)

def decayWeight := v.w.x^6 * exp (-(r.c*v.w.x))

lemma weight_pos : 0 < v.decayWeight := mul_pos (pow_pos v.w.xp _) (exp_pos _)

theorem radial_cost :
    |1 - Ball.factor v.radius| * v.w.F ≤ radialCost p := by
  have h := Ball.covariance_loss (div_pos p.room.scale v.w.he)
    v.w.ε p.ε v.w.he p.room.scale rfl
  have k : v.w.F * v.w.ε^2 = 1 := (v.w.step v.d).scale
  refine (mul_le_mul_of_nonneg_right h v.w.fp.le).trans_eq ?_
  rw [mul_assoc,mul_comm (v.w.ε^2),k,mul_one]
  rfl

theorem angular_cost :
    Resolution.retainedBudget (v.w.step v.d) 2 ≤ r.payPair 0 * v.decayWeight := by
  have k := v.w.pair_pay v.d 0 (by decide)
  rw [pow_zero,mul_one] at k
  exact k

theorem birth_cost :
    (v.w.step v.d).birthCost ≤ v.w.F * (r.pairFactor * v.decayWeight) := by
  refine (v.w.new_price v.d).trans ?_
  have a := v.w.xp
  have b := v.w.fp
  have k := r.pair_pos
  have i := mul_pos r.decay a
  change r.pairFactor * (v.w.F*v.w.x^3) * (v.w.x^3 * exp (-(3*r.c*v.w.x))) ≤ _
  calc
    _ ≤ r.pairFactor * (v.w.F*v.w.x^3) * (v.w.x^3 * exp (-(r.c*v.w.x))) := by
      gcongr
      linarith [r.decay]
    _ = _ := by unfold decayWeight; ring

theorem crossing_bound (a : Reference v.first) (A : v.last.Tangent) :
    |(Retained.jet (v.crossing a) A).re| ≤
      ‖direction p.t A‖^2 * (v.w.F * (r.pairFactor * v.decayWeight)) := by
  let s := (v.w.step v.d).other ((v.w.rawPair v.d a).fixed 0) ((v.w.rawPair v.d a).fixed 1)
  have e : v.crossing a = s.covariance := s.cross_eq.symm
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ((jet_bound (p:=p)
    (has_gate (v.w.step v.d).move).pos s.covariance_regular.2 s.covariance_rated A).trans ?_)
  exact mul_le_mul_of_nonneg_left v.birth_cost (sq_nonneg _)

#print axioms radial_pos
#print axioms weight_pos
#print axioms radial_cost
#print axioms angular_cost
#print axioms birth_cost
#print axioms crossing_bound
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
