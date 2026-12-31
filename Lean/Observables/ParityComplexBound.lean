import ParityComplexUpdate
/-!
# A uniform error for the local covariance formula, including two small insertions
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


open YMCS.Curvature
variable (hu : Propagation.Box u)

def smallCharge (r : Rule p) := r.oddK ^ 2 * powerPrice p.ε 2

def scalarCharge (r : Rule p) :=
  r.passed * Scales.price r.c 2 + (r.direct + smallCharge r) * Scales.price r.c 5

lemma small_charge_pos (r : Rule p) : 0 < smallCharge r :=
  mul_pos (sq_pos_of_pos r.oddK_pos) (powerPrice_pos p.room.scale 2)

lemma scalar_charge_pos (r : Rule p) : 0 < scalarCharge r := by
  have := r.passed_pos
  have := r.direct_pos
  have := small_charge_pos r
  have := r.decay
  unfold scalarCharge Scales.price
  positivity

lemma double_small :
    (v.w.step v.d).pairError (r.oddLeaf z v.w.β) (r.oddLeaf z v.w.β) 1 ≤
      smallCharge r * z * (v.w.x^5 * exp (-(r.c*v.w.x))) := by
  have f := v.w.fp
  have e := v.w.xp
  have b := r.oddK_pos
  have y := powerPrice_pos p.room.scale 2
  have i := (v.w.decay_pair v.d).trans v.w.decay_double
  rw [PairStep.pairError,v.w.odd_leaf]
  change r.oddK * v.w.x^3 * (r.oddK * v.w.x^3) * exp (-(v.w.step v.d).separation) *
    (powerPrice p.ε 2 / v.w.F^1) ≤ _
  calc
    _ ≤ r.oddK * v.w.x^3 * (r.oddK * v.w.x^3) * exp (-(r.c*v.w.x)) *
        (powerPrice p.ε 2 / v.w.F^1) := by gcongr
    _ = _ := by unfold smallCharge Layer.x; field_simp

theorem scalar_bound :
    scalarTail (v.w.splitTests v.d a y) ≤ scalarCharge r * z := by
  have z₀ := v.w.hz
  have h := v.w.xp
  refine (add_le_add (v.w.shift_scalar v.d)
    (add_le_add (v.w.pair_scalar v.d) v.double_small)).trans ?_
  have j := Scales.monomial r.decay h.le 5
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (Scales.monomial r.decay h.le 2) (mul_pos r.passed_pos z₀).le)
    (add_le_add (mul_le_mul_of_nonneg_left j (mul_pos r.direct_pos z₀).le)
      (mul_le_mul_of_nonneg_left j (mul_pos (small_charge_pos r) z₀).le))).trans_eq ?_
  unfold scalarCharge
  ring

#print axioms small_charge_pos
#print axioms scalar_charge_pos
#print axioms double_small
#print axioms scalar_bound
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
