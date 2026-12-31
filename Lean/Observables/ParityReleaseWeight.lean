import ParitySignedRelease
import JetSplitHistory
import ParityReleasePrice
/-!
# Cubic separation weights of all six transported entries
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
open Torus.ParityClover.Flow YMCS.Conditioned
variable {β C : ℝ}
namespace Rule

def inputFactor (r : Rule p) :=
  2 * exp 8 * (2*r.D + 2*r.H + r.oddD + r.oddH)

lemma input_pos (r : Rule p) : 0 < r.inputFactor := by
  have := r.size
  have := r.H_pos
  have := r.oddD_pos
  have := r.oddH_pos
  unfold inputFactor
  positivity

theorem weighted (r : Rule p) (hz : 0 < z) (hb : r.threshold ≤ β) :
    weight (r.leaf z β) ≤ z^3 * (r.inputFactor * β^4) ∧
    weight (r.bond z β) ≤ z^3 * (r.inputFactor * β^4) ∧
    weight (r.oddLeaf z β) ≤ z^3 * (r.inputFactor * β^4) ∧
    weight (r.oddBond z β) ≤ z^3 * (r.inputFactor * β^4) := by
  have b := r.threshold_one.trans hb
  have u := zero_lt_one.trans_le b
  have k := r.size
  have l₀ := r.H_pos
  have a := r.oddD_pos
  have f := r.oddH_pos
  have m := (r.mult_bounds hb).2
  have v := (r.mult_bounds hb).1
  have e : exp (-(r.c*(z*β))) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg r.decay.le (mul_pos hz u).le))
  let K := 2*r.D + 2*r.H + r.oddD + r.oddH
  have norm (x : ℝ) (t : x ≤ K) : 2*exp 8*(x*z^3*β^4) ≤ z^3*(r.inputFactor*β^4) :=
    (show 2*exp 8*(x*z^3*β^4) ≤ 2*exp 8*(K*z^3*β^4) by gcongr).trans_eq (by
      unfold inputFactor K; ring)
  unfold weight leaf bond oddLeaf oddBond units
  refine ⟨?_,?_,?_,?_⟩
  · refine le_trans ?_ (norm (2*r.D) (by unfold K; linarith))
    rw [show 2*r.D*z^3*β^4 = r.D*(β*(z*β)^3)*2 by ring]
    gcongr
  · refine le_trans ?_ (norm (2*r.H) (by unfold K; linarith))
    rw [show 2*r.H*z^3*β^4 = r.H*(β*(z*β)^3)*2*1 by ring]
    gcongr
  · refine le_trans ?_ (norm r.oddD (by unfold K; linarith))
    rw [mul_pow,← mul_assoc r.oddD]
    gcongr
    norm_num
  · refine le_trans ?_ (norm r.oddH (by unfold K; linarith))
    rw [mul_pow,← mul_assoc r.oddH,← mul_one (r.oddH*z^3*β^4)]
    gcongr
    norm_num

#print axioms input_pos
#print axioms weighted
end Rule
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
