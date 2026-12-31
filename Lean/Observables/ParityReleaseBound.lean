import ParityReleaseEscape
/-!
# The full conditioning cost at a step is cubic in the separation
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
namespace Release
open YMCS.Curvature
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
    (a : 0 ≤ C) (vol : owners (w.step d) ≤ C*w.β^3)

def size (r : Rule p) (C : ℝ) :=
  1 + C + C * YMCS.Conditioned.base Colour.Triple + r.inputFactor

def cost (r : Rule p) (C : ℝ) := 37 * factor C * (size r C)^6

lemma unit_base : 1 ≤ YMCS.Conditioned.base Colour.Triple := by
  unfold YMCS.Conditioned.base
  linarith [onePower_pos (E:=Colour.Triple) 2,onePower_pos (E:=Colour.Triple) 4,
    onePower_pos (E:=Colour.Triple) 6]

lemma cost_pos (r : Rule p) (a : 0 ≤ C) : 0 ≤ cost r C :=
  mul_nonneg (mul_nonneg (by norm_num) (factor_pos a).le) (by positivity)

include a vol in
theorem step_bound (small : z ≤ 1) :
    responseCost (escape (w.step d))
      (owners (w.step d) * YMCS.Conditioned.base Colour.Triple) (owners (w.step d))
      (weight (r.leaf z w.β)) (weight (r.leaf z w.β)) (weight (r.bond z w.β))
      (weight (r.oddLeaf z w.β)) (weight (r.oddLeaf z w.β)) (weight (r.oddBond z w.β))
      ≤ cost r C * z^3 * (w.β^27 * exp (-(rate p*w.β))) := by
  have hz := w.hz
  have hb := r.threshold_one.trans w.start
  have u := w.prev.pos
  have y := zero_le_one.trans unit_base
  have q := mul_nonneg a y
  have t := r.input_pos
  have k : 1 ≤ size r C := by unfold size; linarith
  have o : 0 ≤ owners (w.step d) := by unfold owners; positivity
  have e : 0 ≤ escape (w.step d) := radius_pos _ _ _
  let M := size r C * w.β^4
  have lM : 1 ≤ M := one_le_mul_of_one_le_of_one_le k (one_le_pow₀ hb)
  have gm : owners (w.step d) * YMCS.Conditioned.base Colour.Triple ≤ M := by
    refine (mul_le_mul_of_nonneg_right vol y).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul (by unfold size; linarith) (pow_le_pow_right₀ hb (by decide))
      (by positivity) (zero_le_one.trans k)
  have g : owners (w.step d) ≤ M := (le_mul_of_one_le_right o unit_base).trans gm
  obtain ⟨a₁,a₂,a₃,a₄⟩ := r.weighted hz w.start
  have b : z^3 * (r.inputFactor * w.β^4) ≤ z^3*M := by
    unfold M size
    gcongr
    linarith
  have m := response_majorant e (mul_nonneg o y)
    (weight_pos (r.leaf_pos hz w.start)).le (weight_pos (r.bond_pos hz w.start)).le
    (weight_pos (r.oddLeaf_pos hz u)).le (pow_nonneg hz.le 3)
    (pow_le_one₀ hz.le small) lM gm g (a₁.trans b) (a₂.trans b) (a₃.trans b) (a₄.trans b)
  refine m.trans ?_
  have hh := loss_bound w d vol
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 37))
      (pow_nonneg hz.le 3)) (pow_nonneg (zero_le_one.trans lM) 6)) ?_
  unfold M cost
  exact le_of_eq (by ring)

#print axioms cost_pos
#print axioms step_bound
end Release
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
