import FlagArea
/-!
# The small-area condition controls the full flagged estimate on boxes of any size
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open Torus.WilsonLoop Torus.WilsonLoop.Time MomentCap Mirror
open LatticePaths Torus.Vacuum Bridge Torus.WilsonLoop.Average
open scoped Matrix.Norms.L2Operator
namespace Detour
variable {β r d δ : ℝ} {k : ℤ} {e : Place N}

variable {t : Stamp N} {L : List (Layer N 2)}

variable {I : Type} {W : I → Shape} {b : I → ℝ} {f : Filter I} {n : I → ℕ}

def unitError (β : ℝ) := amount (Real.sqrt (4*radiusAt 0 β)) (1/β^2)

lemma price_upper : ∀ᶠ β : ℝ in atTop, unitError β ≤ 4 * Real.sqrt (4*radiusAt 0 β) := by
  filter_upwards [eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with β h u
  have p : 0 < β := zero_lt_one.trans h
  have q : 1/β^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have e : 1/β^2 ≤ Real.sqrt (4*radiusAt 0 β) := by
    apply (one_div_le_one_div_of_le p (by nlinarith : β ≤ β^2)).trans
    refine (Real.le_sqrt (by positivity) (mul_nonneg (by norm_num) (radius_pos 0 h).le)).mpr ?_
    norm_num [radiusAt]
    field_simp
    nlinarith
  unfold unitError amount
  linarith only [e,mul_le_mul_of_nonneg_left q (Real.sqrt_nonneg (4*radiusAt 0 β))]

theorem small (c : Tendsto b f atTop) (z : ∀ᶠ j in f, EvenBox (W j)) (k : ℤ)
    (a : SmallCost b f n) (R : I → ℂ)
    (e : ∀ᶠ j in f, Tail (W j) (b j) k (radiusAt 0 (b j)) (1/(b j)^2) →
      0 < radiusAt 0 (b j) → ‖R j‖ ≤ n j * unitError (b j)) :
    Tendsto R f (𝓝 0) := by
  have y := (Time.price_limit 0 a).const_mul 4
  rw [mul_zero] at y
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ y
  filter_upwards [z,e,c.eventually (tails k 0),c.eventually (eventually_gt_atTop 1),
    c.eventually price_upper] with j d h g v w
  refine (h (g _ d) (radius_pos 0 v)).trans ?_
  rw [mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)

#print axioms price_upper
#print axioms small

end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
