import ParityIntegral
import SlopeSign

/-!
# A sufficient first-order comparison for a level-one signal

The mesh tends to zero at each fixed positive physical distance. Only
after that limit do the distances shrink. The two line limits and the
comparison with the interacting integral are explicit hypotheses.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology
namespace YMCS.Torus.ParityClover
open YMCS.Terminal.Band.SlopeSign

variable {g L : ℝ} {t : ℕ → ℝ}

def distance (L t : ℝ) := 2 * t * L

lemma Geometry.distance_pos {u : ℝ} (h : Geometry L u) : 0 < distance L u :=
  mul_pos (mul_pos (by norm_num) h.time) h.side

/-- Three colors and two cross pairings, with the first field at positive
time. Here g is g₃² and slope is the alternating spin-bubble derivative. -/
def coefficient (g : ℝ) := 6 * (-(1 / (4*π))) * (g * slope / (16*π))

theorem coefficient_neg (hg : 0 < g) : coefficient g < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
    (neg_neg_of_pos (by positivity))) (div_pos (mul_pos hg slope_pos) (by positivity))

/-- The exact value conjectured in the smooth-field argument is optional. -/
theorem coefficient_of_degree (g : ℝ)
    (degree : (∫ q, YMCS.Terminal.Band.radial q ∂YMCS.Terminal.Band.measureBox) =
      -2 * π^2) :
    coefficient g = -(3*g)/(32*π^3) := by
  unfold coefficient YMCS.Terminal.Band.SlopeSign.slope
  rw [degree]
  field_simp
  ring

/-- Data required from a calculation on one cube. E is the scaled
transverse 00 line. B is the scaled imaginary 01 line divided by the
physical separation. The comparison error in the d⁶ pair is o(d).

The line arrays are parameters. This structure makes no assertion that a
blocking construction with these properties has already been supplied. -/
structure Comparison (g L : ℝ) (t : ℕ → ℝ) where
  shrink : Tendsto t atTop (𝓝 0)
  geom : ∀ j, Geometry L (t j)
  mesh : ℕ → ℕ → Observation L 2
  fine : ∀ j, Tendsto (mesh j) atTop (approach fieldNode (sites L (t j)))
  E : ℕ → ℕ → ℝ
  B : ℕ → ℕ → ℝ
  evenLimit : ℕ → ℝ
  oddLimit : ℕ → ℝ
  even_mesh : ∀ j, Tendsto (E j) atTop (𝓝 (evenLimit j))
  odd_mesh : ∀ j, Tendsto (B j) atTop (𝓝 (oddLimit j))
  maxwell : Tendsto evenLimit atTop (𝓝 (-(1 / (4*π))))
  wilson : Tendsto oddLimit atTop (𝓝 (g * slope / (16*π)))
  error : ℕ → ℝ
  small : Tendsto error atTop (𝓝 0)
  compare : ∀ᶠ j in atTop, ∃ᶠ n in atTop,
    let d := distance L (t j)
    let o := mesh j n
    |d^6 * (numerator g o / scale g o) - d * (6 * E j n * B j n)| ≤ d * error j

namespace Comparison

variable (hg : 0 < g) (c : Comparison g L t)

theorem continuum_error :
    ∀ᶠ j in atTop, |distance L (t j)^5 * (mixed hg (c.geom j) 1).im -
      6 * c.evenLimit j * c.oddLimit j| ≤ c.error j := by
  filter_upwards [c.compare] with j hj
  let d := distance L (t j)
  have f := (bare_limit hg (c.geom j)).comp (c.fine j)
  have b := (((c.even_mesh j).const_mul 6).mul (c.odd_mesh j)).const_mul d
  have a := le_of_tendsto_of_frequently (((f.const_mul (d^6)).sub b).abs) hj
  change |d^6 * (mixed hg (c.geom j) 1).im - d * (6 * c.evenLimit j * c.oddLimit j)| ≤
    d * c.error j at a
  have hd : 0 < d := (c.geom j).distance_pos
  rw [show d^6 = d*d^5 by ring, mul_assoc, ← mul_sub, abs_mul, abs_of_pos hd] at a
  exact (mul_le_mul_iff_right₀ hd).mp a

theorem scaled_limit :
    Tendsto (fun j => distance L (t j)^5 * (mixed hg (c.geom j) 1).im)
      atTop (𝓝 (coefficient g)) := by
  have q := (c.maxwell.const_mul 6).mul c.wilson
  let D := fun j => distance L (t j)^5 * (mixed hg (c.geom j) 1).im -
    6 * c.evenLimit j * c.oddLimit j
  have hd : Tendsto D atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (by simpa only [Real.norm_eq_abs, D] using c.continuum_error hg) c.small
  simpa only [D, sub_add_cancel, zero_add, coefficient] using hd.add q

/-- The signed level-one comparison would give a witness at arbitrarily
small fixed positive separations, independently of any mass-gap criterion. -/
theorem signal : ∀ᶠ j in atTop, Signal hg (c.geom j) := by
  have e := (c.scaled_limit hg).eventually (gt_mem_nhds (coefficient_neg hg))
  filter_upwards [e] with j hj
  apply signal_of_negative
  exact neg_of_mul_neg_right hj (pow_nonneg (c.geom j).distance_pos.le 5)

include c in
theorem arbitrarily_short {ε : ℝ} (he : 0 < ε) :
    ∃ u : ℝ, ∃ h : Geometry L u, distance L u < ε ∧ Signal hg h := by
  have f : Tendsto (fun j => distance L (t j)) atTop (𝓝 0) := by
    simpa only [distance, mul_zero, zero_mul] using (c.shrink.const_mul 2).mul_const L
  obtain ⟨j, small, ok⟩ := ((f.eventually (gt_mem_nhds he)).and (c.signal hg)).exists
  exact ⟨t j, c.geom j, small, ok⟩

end Comparison

#print axioms coefficient_neg
#print axioms coefficient_of_degree
#print axioms Comparison.scaled_limit
#print axioms Comparison.arbitrarily_short

end YMCS.Torus.ParityClover
end
