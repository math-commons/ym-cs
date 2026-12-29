import AbsoluteMass
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

/-!
# Uniform reference comparison on a fixed terminal grid

The compact space is the product of the terminal links.  The history
index is arbitrary. No volume estimate for a tube of the flat set and
no signed lower bound are assumed.
-/

namespace YMCS.FlatCap

open MeasureTheory Filter Set Real
open scoped Topology

/-- A single energy threshold works even for infinitely many histories.
The phase away from the cap may be defined arbitrarily. -/
theorem uniform {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    {E : X → ℝ} (hc : Continuous E) (hp : ∀ x, 0 ≤ E x)
    {p : I → X → ℂ}
    (flat : ∀ x, E x = 0 → ∀ i, 3 / 4 ≤ (p i x).re)
    (locality : ∀ x, E x = 0 → ∀ᶠ y in 𝓝 x, ∀ i, ‖p i y - p i x‖ ≤ 1/4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, E x ≤ δ → ∀ i, 1/2 ≤ (p i x).re := by
  let U := interior {y : X | ∀ i, 1/2 ≤ (p i y).re}
  have contains (x : X) (hx : E x = 0) : x ∈ U := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [locality x hx] with y hy i
    have v := Complex.re_le_norm (p i x - p i y)
    rw [Complex.sub_re, norm_sub_rev] at v
    linarith only [flat x hx i, hy i, v]
  suffices ∃ δ : ℝ, 0 < δ ∧ ∀ x, E x ≤ δ → x ∈ U by
    obtain ⟨δ,hδ,t⟩ := this
    exact ⟨δ,hδ,fun x hx => interior_subset (t x hx)⟩
  by_cases h : (Uᶜ).Nonempty
  · have hU : IsClosed (Uᶜ) := isClosed_compl_iff.mpr isOpen_interior
    obtain ⟨x, hx, m⟩ := hU.isCompact.exists_isMinOn h hc.continuousOn
    have hx' : 0 < E x := (hp x).lt_of_ne (fun he => hx (contains x he.symm))
    refine ⟨E x/2, by positivity, fun y hy => ?_⟩
    by_contra hy'
    have z : E x ≤ E y := m (show y ∈ Uᶜ from hy')
    linarith
  · exact ⟨1,zero_lt_one, fun x _ => by_contra fun hx => h ⟨x,hx⟩⟩

/-- Rotate by the reference phase, extend densities by zero, and
compare the actual complex integral with the classical integral.
The contribution from outside the good set uses only a supremum. -/
theorem lower {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {w r : X → ℝ} {z : X → ℂ} {a C t : ℝ}
    (ha : 0 ≤ a) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (iw : Integrable w μ) (iz : Integrable z μ)
    (lo : ∀ x, a * w x ≤ r x)
    (hi : ∀ x, r x ≤ C * w x)
    (norm : ∀ x, ‖z x‖ = r x)
    (split : ∀ x, r x / 2 ≤ (z x).re ∨ w x ≤ t)
    (small : (C + a / 2) * t ≤ a / 4 * ∫ x, w x ∂μ) :
    a / 4 * (∫ x, w x ∂μ) ≤ ‖∫ x, z x ∂μ‖ := by
  have d (x : X) : a / 2 * w x - (C + a / 2) * t ≤ RCLike.re (z x) := by
    change _ ≤ (z x).re
    rcases split x with u|u
    · have b := lo x
      linarith [show 0 ≤ (C + a / 2) * t by positivity]
    · have v := Complex.re_le_norm (-z x)
      rw [Complex.neg_re, norm_neg, norm x] at v
      linarith [hi x, mul_le_mul_of_nonneg_left u (show 0 ≤ C + a/2 by positivity)]
  have q := integral_mono ((iw.const_mul (a / 2)).sub (integrable_const ((C+a/2)*t)))
    iz.re d
  simp only [Pi.sub_apply] at q
  rw [integral_sub (iw.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul, integral_re iz] at q
  apply le_trans _ (Complex.re_le_norm _)
  change _ ≤ RCLike.re (∫ x, z x ∂μ)
  linarith

/-- The loss outside a fixed tube can absorb an arbitrary fixed
polynomial lower estimate for the classical Haar integral. -/
theorem tail (k : ℕ) {d A b : ℝ} (hd : 0 < d) (hb : 0 < b) :
    ∀ᶠ β : ℝ in atTop, A * (β ^ k * exp (-(d*β))) ≤ b := by
  have lim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop hd : Tendsto (fun β : ℝ => d*β) atTop atTop)
  have lim' := lim.const_mul (A / d^k)
  rw [mul_zero] at lim'
  filter_upwards [lim'.eventually (gt_mem_nhds hb)] with β hβ
  change A / d^k * ((d*β)^k * exp (-(d*β))) < b at hβ
  refine le_trans (le_of_eq ?_) hβ.le
  rw [mul_pow]
  field_simp

/-- All histories with inverse coupling past one threshold.  The two
independent inputs concerning the phase are needed only on the flat set.
This applies to the complex density divided by its value at identity. -/
theorem reference {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {E : X → ℝ} (hc : Continuous E) (hp : ∀ x, 0 ≤ E x)
    {p z : I → X → ℂ} {w : I → X → ℝ} {B : I → ℝ} {a C c m : ℝ} {k : ℕ}
    (ha : 0 < a) (hC : 0 ≤ C) (hm : 0 < m) (hcost : 0 < c)
    (flat : ∀ x, E x = 0 → ∀ i, 3 / 4 ≤ (p i x).re)
    (locality : ∀ x, E x = 0 → ∀ᶠ y in 𝓝 x, ∀ i, ‖p i y - p i x‖ ≤ 1/4)
    (iw : ∀ i, Integrable (w i) μ) (iz : ∀ i, Integrable (z i) μ)
    (phase : ∀ i x, (z i x).re = (p i x).re * ‖z i x‖)
    (lo : ∀ i x, a * w i x ≤ ‖z i x‖)
    (hi : ∀ i x, ‖z i x‖ ≤ C * w i x)
    (haar : ∀ i, m ≤ B i ^ k * ∫ x, w i x ∂μ)
    (cost : ∀ i x, w i x ≤ exp (-(c * E x * B i))) :
    ∃ b : ℝ, ∀ i, b ≤ B i → a / 4 * (∫ x, w i x ∂μ) ≤ ‖∫ x, z i x ∂μ‖ := by
  obtain ⟨δ, hd, hδ⟩ := uniform hc hp flat locality
  have u := tail k (A := C + a/2) (mul_pos hcost hd) (show 0 < a/4*m by positivity)
  obtain ⟨b,hb⟩ := eventually_atTop.1 (u.and (eventually_gt_atTop 0))
  refine ⟨b, fun i hiB => ?_⟩
  obtain ⟨v,bi⟩ := hb (B i) hiB
  apply lower ha.le hC (exp_pos (-(c*δ*B i))).le (iw i) (iz i) (lo i) (hi i) (fun _ => rfl)
  · intro x
    by_cases hx : E x ≤ δ
    · left
      rw [phase]
      linarith [mul_le_mul_of_nonneg_right (hδ x hx i) (norm_nonneg (z i x))]
    · right
      exact (cost i x).trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (not_le.mp hx).le hcost.le) bi.le)))
  · apply le_of_mul_le_mul_left _ (pow_pos bi k)
    calc
      _ = (C + a / 2) * (B i ^ k * exp (-(c * δ * B i))) := by ring
      _ ≤ a / 4 * m := v
      _ ≤ a / 4 * (B i ^ k * ∫ x, w i x ∂μ) :=
        mul_le_mul_of_nonneg_left (haar i) (by positivity)
      _ = _ := by ring

end YMCS.FlatCap
