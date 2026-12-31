import ParityWeak

/-!
# Normalization on the weak plaquettes at signed level one

Use the real part of the restricted partition function. The same soft
cutoff as for the two sources is placed on every plaquette. Its ratio to
the original partition function tends to one.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace YMCS.Torus.ParityClover
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap SiteCut.Near LocalDet Vacuum.Forest

def weakZ (N : Shape) (β r : ℝ) : ℝ :=
  ∫ U : Field N, gauge β U * (dirac U).det.re * admitted r U ∂prior N

theorem weakZ_eq (N : Shape) (β : ℝ) {r : ℝ} (hr : 0 < r) :
    weakZ N β r = (capped N β 1 (ramp r)).re := by
  have h : Integrable (fun U : Field N => density β 1 U *
      (admitted r U : ℂ)) (prior N) :=
    ((density_continuous β 1).mul
      (Complex.continuous_ofReal.comp (weight_cont hr))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  refine Eq.trans ?_ (integral_re h)
  unfold weakZ
  apply integral_congr_ae
  filter_upwards with U
  simp [density,determinant]

theorem weakZ_ratio {W : ℕ → Shape} {f : ℕ → ℝ} (h : Refinement W f) (p : ℕ) :
    Tendsto (fun j => weakZ (W j) (f j) (radiusAt (p+2) (f j)) /
      (Z (W j) (f j) 1).re) atTop (𝓝 1) := by
  obtain ⟨D,v⟩ := prices (show (0:ℝ) < 1 by norm_num)
  obtain ⟨C,c⟩ := h.size
  have u := SiteCut.approach (k:=1) (r:=fun j => radiusAt (p+2) (f j))
    (a:=fun j => ramp (radiusAt (p+2) (f j)))
    v h.even h.grows ((request_top (p+2)).comp h.grows)
    (by
      filter_upwards [c,h.grows.eventually (payment (le_refl (p+2)) 1 D C)] with j a b
      exact b _ a)
    (by
      filter_upwards [h.grows.eventually (eventually_gt_atTop 1)] with j b
      exact ramp_bad (radius_pos _ b))
  refine Tendsto.congr' ?_ ((Complex.continuous_re.tendsto (1:ℂ)).comp u)
  filter_upwards [h.grows.eventually (eventually_gt_atTop 1)] with j b
  simp only [Function.comp_apply, value_re _ (zero_lt_one.trans b).le,
    weakZ_eq _ _ (radius_pos _ b)]

namespace Grid
variable {g L : ℝ} (m : ℕ+) (hL : 0 < L)

def weakScale (p : ℕ) (g : ℝ) (j : ℕ) :=
  let f := coupling m hL g j
  weakZ (box m hL j) f (radiusAt (p+2) f) * (grid m j hL).a^6

theorem scale_ratio (hg : 0 < g) (p : ℕ) :
    Tendsto (fun j => weakScale m hL p g j / scale g (obs m j hL)) atTop (𝓝 1) := by
  refine (weakZ_ratio (refinement m hL hg) p).congr ?_
  intro j
  exact (mul_div_mul_right _ _ (pow_pos (grid m j hL).pos 6).ne').symm

def weakPair (p : ℕ) (g : ℝ) (j : ℕ) :=
  let o := obs m j hL
  let f := coupling m hL g j
  distance L (fraction m)^5 *
    weakPhase (radiusAt (p+2) f) f (o.node 0) (o.node 1) / weakScale m hL p g j

theorem weakPair_limit (hg : 0 < g) (p : ℕ) :
    Tendsto (weakPair m hL p g) atTop
      (𝓝 (distance L (fraction m)^5 * (mixed hg (geom m hL) 1).im)) := by
  have t := (inside_limit m hL hg p).div (scale_ratio m hL hg p) one_ne_zero
  rw [div_one] at t
  refine t.congr fun j => ?_
  simp only [Pi.div_apply,inside,weakPair, ← mul_div_assoc]
  exact div_div_div_cancel_right₀ (scale_pos hg (obs m j hL)).ne' _ _

theorem weakScale_pos (hg : 0 < g) (p : ℕ) :
    ∀ᶠ j in atTop, 0 < weakScale m hL p g j := by
  filter_upwards [(scale_ratio m hL hg p).eventually (lt_mem_nhds zero_lt_one)] with j h
  simpa only [zero_mul] using (lt_div_iff₀ (scale_pos hg (obs m j hL))).mp h

#print axioms weakZ_ratio
#print axioms scale_ratio
#print axioms weakPair_limit
#print axioms weakScale_pos
end Grid
end YMCS.Torus.ParityClover
end
