import ParitySurvival

/-!
# A single unnormalized signed integral for the remaining comparison

At every fixed separation use the *same* weak-plaquette filter on the
two insertions and the vacuum subtraction. The latter carries the real
part of the determinant. This is a linear test of the signed density and
does not take the absolute value of the field-by-field errors.
-/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
namespace YMCS.Torus.ParityClover
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open MomentCap

def remainder {N : Shape} (β r d a c : ℝ) (x y : Site N) : ℝ :=
  ∫ U : Field N, admitted r U * gauge β U *
    (d^5 * (Y β U x diagonal).re * (Y β U y shear).re * (dirac U).det.im -
      c * a^6 * (dirac U).det.re) ∂prior N

theorem remainder_eq {N : Shape} {r : ℝ} (hr : 0 < r) (β d a c : ℝ) (x y : Site N) :
    remainder β r d a c x y = d^5 * weakPhase r β x y - c * (weakZ N β r * a^6) := by
  have e := dirac_continuous (N:=N) |>.matrix_det
  have f := (((((gauge_continuous β).mul (Complex.continuous_im.comp e)).mul
    (Complex.continuous_re.comp (Y_continuous β x diagonal))).mul
    (Complex.continuous_re.comp (Y_continuous β y shear))).mul (weight_cont hr))
  have g := ((gauge_continuous β).mul (Complex.continuous_re.comp e)).mul (weight_cont hr)
  have u : Integrable (fun U : Field N => gauge β U * (dirac U).det.im *
      (Y β U x diagonal).re * (Y β U y shear).re * admitted r U) (prior N) :=
    f.integrable_of_hasCompactSupport (μ:=prior N) (.of_compactSpace _)
  have v : Integrable (fun U : Field N => gauge β U * (dirac U).det.re * admitted r U)
      (prior N) := g.integrable_of_hasCompactSupport (μ:=prior N) (.of_compactSpace _)
  refine Eq.trans ?_ ((integral_sub (u.const_mul (d^5)) (v.const_mul (c*a^6))).trans ?_)
  · apply integral_congr_ae
    filter_upwards with U
    ring
  rw [integral_const_mul,integral_const_mul]
  unfold weakPhase weakZ
  ring

namespace Grid
variable {g L : ℝ} (m : ℕ+) (hL : 0 < L)

/-- The scalar c subtracted against the vacuum is the reference Gaussian
answer plus the allowed loss. -/
def defect (p : ℕ) (g : ℝ) (j : ℕ) :=
  let o := obs m j hL
  let f := coupling m hL g j
  remainder f (radiusAt (p+2) f) (distance L (fraction m)) o.grid.a
    (model m g j + reserve g) (o.node 0) (o.node 1)

theorem defect_test (hg : 0 < g) (p : ℕ) :
    ∀ᶠ j in atTop, defect m hL p g j ≤ 0 ↔ excess m hL p g j ≤ reserve g := by
  filter_upwards [weakScale_pos m hL hg p,
    (refinement m hL hg).grows.eventually (eventually_gt_atTop 1)] with j z f
  simp only [defect, remainder_eq (radius_pos _ f), excess, weakPair]
  rw [sub_nonpos, sub_le_iff_le_add, div_le_iff₀ z, add_comm (reserve g)]
  rfl

theorem signal_of_defect (hg : 0 < g) (p : ℕ)
    (h : ∃ᶠ j in atTop, defect m hL p g j ≤ 0) : Signal hg (geom m hL) :=
  survival m hL hg p ((h.and_eventually (defect_test m hL hg p)).mono fun _ u => u.2.mp u.1)

#print axioms remainder_eq
#print axioms defect_test
#print axioms signal_of_defect

end Grid
end YMCS.Torus.ParityClover
end
