import ParityGrid
import CorrelScale

/-!
# Removing rough fields from the level-one parity integral

The denominator throughout is the original signed partition function.
The error estimate is on the integrated source, before taking its
imaginary part. No total-variation bound on the complex measure is used.
-/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory Real
open scoped Topology Matrix.Norms.L2Operator
namespace YMCS.Torus.ParityClover
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut LocalDet SiteCut.Near Vacuum.Forest
open SiteCut.MomentCap

variable {N : Shape} {β a g L : ℝ}

def probe (β : ℝ) (x y : Site N) (U : Field N) :=
  Y β U x diagonal * Y β U y shear

def weakPhase (r β : ℝ) (x y : Site N) : ℝ :=
  ∫ U : Field N, gauge β U * (dirac U).det.im *
    (Y β U x diagonal).re * (Y β U y shear).re * admitted r U ∂prior N

lemma probe_cont (β : ℝ) (x y : Site N) : Continuous (probe β x y) :=
  (Y_continuous β x _).mul (Y_continuous β y _)

lemma weight_cont {r : ℝ} (hr : 0 < r) : Continuous (admitted (N:=N) r) :=
  continuous_finsetProd _ fun e _ =>
    continuous_const.sub ((ramp_bad hr).cont.comp (mark_cont _ e))

lemma weakPhase_eq {r : ℝ} (hr : 0 < r) (β : ℝ) (x y : Site N) :
    weakPhase r β x y = (filtered β 1 (ramp r) (probe β x y)).im := by
  have h : Integrable (fun U => (density β 1 U * probe β x y U) *
      (admitted r U : ℂ)) (prior N) :=
    (((density_continuous β 1).mul (probe_cont β x y)).mul
      (Complex.continuous_ofReal.comp (weight_cont hr))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  refine Eq.trans ?_ (integral_im h)
  unfold weakPhase
  apply integral_congr_ae
  filter_upwards with U
  simp [probe,density,determinant,Y_im,mul_assoc]

lemma signed_error {r q : ℝ} (hr : 0 < r) (hb : 0 ≤ β)
    (h : Probes (N:=N) (errWeight β 1 r) (residue q * ‖Z N β 1‖))
    (x y : Site N) :
    |weakPhase r β x y - phaseIntegral β x y| ≤
      (residue q * (Z N β 1).re) * ((32768*β)*(32768*β)) := by
  have c : Cost (probe β x y) ((32768*β)*(32768*β)) :=
    (Cost.Y_cost x diagonal hb).mul (Cost.Y_cost y shear hb)
  have u := (c _ _ h).read
  rw [error_eq β 1 hr (probe_cont β x y)] at u
  have z : ‖Z N β 1‖ = (Z N β 1).re := by
    conv_lhs => rw [(strict_trace N hb 1).1,Complex.norm_real,
      Real.norm_of_nonneg (strict_trace N hb 1).2.le]
  rw [z] at u
  rw [weakPhase_eq hr, phase_eq, ← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans u

/-- A tunable polynomial error on the signed two-source integral. -/
theorem weak_error {W : ℕ → Shape} {f : ℕ → ℝ} (h : Refinement W f) (p : ℕ) :
    ∀ᶠ j in atTop, ∀ x y : Site (W j),
      |weakPhase (radiusAt (p+2) (f j)) (f j) x y - phaseIntegral (f j) x y| ≤
      (6 * 32768^2 / (f j)^(4*p+8)) * (Z (W j) (f j) 1).re := by
  obtain ⟨D,v⟩ := prices (show (0:ℝ) < 1 by norm_num)
  obtain ⟨C,c⟩ := h.size
  filter_upwards [h.even,c,h.grows.eventually (eventually_ge_atTop ((1:ℤ).natAbs * curvatureCost)),
    h.grows.eventually (payment (le_refl (p+2)) 1 D C),
    ready h 1 (le_refl (p+2))] with j even volume high pay u
  have b := zero_lt_one.trans u.beta
  have a := radius_pos (p+2) u.beta
  have bound := probe_err even v u.beta.le (sub_nonneg.mpr high) (pay _ volume) a
  intro x y
  refine (signed_error a b.le bound x y).trans ?_
  have z := (strict_trace (W j) b.le 1).2
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (residue_small u.small) z.le)
      (by positivity : 0 ≤ (32768*f j)*(32768*f j))).trans_eq ?_
  rw [request, Real.exp_neg, Real.exp_nat_mul, Real.exp_log b,
    show 4*(p+2)+2 = (4*p+8)+2 by omega, pow_add]
  field_simp

/-- Nonvanishing is needed only where the cutoff is nonzero. -/
theorem regular_support (p : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∀ (N : Shape) (U : Field N),
      admitted (radiusAt (p+2) β) U ≠ 0 →
        (dirac U).det ≠ 0 ∧ ‖(dirac U)⁻¹‖ ≤ √2 := by
  filter_upwards [MomentCap.eventual (p+2)] with β h N U hU
  exact ⟨(cap_unit (h N U hU)).ne_zero, inverse_norm (h N U hU)⟩

#print axioms weak_error
#print axioms regular_support

end YMCS.Torus.ParityClover
end
