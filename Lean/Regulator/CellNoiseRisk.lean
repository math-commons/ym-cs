import CellNoiseCut
import CellScanPriced
import NoiseRatio
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
open Prediction Cells Schur.Estimate LatticePaths
variable {M : Shape} {l : ℕ+} {s z R B τ D : ℝ} {F : Field M → ℝ}
variable {I : Laws (fine l M)}

lemma normalized_add {f g : Test M} (a : Integrable F (prior M)) (w : ∀ U, 0 ≤ F U)
    (h : 0 < z) (u : z = ∫ U, F U ∂prior M) (j : ∀ U, f.w U ≤ R + g.w U) :
    (∫ U, F U * f.w U ∂prior M) / z ≤ R + (∫ U, F U * g.w U ∂prior M) / z := by
  have e : R = (∫ U, F U * R ∂prior M) / z := by
    rw [integral_mul_const,← u]
    field_simp
  conv_rhs => lhs; rw [e]
  rw [← add_div,← integral_add (a.mul_const _) (g.weight a)]
  apply div_le_div_of_nonneg_right _ h.le
  refine integral_mono (f.weight a) ((a.mul_const _).add (g.weight a)) ?_
  intro U
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (j U) (w U)

theorem noise_chances (q : I.good) (h : I.positive) (p : 0 ≤ s) (ρ : ℝ) (f : Test M) :
    chancesOf I (rejectOr (guardNoise l M ρ) p f) ≤
      both (noiseCost M s ρ) + chancesOf (I.out (Cut.whole l M) p) f := by
  rw [← back_chances]
  exact ⟨normalized_add I.ie (fun U => (q U).left) h.1 rfl (noise_point p ρ f),
    normalized_add I.ip (fun U => (q U).right) h.2 rfl (noise_point p ρ f)⟩

/-- The mismatch cap is measured at the output inverse coupling B. -/
def noiseAllowance (τ D δ B : ℝ) := 2*τ*(log D+4*log B+δ)/B

lemma noise_risk (ht : 0 < τ) (hb : τ ≤ B) (hd : 0 < D)
    (g : ∀ s : ℝ, 1 ≤ s → normal (s/2)/normal s ≤ D) (M : Shape) (δ : ℝ) :
    noiseCost M (B/τ) (noiseAllowance τ D δ B) ≤ risk M δ B := by
  have b := ht.trans_le hb
  have j := g _ ((one_le_div ht).mpr hb)
  have e : exp (-(B/τ/2*noiseAllowance τ D δ B)) = exp (-δ)/B^4/D := by
    rw [noiseAllowance,show -(B/τ/2*(2*τ*(log D+4*log B+δ)/B)) =
      -δ-4*log B-log D by field_simp; ring,exp_sub,exp_sub,exp_log hd,
      show (4:ℝ) = ↑(4:ℕ) by norm_num,exp_nat_mul,exp_log b]
  have v := count_pos M
  unfold noiseCost risk
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ 3*count M)) (exp_pos _).le) ?_
  rw [e]
  exact le_of_eq (by field_simp)
end
end YMCS.Torus.Vacuum.Forest
