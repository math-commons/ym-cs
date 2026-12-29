import SourceTelescope
/-!
# Uniform absolute comparison with the torus moment including its own cutoff reference mean
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace MomentCap
open LocalDet Near Vacuum.Forest

variable {β a : ℝ} {k : ℤ} {h : ℕ+} {m n : ℕ}

def reading (a β : ℝ) (k : ℤ) (h : ℕ+) (m : ℕ) (p : Fin n → Torus.Label)
    (v : Fin n → Site N) :=
  regular β k (radiusAt m β) (raw a β k h m p v)

lemma raw_cont (a β : ℝ) (k : ℤ) (h : ℕ+) (m : ℕ) (p : Fin n → Torus.Label)
    (v : Fin n → Site N) : Continuous (raw a β k h m p v) :=
  continuous_finsetProd _ fun _ _ =>
    ((Y_continuous β _ _).sub continuous_const).div_const _

lemma clean_cont (a β : ℝ) (k : ℤ) (h : ℕ+) (p : Fin n → Torus.Label)
    (v : Fin n → Site N) : Continuous (Cost.fieldProduct a β k h p v) :=
  continuous_finsetProd _ fun _ _ =>
    ((Y_continuous β _ _).sub continuous_const).div_const _

lemma split_expectation {P H : Field N → ℂ} (β : ℝ) (k : ℤ)
    (p : Continuous P) (q : Continuous H) :
    expectation β k P - expectation β k H = expectation β k (fun U => P U - H U) := by
  have z := density_continuous (N:=N) β k
  have i : Integrable (fun U => density β k U * P U) (prior N) := (z.mul p).integrable_of_hasCompactSupport (μ:=prior N) (.of_compactSpace _)
  have j : Integrable (fun U => density β k U * H U) (prior N) := (z.mul q).integrable_of_hasCompactSupport (μ:=prior N) (.of_compactSpace _)
  unfold expectation
  rw [← sub_div,← integral_sub i j]
  simp only [mul_sub]

def error (n : ℕ) (β : ℝ) := 36 * 3072^n / β^2

theorem compare_moment (d : Ready N β k m n) (w : Ready (Torus.cube h) β k m n)
    (b : a*β = 4) (p : Fin n → Torus.Label) (v : Fin n → Site N) :
    ‖reading a β k h m p v - moment a β k h p v‖ ≤ error n β := by
  obtain ⟨u,j⟩ := raw_cost w b p v
  have e := d.all _ _ u
  have f := Cost.expectation_bound d.even β k j
  rw [← split_expectation β k (raw_cont _ _ _ _ _ _ _) (clean_cont _ _ _ _ _ _)] at f
  have r := residue_nn (request n β)
  have z := numeric n (zero_lt_one.trans d.beta) (by norm_num : (0:ℝ) ≤ 3072) d.small
  have y := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2048*β^4)
      (mul_le_mul_of_nonneg_right (by norm_num : (2048:ℝ) ≤ 3072) (by positivity : 0 ≤ β^4)) n) r
  refine (norm_sub_le_norm_sub_add_norm_sub _ (expectation β k (raw a β k h m p v)) _).trans
    ((add_le_add e f).trans ?_)
  rw [error]
  rw [div_eq_mul_inv] at z ⊢
  linarith only [y,z]

end MomentCap

end SiteCut

#print axioms SiteCut.MomentCap.raw_cont
#print axioms SiteCut.MomentCap.clean_cont
#print axioms SiteCut.MomentCap.split_expectation
#print axioms SiteCut.MomentCap.compare_moment

end FiveBox
end YMCS.Marked.FiniteLevel
