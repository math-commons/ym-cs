import SectorExit
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

variable {N : Shape} {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
variable {p : Budget} {K J H L v : ℝ} {U : Field M}
variable {ζ : ℂ}

theorem log_threshold (A : ℝ) {a : ℝ} (h : 0 < a) :
    ∀ᶠ B : ℝ in atTop, A + 20*log B ≤ a*B := by
  have k := isLittleO_log_id_atTop.def (show (0:ℝ) < a/40 by positivity)
  filter_upwards [k,eventually_ge_atTop (2*A/a),eventually_ge_atTop 1] with B j m p
  simp only [id,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le p)] at j
  linarith only [(le_abs_self _).trans j,(div_le_iff₀ h).mp m]

lemma expensive {x y : ℝ} (u : x + log 32 ≤ -y) :
    exp x ≤ exp (-y)/32 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 32),← exp_log (by norm_num : (0:ℝ) < 32),
    ← exp_add,exp_le_exp]
  exact u

lemma headroom {x y a R : ℝ} (k : 1 ≤ B) (u : 0 ≤ A)
    (h : 6*A+2*log 32+20*log B ≤ a*B)
    (w : y ≤ A+9/2*log B) (m : x ≤ A-a*B)
    (q : R ≥ a*B-(A+9/2*log B)) (d : T ≤ A) :
    0 ≤ R ∧ exp x + 3/2 * exp (T-R/2) ≤ exp (-y)/8 := by
  have z := log_nonneg k
  have l := log_nonneg (show (1:ℝ) ≤ 32 by norm_num)
  have j : x + log 32 ≤ -y := by linarith
  have e : T-R/2 + log 32 ≤ -y := by linarith
  exact ⟨by linarith,by linarith only [expensive j,expensive e,exp_pos (-y)]⟩

end
end YMCS.Torus.Vacuum.Forest
