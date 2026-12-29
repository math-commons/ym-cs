import FaceEvents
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

def patch (r : ℝ) (U : Field M) := min 1 (max 0 (r/2 - energy U))

lemma patch_nn (U : Field M) : 0 ≤ patch r U :=
  le_min zero_le_one (le_max_left _ _)

def seeded (r : ℝ) (F : Field M → ℝ) (U : Field M) := patch r U * F U

lemma seeded_cont (r : ℝ) (g : Continuous F) : Continuous (seeded r F) :=
  (continuous_const.min (continuous_const.max (continuous_const.sub energy_continuous))).mul g

lemma seeded_pos (a : 0 < r) (g : Continuous F) (p : ∀ U, 0 ≤ F U) (b : 0 < F 1) :
    0 < ∫ U, seeded r F U ∂prior M := by
  letI := Laws.prior_open M
  have h := seeded_cont r g
  refine integral_pos_of_integrable_nonneg_nonzero (x := 1) h
    (h.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun U => mul_nonneg (patch_nn U) (p U)) (mul_pos ?_ b).ne'
  have e : energy (1 : Field M) = 0 := by simp [energy,face]
  rw [patch,e,sub_zero]
  exact lt_min zero_lt_one (lt_max_of_lt_right (half_pos a))

def charged (B : ℝ) (F : Field M → ℝ) (U : Field M) := gauge B U * F U

lemma charged_int (B : ℝ) (g : Continuous F) : Integrable (charged B F) (prior M) :=
  ((gauge_continuous B).mul g).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem charged_floor (r : ℝ) (g : Continuous F) (p : ∀ U, 0 ≤ F U) (s : 0 ≤ B) :
    exp (-(B*(r/2))) * (∫ U, seeded r F U ∂prior M) ≤ ∫ U, charged B F U ∂prior M := by
  rw [← integral_const_mul]
  refine integral_mono (((seeded_cont r g).integrable_of_hasCompactSupport
    (.of_compactSpace _)).const_mul _) (charged_int B g) ?_
  intro U
  dsimp only [seeded,charged]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (p U)
  by_cases e : energy U ≤ r/2
  · exact (mul_le_of_le_one_right (exp_pos _).le (min_le_left _ _)).trans
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left e s)))
  rw [patch,max_eq_left (sub_nonpos.mpr (le_of_not_ge e)),min_eq_right zero_le_one,mul_zero]
  exact (gauge_pos _ _).le

theorem charged_roof (g : Continuous F) (p : ∀ U, 0 ≤ F U) (s : 0 ≤ B) (a : Away f r) :
    (∫ U, charged B F U * f.w U ∂prior M) ≤ exp (-(B*r)) * ∫ U, F U ∂prior M := by
  rw [← integral_const_mul]
  refine integral_mono (f.weight (charged_int B g))
    ((g.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _) ?_
  intro U
  dsimp only [charged]
  rcases (f.lo U).eq_or_lt with e|e
  · rw [← e,mul_zero]; exact mul_nonneg (exp_pos _).le (p U)
  exact (mul_le_of_le_one_right (mul_nonneg (gauge_pos _ _).le (p U)) (f.hi U)).trans
    (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (a U e) s))) (p U))

end
end YMCS.Torus.Vacuum.Forest
