import SingleLines

/-!
# The normalized square input forces a vanishing unnormalized exterior trace
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

variable {G : ι → Box}

lemma score_nn (w : HeatList f X) (i : 0 < t) (p : ℕ) :
    0 ≤ score f p t := by
  rw [score_wedge]
  exact mul_nonneg (by positivity) (wedge_nn w i p)

lemma score_recover (q : 0 < p) (f : ℝ → ℝ) (t : ℝ) :
    wedge f p t = score f p t * (exp (f t) / p)^p := by
  have l : (0:ℝ) < p := by exact_mod_cast q
  rw [score_wedge,mul_right_comm,← mul_pow,div_mul_div_cancel₀ (exp_pos _).ne',
    div_self l.ne',one_pow,one_mul]

theorem Family.seed_zero (a : Family U G p) :
    Tendsto (fun i => wedge (fun s => adjusted (G i) s (1/2) (1/2)) p (1/4))
      (U:Filter ι) (𝓝 0) := by
  let B := 128 * log p * (1*1*1)
  have q : (0:ℝ) < 1/4 := by norm_num
  have k : (0:ℝ) < 1/2 := by norm_num
  have l := a.limit.mul_const ((exp B / p)^p)
  rw [zero_mul] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
  · intro i
    exact wedge_nn ((adjusted_trace (a.tr i)).lists k k).choose_spec q p
  intro i
  dsimp only
  rw [score_recover a.degree_pos,score_adjusted,seed]
  have b : adjusted (G i) (1/4) (1/2) (1/2) ≤ B :=
    a.bound i le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (exp_le_exp.mpr b) (by positivity)) _)
    (score_nn ((a.tr i).lists k k).choose_spec q p)

theorem Family.at_square (a : Family U G p) (u : 1/2 < t) :
    Tendsto (fun i => wedge (fun s => adjusted (G i) s (1/2) (1/2)) p t)
      (U:Filter ι) (𝓝 0) := by
  have q : (0:ℝ) < 1/4 := by norm_num
  have k : (0:ℝ) < 1/2 := by norm_num
  have j := k.trans u
  have d := div_pos j q
  have e := a.seed_zero.rpow_const (.inr d.le)
  rw [zero_rpow d.ne'] at e
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
  · intro i
    exact wedge_nn ((adjusted_trace (a.tr i)).lists k k).choose_spec j p
  intro i
  exact wedge_cool ((adjusted_trace (a.tr i)).lists k k).choose_spec q (by linarith) p

#print axioms score_nn
#print axioms score_recover
#print axioms Family.seed_zero
#print axioms Family.at_square

end YMCS.Five.Exterior.OneSquare
