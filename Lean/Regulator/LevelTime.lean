import LevelFrame
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

open ObservationGrid (roundSize rounded)
def reads (t : ℝ) (i : ℕ) := (roundSize t (1/((i:ℝ)+1))).val
def instant (t : ℝ) (i : ℕ) := scaleTime i (reads t i)

lemma time_bounds (h : 0 < t) (i : ℕ) :
    t ≤ instant t i ∧ instant t i ≤ t+1/((i:ℝ)+1) := by
  simpa only [instant,reads,scaleTime,one_div,inv_mul_eq_div] using
    rounded h (show 0 < 1/((i:ℝ)+1) by positivity)

lemma time_limit (h : 0 < t) :
    Tendsto (instant t) atTop (𝓝 t) := by
  have a : Tendsto (fun i : ℕ => t+1/((i:ℝ)+1)) atTop (𝓝 t) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
    (fun i => (time_bounds h i).1) (fun i => (time_bounds h i).2)

lemma many (h : 0 < t) :
    ∀ᶠ i : ℕ in atTop, 0 < reads t i ∧ reads t i ≤ (i+1)^2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (t+1)),
    (time_limit h).eventually (gt_mem_nhds (show t < t+1 by linarith))] with i q r
  refine ⟨(roundSize t (1/((i:ℝ)+1))).pos,?_⟩
  have e : (reads t i:ℝ)/((i:ℝ)+1) ≤ (i:ℝ)+1 :=
    r.le.trans (q.trans (le_add_of_nonneg_right zero_le_one))
  have g := (div_le_iff₀ (show 0 < (i:ℝ)+1 by positivity)).mp e
  rw [← sq] at g
  exact_mod_cast g

end
end YMCS.Torus.ShortTrace
