import LevelTime
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

variable {W : ℕ → ℕ → ℝ} {φ : ℕ → ℕ}

def view (W : ℕ → ℕ → ℝ) (t : ℝ) (i j : ℕ) := W i j ^ instant t i
def total (W : ℕ → ℕ → ℝ) (t : ℝ) (i : ℕ) := ∑' j, view W t i j

lemma sampled (a : ∀ i, Frame f i (W i)) (h : 0 < t) :
    ∀ᶠ i in atTop, Summable (view W t i) ∧
      dist (total W t i) (exp (f (instant t i))) ≤ 1/((i:ℝ)+1) :=
  (many h).mono fun i b => (a i).2.2.2 _ b.1 b.2

lemma total_limit (a : ∀ i, Frame f i (W i)) (h : 0 < t)
    (c : ContinuousAt f t) :
    Tendsto (total W t) atTop (𝓝 (exp (f t))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have e := (c.tendsto.comp (time_limit h)).rexp
  have u := tendsto_iff_dist_tendsto_zero.mp e
  have g : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)+dist (exp (f (instant t i))) (exp (f t)))
      atTop (𝓝 0) := by
    simpa only [add_zero,Function.comp_def] using
      tendsto_one_div_add_atTop_nhds_zero_nat.add u
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ g
  filter_upwards [sampled a h] with i w
  exact (dist_triangle _ (exp (f (instant t i))) _).trans (add_le_add_left w.2 _)

end
end YMCS.Torus.ShortTrace
