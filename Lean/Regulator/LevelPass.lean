import LevelTail
import LevelPick
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

variable {W : ℕ → ℕ → ℝ} {φ : ℕ → ℕ}

lemma envelope_eventually (a : ∀ i, Frame f i (W i)) (q : 0 < t)
    (c : ∀ t, 0 < t → ContinuousAt f t) :
    ∃ B, ∀ᶠ i in atTop, ∀ j, ‖view W t i j‖ ≤ envelope B j := by
  have p : 0 < t/3 := by positivity
  let B := exp (f (t/3))+1
  have v : exp (f (t/3)) < B := lt_add_one _
  refine ⟨B,?_⟩
  filter_upwards [sampled a p,(total_limit a p (c _ p)).eventually (gt_mem_nhds v),
    (time_limit p).eventually (gt_mem_nhds (by linarith : t/3 < t/2))]
    with i h y r
  have b := (time_bounds q i).1
  exact cost_rank a p (by linarith) h.1 y.le

lemma heat_pass (a : ∀ i, Frame f i (W i)) (q : 0 < t)
    (c : ∀ t, 0 < t → ContinuousAt f t)
    (u : StrictMono φ) (x : ∀ j, Tendsto (fun i => W (φ i) j) atTop (𝓝 (X j))) :
    HasSum (fun j => X j ^ t) (exp (f t)) := by
  obtain ⟨B,w⟩ := envelope_eventually a q c
  have h (j : ℕ) : Tendsto (fun i => view W t (φ i) j) atTop (𝓝 (X j ^ t)) :=
    (x j).rpow ((time_limit q).comp u.tendsto_atTop) (.inr q)
  have e := u.tendsto_atTop.eventually w
  have p := @price_rank B
  have b : Summable (fun j => X j ^ t) := Summable.of_norm_bounded p
    (fun j => le_of_tendsto (h j).norm (e.mono fun _ l => l j))
  have m : Tendsto (total W t ∘ φ) atTop (𝓝 (∑' j, X j ^ t)) :=
    tendsto_tsum_of_dominated_convergence p h e
  have z := tendsto_nhds_unique m ((total_limit a q (c _ q)).comp u.tendsto_atTop)
  exact z ▸ b.hasSum

end
end YMCS.Torus.ShortTrace
