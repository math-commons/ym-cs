import ShortLift
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j : ℕ} {x : ℝ} {f : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {z : ι → ℕ → ℝ}

def ReadsTo (G : Filter ι) (Y : ι → ℝ) (k : ℕ) :=
  ∃ W : ι → ℝ, Settles G W ∧ ∀ᶠ i in G, dist (Y i) (W i) ≤ (1/2)^k

lemma short (p : ∀ᶠ i in G, Moments (z i)) (y : 0 < u)
    (e : ∀ᶠ i in G, z i u < 1) (a : u+2*k ≤ q)
    (h : ∀ j, q ≤ j → j ≤ q+2*k → Settles G (fun i => z i j))
    {Y : ι → ℝ} (m : ∀ᶠ i in G, Y i = z i (q+3*k)) : ReadsTo G Y k := by
  refine ⟨_,lift_short h,?_⟩
  filter_upwards [p,e,m] with i b w r
  rw [Real.dist_eq,r]
  exact b.error y w a

theorem recover [G.NeBot] {Y : ι → ℝ} {K : ℕ → ℕ}
    (t : Tendsto K atTop atTop)
    (m : ∀ j, ReadsTo G Y (K j)) : Settles G Y := by
  choose W l h using m
  unfold Settles at l
  choose y w using l
  have b := FixedGrid.from_reduced (v := W) (Eventually.of_forall h) (Eventually.of_forall w)
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).comp t
  have d : Tendsto (fun j => ((1:ℝ)/2)^(K j) + 1 / ((j:ℝ)+1)) atTop (𝓝 0) := by
    simpa using z.add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨p,_,f⟩ := FixedGrid.fixed_grid_limit d b
  exact ⟨p,f⟩

end
end YMCS.Torus.ShortTrace
