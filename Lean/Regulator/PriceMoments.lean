import PriceChoice
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

lemma moment_limit {z : ℕ → ℕ → ℝ} {u : ℕ → ℝ}
    (b : ∀ i, Moments (z i))
    (v : ∀ m, 0 < m → Tendsto (fun i => z i m) atTop (𝓝 (u m))) : Moments u := by
  choose r x t using b
  have g (i : ℕ) : ∃ j, ∀ m ∈ Icc 1 i,
      dist (r i j m) (z i m) < 1/((i:ℝ)+1) := by
    suffices ∀ᶠ j in atTop, ∀ m ∈ Icc 1 i,
        dist (r i j m) (z i m) < 1/((i:ℝ)+1) from this.exists
    apply (eventually_all_finset (Icc 1 i)).mpr
    intro m s
    exact Metric.tendsto_nhds.mp (t i m (mem_Icc.mp s).1) _ (by positivity)
  choose j e using g
  refine ⟨fun i => r i (j i),fun _ => x _ _,?_⟩
  intro m s
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun i => z i m-1/((i:ℝ)+1)) (h := fun i => z i m+1/((i:ℝ)+1))
    (by simpa using (v m s).sub tendsto_one_div_add_atTop_nhds_zero_nat)
    (by simpa using (v m s).add tendsto_one_div_add_atTop_nhds_zero_nat)
  · filter_upwards [eventually_ge_atTop m] with i r
    have w := e i m (mem_Icc.mpr ⟨s,r⟩)
    rw [Real.dist_eq,abs_lt] at w
    linarith
  filter_upwards [eventually_ge_atTop m] with i r
  have w := e i m (mem_Icc.mpr ⟨s,r⟩)
  rw [Real.dist_eq,abs_lt] at w
  linarith

end
end YMCS.Torus.ObservationGrid
