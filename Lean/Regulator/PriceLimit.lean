import PriceDiff
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f : Period → ℝ} {x : ℝ} {M : Shape}

lemma Profile.density (h : Profile a w g k f) (b : SurfaceBound k) (q : 0 < g)
    (p : ∀ i, 0 < a i) (v : Tendsto a atTop (𝓝[>] 0)) :
    ∃ z, Tendsto (meanDiff a w g k) atTop (𝓝 z) := by
  let R := fun n : ℕ => (n:ℝ)+1
  have j (n) : 1 ≤ R n := by unfold R; linarith
  obtain ⟨C,t⟩ := approximation_bound b q p v w
  have d := FixedGrid.from_reduced
    (v := fun n => approximation a w g k (R n))
    (δ := fun n => 3*C/R n)
    (Eventually.of_forall fun n => t _ (j n))
    (Eventually.of_forall fun n => h.approx p v (zero_lt_one.trans_le (j n)))
  have y : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ R n from (lt_add_one _).le)
      tendsto_natCast_atTop_atTop
  have u : Tendsto (fun n => 3*C/R n + 1/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := 3*C)).div_atTop y).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨z,_,x⟩ := FixedGrid.fixed_grid_limit u d
  exact ⟨z,x⟩

end
end YMCS.Torus.ObservationGrid
