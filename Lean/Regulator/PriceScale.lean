import PriceAxis
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

set_option maxHeartbeats 700000 in
lemma Profile.panel (v : Profile a w g k f) (p : ∀ i, 0 < a i)
    (s : Tendsto a atTop (𝓝[>] 0)) (u : 0 < t) (h : 0 < x) (q : 0 < y) (b : 0 < m) :
    Tendsto (fun i => normalized (beta g (a i)) k (w i) (raster t x y a m i))
      atTop (𝓝 (f (cell (m*t) x y))) := by
  have z : Tendsto (fun i => (i,raster t x y a m i)) atTop (boxes a (cell (m*t) x y)) := by
    apply tendsto_comap_iff.mpr
    have g₁ : Tendsto (fun i => sides (a i) (raster t x y a m i)) atTop
        (𝓝 (cell (m*t) x y)) := by
      simp_rw [raster_eq b]
      apply tendsto_pi_nhds.mpr
      intro j
      fin_cases j
      · exact round_side p s h
      · exact round_side p s q
      · exact (round_side p s u).const_mul _
    exact ((tendsto_nhdsWithin_iff.mp s).1).prodMk_nhds g₁
  have d := (v.2 _ (cell_live (by positivity : 0 < (m:ℝ)*t) h q)).2.comp z
  simpa only [Function.comp_def,delivered] using d

end
end YMCS.Torus.ObservationGrid
