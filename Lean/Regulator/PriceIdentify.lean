import PriceGauge
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f : Period → ℝ} {x : ℝ} {M : Shape}

lemma Growth.identify {h : Period → ℝ} (x : Growth f) (y : Growth h)
    (q : 0 < R) (z : ∀ L ∈ sizes, change f R L = change h R L) : Set.EqOn f h sizes := by
  have t := x.rate R
  have e : Tendsto (fun a : ℝ => log (change h R (refPeriod a))/a^3) atTop
      (𝓝 (-(f (refPeriod R)/R^3))) := by
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with a b
    rw [z _ (show refPeriod a ∈ sizes from fun _ => b)]
  have c := tendsto_nhds_unique e (y.rate R)
  have b := (div_left_inj' (by positivity : R^3 ≠ 0)).mp (neg_injective c)
  intro L l
  have v := exp_injective (z L l)
  rw [b] at v
  exact sub_left_inj.mp v

end
end YMCS.Torus.ObservationGrid
