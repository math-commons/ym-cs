import RectangleTest

/-!
# The large-volume entropy along an arbitrary fixed ray
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Rectangle
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D H K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

variable {μ : ℝ} {V₀ : Spectrum (Stress.rect P)}

lemma ray (h : Uniform (Stress.rect P) z B) (j : 0 < t) (i : 0 < x) (k : 0 < y) :
    Tendsto (fun R => box P R t x y - t * (z*(x*y)*R^3)) atTop (𝓝 B) := by
  let c := min t (min x y)
  let d := max t (max x y)
  have s : 0 < c := lt_min j (lt_min i k)
  have u : Tendsto (fun R : ℝ => c*R) atTop atTop := tendsto_id.const_mul_atTop s
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [eventually_gt_atTop 0,u.eventually (h (d/c) ε e)] with R p q
  have loc (a : ℝ) (v : c ≤ a) (w : a ≤ d) : a*R ∈ Set.Icc (c*R) (d/c*(c*R)) := by
    rw [← mul_assoc,div_mul_cancel₀ _ s.ne']
    exact ⟨mul_le_mul_of_nonneg_right v p.le,mul_le_mul_of_nonneg_right w p.le⟩
  have g := q _ (loc t (min_le_left ..) (le_max_left ..))
    _ (loc x ((min_le_right ..).trans (min_le_left ..)) ((le_max_left ..).trans (le_max_right ..)))
    _ (loc y ((min_le_right ..).trans (min_le_right ..)) ((le_max_right ..).trans (le_max_right ..)))
  rw [Real.dist_eq,show t * (z*(x*y)*R^3)=z*(t*R*(x*R)*(y*R)) by ring]
  exact g

theorem entropy_limit (h : Uniform (Stress.rect P) z B) (u : 0 < a) (v : a < b)
    (i : 0 < x) (j : 0 < y) :
    Tendsto (fun R => renyi (fun s => box P R s x y) a b) atTop (𝓝 B) := by
  have t := (((ray h u i j).const_mul b).sub
    ((ray h (u.trans v) i j).const_mul a)).div_const (b-a)
  rw [show (b*B-a*B)/(b-a) = B by rw [← sub_mul,mul_div_cancel_left₀ _ (sub_ne_zero.mpr v.ne')]] at t
  exact t.congr fun R => by unfold renyi;ring

#print axioms ray
#print axioms entropy_limit

end YMCS.Five.Exterior.OneSquare.Rectangle
