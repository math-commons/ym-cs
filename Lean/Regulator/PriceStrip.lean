import PriceScale
import PriceMoments
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

def Spectrum (f : Period → ℝ) := ∀ t x y : ℝ, 0 < t → 0 < x → 0 < y →
  AxisTrace (fun n => f (cell (n*t) x y))

lemma Profile.spec (v : Profile a w g k f) (p : ∀ i, 0 < a i)
    (s : Tendsto a atTop (𝓝[>] 0)) (e : 0 < g) : Spectrum f := by
  intro t x y u h q r
  have b (i) : AxisTrace (fun n => normalized (beta g (a i)) k (w i) (raster t x y a n i)) :=
    wilson (div_pos (by norm_num) (mul_pos (p i) e)).le k _ _ _ (roundSize t (a i)).pos
  exact moment_limit (fun i => b i r) (fun n z => ((v.panel p s u h q z).sub_const _).rexp)

lemma Spectrum.move (v : Spectrum f) (z : ℝ) : Spectrum (slide f z) := by
  intro t x y u h q r
  have j (n : ℕ) : slide f z (cell (n*t) x y) - n*r =
      f (cell (n*t) x y) - n*(r-t*x*y*z) := by
    unfold ObservationGrid.slide
    change f _ + ((n:ℝ)*t*x*y)*z - _ = _
    ring
  simp_rw [j]
  exact v t x y u h q _

end
end YMCS.Torus.ObservationGrid
