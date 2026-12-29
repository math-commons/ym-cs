import PriceScale
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

lemma rearrange {β : ℝ} (q : 0 ≤ β) (k : ℤ) (c : ℝ) (s b d : ℕ) :
    normalized β k c (dim s b d) = normalized β k c (dim d s b) := by
  have h : (Z (dim s b d) β k).re = (Z (dim d s b) β k).re :=
    tendsto_nhds_unique ((signed_limit q k (dim s b d)).congr
      (fun _ => signed_cycle s b d)) (signed_limit q k _)
  rw [normalized,normalized,h,count_three,count_three]
  have a : ((Bridge.Chart.length s).val:ℝ)*(Bridge.Chart.length b).val*(Bridge.Chart.length d).val =
      ((Bridge.Chart.length d).val:ℝ)*(Bridge.Chart.length s).val*(Bridge.Chart.length b).val := by ring
  exact congrArg (fun x => log (Z (dim d s b) β k).re - x*c) a

def Cycles (f : Period → ℝ) := ∀ t x y : ℝ, 0 < t → 0 < x → 0 < y →
  f (cell t x y) = f (cell y t x)

lemma Profile.cycles (v : Profile a w g k f) (p : ∀ i, 0 < a i)
    (s : Tendsto a atTop (𝓝[>] 0)) (e : 0 < g) : Cycles f := by
  intro t x y u h q
  have c := v.panel p s u h q (m := 1) (by decide)
  have d := v.panel p s q u h (m := 1) (by decide)
  simp only [Nat.cast_one,one_mul,raster] at c d
  refine tendsto_nhds_unique (c.congr ?_) d
  intro i
  exact rearrange (div_pos (by norm_num) (mul_pos (p i) e)).le k _ _ _ _

end
end YMCS.Torus.ObservationGrid
