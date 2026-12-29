import PeriodRead
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j : ℕ} {x : ℝ} {f : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {z : ι → ℕ → ℝ}

open Bridge.Chart
open Vacuum.Forest (count)
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Slice.Continuation.Combined.Axial ( input_count input_size)
variable {l : ℕ+} {B V : ℝ} {β c : ι → ℝ} {K : ℤ}
  {M : Shape} {D : ι → ℕ} {h : ℕ} {w : ι → Shape → ℝ}

open Vacuum.Slice.Continuation.Combined.Axial (input_full input_half input_ratio doubled halved)
variable {U : ι → Shape} {P : Axis → ℝ}

def vol (P : Axis → ℝ) := P 2*P 0*P 1

lemma RatioLimit.volume (z : RatioLimit l D U G P) :
    Tendsto (fun i => count (U i) / ((l.val:ℝ)^(D i))^3) G (𝓝 (vol P)) := by
  refine (((z 2).mul (z 0)).mul (z 1)).congr (fun i => ?_)
  rw [count_three,div_mul_div_comm,div_mul_div_comm]
  ring

lemma unscale (z : RatioLimit l D U G P) (s : Settles G (scaled l D w U)) :
    Settles G (moving w U) := by
  obtain ⟨u,f⟩ := s
  refine ⟨_,(f.mul z.volume).congr (fun i => ?_)⟩
  rw [scaled,unitValue,Nat.cast_pow,moving]
  have := Vacuum.Forest.count_pos (U i)
  field_simp

theorem Testing.any [G.NeBot] (s : Testing l D (adjusted β K c) G) (hl : 2 ≤ l.val)
    (b : Tendsto D G atTop) (t : ∀ᶠ i in G, 0 ≤ β i)
    (z : RatioLimit l D U G P) (y : ∀ a, 0 < P a) :
    Settles G (moving (adjusted β K c) U) := by
  obtain ⟨j,q⟩ := RatioLimit.space hl y
  have g : Tendsto (fun i => D i-j) G atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [b.eventually (eventually_ge_atTop (m+j))] with i a
    omega
  exact unscale (z.zoom b j) ((s.shift j).value hl g t (z.zoom b j) q)

end
end YMCS.Torus.ShortTrace
