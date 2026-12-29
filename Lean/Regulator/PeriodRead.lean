import PeriodClass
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

lemma Testing.compare (s : Testing l D (adjusted β K c) G) (hl : 2 ≤ l.val)
    (b : Tendsto D G atTop) (t : ∀ᶠ i in G, 0 ≤ β i)
    (z : RatioLimit l D U G P) (y : ∀ a, 2 < P a) :
    ∃ A : ℝ, ∀ δ : ℝ, 0 < δ → ∃ W : ι → ℝ, Settles G W ∧
      ∀ᶠ i in G, dist (scaled l D (adjusted β K c) U i) (W i) ≤ 3*δ*A := by
  obtain ⟨A,_,v⟩ := s.charge
  refine ⟨A,?_⟩
  intro δ q
  obtain ⟨j,M,g⟩ := z.lower hl b y q
  refine ⟨_,s.fixed b j M,?_⟩
  filter_upwards [v,g,t] with i f e p
  rw [dist_comm,Real.dist_eq]
  exact (apply_spread p K (c i) q.le e).trans (mul_le_mul_of_nonneg_left f (by positivity))

lemma Testing.value [G.NeBot] (s : Testing l D (adjusted β K c) G) (hl : 2 ≤ l.val)
    (b : Tendsto D G atTop) (t : ∀ᶠ i in G, 0 ≤ β i)
    (z : RatioLimit l D U G P) (y : ∀ a, 2 < P a) :
    Settles G (scaled l D (adjusted β K c) U) := by
  obtain ⟨A,u⟩ := s.compare hl b t z y
  choose W l h using fun j : ℕ => u (1/((j:ℝ)+1)) (by positivity)
  unfold Settles at l
  choose a v using l
  have e := FixedGrid.from_reduced (v := W) (Eventually.of_forall h) (Eventually.of_forall v)
  have d : Tendsto (fun j : ℕ => 3*(1/((j:ℝ)+1))*A + 1/((j:ℝ)+1)) atTop (𝓝 0) := by
    have w : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ((w.const_mul 3).mul_const A).add w
  obtain ⟨p,_,f⟩ := FixedGrid.fixed_grid_limit d e
  exact ⟨p,f⟩

end
end YMCS.Torus.ShortTrace
